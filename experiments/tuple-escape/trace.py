"""Issue 149. Star links at open counters and finite probability controls."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

LEAN = r'''import FrontierResearch.Projection

namespace FrontierResearch.TupleEscape
open T
open Injective (box fst snd subBox boxCongr fstBox sndBox)
set_option autoImplicit false
variable {F A t x y d : Closed} {n : Nat} {xs : Fin n → Closed}

def prod (F A : Closed) : Closed :=
  lam (box (app (ren some F) (fst (var none)))
           (app (ren some A) (snd (var none))))

theorem update (F A t : Closed) :
    Beta (app (prod F A) t) (box (app F (fst t)) (app A (snd t))) := by
  unfold prod
  apply Beta.trans Beta.root
  simp only [subBox, sub, fst, snd, plug, cancel]
  exact .refl

theorem pack (h : Fixed F x) (l : Fixed A y) : Fixed (prod F A) (box x y) :=
  (update _ _ _).trans (boxCongr
    ((Beta.app .refl (fstBox _ _)).trans h)
    ((Beta.app .refl (sndBox _ _)).trans l))

theorem exactPair (h : Fixed (prod F A) t) :
    Fixed F (fst t) ∧ Fixed A (snd t) ∧ Beta t (box (fst t) (snd t)) := by
  have p := h.symm.trans (update F A t)
  have l : Beta (fst t) (app F (fst t)) := (Beta.app p .refl).trans (fstBox _ _)
  have r : Beta (snd t) (app A (snd t)) := (Beta.app p .refl).trans (sndBox _ _)
  exact ⟨l.symm,r.symm,p.trans (boxCongr l.symm r.symm)⟩

def Outside (F : Closed) (xs : Fin n → Closed) (t : Closed) :=
  Fixed F t ∧ ∀ i, ¬ Beta t (xs i)

theorem escape (h : Outside (prod F A) (fun i => box (xs i) d) t)
    (stop : Fixed A (snd t) → Beta (snd t) d) : Outside F xs (fst t) := by
  obtain ⟨l,r,p⟩ := exactPair h.1
  exact ⟨l,fun i e => h.2 i (p.trans (boxCongr e (stop r)))⟩

theorem lift (h : Outside F xs x) (b : Fixed A d) :
    Outside (prod F A) (fun i => box (xs i) d) (box x d) := by
  refine ⟨pack h.1 b,fun i e => h.2 i ?_⟩
  exact (fstBox _ _).symm.trans ((Beta.app e .refl).trans (fstBox _ _))

theorem many (h : Fixed F x) (b : Infinite A) : Infinite (prod F A) := by
  obtain ⟨u,r,s⟩ := b
  refine ⟨fun i => box x (u i),fun i => pack h (r i),fun i j e => s i j ?_⟩
  exact (sndBox _ _).symm.trans ((Beta.app e .refl).trans (sndBox _ _))

def Covers (F : Closed) (xs : Fin n → Closed) :=
  ∀ u, Fixed F u → ∃ i, Beta u (xs i)

theorem transfer (h : Covers F xs) (u : Fixed A (snd t) → Beta (snd t) d)
    (e : Fixed (prod F A) t) : ∃ i, Beta t (box (xs i) d) := by
  obtain ⟨l,r,p⟩ := exactPair e
  obtain ⟨i,a⟩ := h _ l
  exact ⟨i,p.trans (boxCongr a (u r))⟩

theorem reflect (a : Fixed F x) (b : Fixed A d)
    (h : Covers (prod F A) (fun i => box (xs i) d)) :
    Covers F xs ∧ ∀ z, Fixed A z → Beta z d := by
  constructor
  · intro u e
    obtain ⟨i,p⟩ := h _ (pack e b)
    exact ⟨i,(fstBox _ _).symm.trans ((Beta.app p .refl).trans (fstBox _ _))⟩
  · intro z e
    obtain ⟨_,p⟩ := h _ (pack a e)
    exact (sndBox _ _).symm.trans ((Beta.app p .refl).trans (sndBox _ _))

#print axioms escape
#print axioms lift
#print axioms many
#print axioms transfer
#print axioms reflect
end FrontierResearch.TupleEscape
'''

root = Path(__file__).resolve().parents[2]
lib = run_path(str(root / "experiments/open-clocks/trace.py"))
app, encode, bind, need, steps, label, pack, tick, repeat, om, I, K = (
    lib[x] for x in ("app", "encode", "bind", "need", "steps", "label",
                     "pack", "tick", "repeat", "om", "I", "K"))
counts = Counter()


def link(entries, j):
    # The counter is free in the two old inputs when we open the first binder.
    r = repeat(om)
    for a, b in reversed(entries):
        r = pack(a, b, r)
    x, y = (encode(bind("z", label(r, old))) for old in entries[j])
    pos = (0, 0)
    for _ in range(j):
        x, y = steps(x, 5, pos), steps(y, 5, pos)
        pos += (1, 0)
    x = steps(x, 3, pos + (1,))
    y = steps(y, 5, pos)
    # The two paths have different front/back counts at precisely this cell.
    x = steps(x, 4*(j+1), pos + (1, 0, 0, 1, 1))
    y = steps(y, 4*(j+1), pos + (0, 1, 1))
    need(x == y, "open star link")
    counts["open star joins"] += 1


def finite_star():
    data = []
    for u in (I, K, om, app(om, om)):
        data.extend(((om, om), (I, app(u, tick("z")))))
    for j in (1, 3, 5, 7):
        link(data, j)
    need(all(data[i][0] != I for i in range(0, len(data), 2)), "junk centre")
    counts["substitution checks"] = lib["counts"]["contractions"]


def bounds(outcomes, m):
    # Units of equal probability. None means divergence.
    total = len(outcomes)
    events = []
    for j in range(m):
        delivered = []
        for u in outcomes:
            if u is None:
                continue
            delivered.append(u)
            if len(delivered)*m > j*total:
                events.append(max(delivered))
                break
    return events


def mass():
    for m in range(1, 12):
        for outcomes in product((None, 1, 3, 8), repeat=6):
            events = bounds(outcomes, m)
            limit = max(events, default=0)
            possible = sum(u is not None and u > limit for u in outcomes)
            need(possible*m <= len(outcomes), "uncovered mass")
            completed = sum(x is not None for x in outcomes)
            need(len(events) == (m*completed+5)//6, "threshold count")
            counts["distributions and grids"] += 1
            counts["triggered thresholds"] += len(events)
    # In the actual simulation cylinders have dyadic weights.
    for outcomes in product((None, 1, 3, 8), repeat=4):
        expanded = (*([outcomes[0]]*4), *([outcomes[1]]*2), *outcomes[2:])
        for m in (1, 2, 4, 8, 16):
            limit = max(bounds(expanded, m), default=0)
            # Read the remaining mass independently in the original cylinders.
            possible = sum(w for w, x in zip((4, 2, 1, 1), outcomes)
                           if x is not None and x > limit)
            need(possible*m <= 8, "dyadic mass")
            counts["unequal cylinders and grids"] += 1


def menus():
    for a, b, c in product((None, 1, 2, 4), repeat=3):
        # A child for each possible assignment, with a fixed first refutation
        # giving two rows of requests in one finite proof.
        jobs = [(t, ((n, 10+n), (4, 20+n))) for n, t in enumerate((a,b,c), 1)]
        emitted = {k: set() for k in range(1, 5)}
        for k in emitted:
            for now in range(1, 5):
                for t, proof in jobs[:k]:
                    if t == now:
                        emitted[k].update(v for row, v in proof if row == k)
        for k, got in emitted.items():
            want = {v for t, proof in jobs if t is not None
                    for row, v in proof if row == k}
            need(got == want, "inactive sibling blocked output")
        counts["partial menus"] += 1
        if a is None and b is not None:
            # Waiting on the first child before starting the second would fail.
            need(12 in emitted[2] and 22 in emitted[4], "wrong cutoff")
            counts["first child diverges, second required"] += 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        need(len(sys.argv) == 1, "usage: trace.py [--stdin]")
        finite_star()
        mass()
        menus()
        print(json.dumps(counts, sort_keys=True, indent=2))
