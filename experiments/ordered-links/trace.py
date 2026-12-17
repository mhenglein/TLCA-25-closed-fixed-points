"""Bounded expansion tests and exact delayed drivers. No randomization."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy
import sys

stats = Counter()


def need(ok, reason):
    if not ok:
        raise AssertionError(reason)


def direct(edges, n):
    # For each pair of start vertices store all possible sources opposite
    # the old LEFT token. -1 denotes the old RIGHT token.
    table = [[{-1} if a == b else set() for b in range(n)] for a in range(n)]
    for i in reversed(range(len(edges))):
        p, q = edges[i]
        out = [[set() for _ in range(n)] for _ in range(n)]
        for count in range(4):
            for f, g in product(range(count+1), repeat=2):
                # Literally form the two rows of tokens; position 0 is the root.
                def row(x, s):
                    return [p]*s + [x] + [q]*(count-s)
                for a, b in product(range(n), repeat=2):
                    l, r = row(a, f), row(b, g)
                    if l[0] != r[0]:
                        continue
                    if any(not table[x][y] for x, y in zip(l[1:], r[1:])):
                        continue
                    hits = table[l[f]][r[f]] if f else {-1}
                    origin = -1 if f == g else 2*i + int(f > g)
                    out[a][b].update(origin if u == -1 else u for u in hits)
        table = out
    return table


def graph(edges, x):
    # Future components at x. Keep ordered addresses including loops.
    parts = []
    for start in range(len(edges)+1):
        seen = {x}
        while True:
            size = len(seen)
            for a, b in edges[start:]:
                if a in seen or b in seen:
                    seen.update((a, b))
            if size == len(seen):
                break
        parts.append(seen)
    d, hits = [], set()
    for i, pair in enumerate(edges):
        if not set(pair) <= parts[i+1]:
            continue
        d.append(i)
        for bit, y in enumerate(pair):
            slot = 2*i+bit
            for j in range(i+1, len(edges)):
                if y not in parts[j+1]:
                    near, = set(edges[j]) & parts[j+1]
                    slot = 2*j + edges[j].index(near)
                    y = near
            need(y == x, "unfinished finite bridge path")
            hits.add(slot)
    return d, hits, parts[0]


def check_edges(edges, n):
    table = direct(edges, n)
    stats["graphs"] += 1
    for x in range(n):
        d, hits, connected = graph(edges, x)
        need(connected == {y for y in range(n) if table[x][y]}, "connectivity")
        need(hits | {-1} == table[x][x], "set of possible opposing ends")
        need(bool(hits) == bool(d) and len(hits) <= 2*len(d), "ordered bound")
        stats["starts"] += 1
        stats["moving" if hits else "immobile"] += 1
        if hits and len(hits) == 2*len(d):
            stats["sharp"] += 1


def check_graphs():
    for n, limit in ((2, 5), (3, 3)):
        for size in range(limit+1):
            for edges in product(tuple(product(range(n), repeat=2)), repeat=size):
                check_edges(edges, n)
    for k in (1, 2, 3):
        edges = []
        for j in range(k):
            a, b = 2*j+1, 2*j+2
            edges.extend(((a, b), (0, a), (b, 0)))
        check_edges(edges, 2*k+1)
        d, hits, _ = graph(edges, 0)
        need(len(d) == k and len(hits) == 2*k, "triangles")
    first = ((1, 1), (0, 1))
    need(graph(first, 0)[1] and not graph(first[::-1], 0)[1], "order matters")

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, one, redex, I, K, omega, walk = (
    base[n] for n in ("app", "lam", "one", "redex", "I", "K", "omega", "walk"))
lift = base["old"]["lift"]


def pair(x, y):
    return lam(1, app(0, lift(x, 1), lift(y, 1)))


def successor(t):
    return lam(2, app(1, app(t+2, 1, 0)))


zero = lam(2, 0)
# A123 shape with simple variable-headed print programs.
f = lam(5, app(4, 4, 3, 2, app(5, app(2, I, I, I)),
               app(4, 4, 3, successor(2), 1, app(3, 4, 3, successor(2)), 0)))
g = lam(3, app(2, 2, 1, successor(0), app(3, app(0, I, I, I)),
               app(1, 2, 1, successor(0)), app(1, 2, 1, 0)))


def guarded(e, z):
    guard = lift(e, 1)
    tail = app(guard, g, f, g, zero)
    return lam(1, app(guard, f, f, g, zero, app(0, lift(z, 1)), tail))


def check_driver(r, h):
    tags = tuple(lam(r, r-i-1) for i in range(r))
    padding = (I,)*h

    def branch(i):
        j = (i+1) % r
        recursive = app(3, *padding, 3, 2, tags[j], 0)
        return lam(1, guarded(2, pair(zero, pair(tags[j], recursive))))

    half = lam(h+3, app(0, *(branch(i) for i in range(r))))
    need(not any(redex(s) for _, s in walk(half)), "driver is not normal")

    def start(i, t):
        return app(half, *padding, half, I, tags[i], t)

    for i, t in product(range(r), (K, omega)):
        j = (i+1) % r
        u = start(i, t)
        for m in (*range(h+4, 1, -1), *range(r+1, 0, -1)):
            u = one(u, (0,)*(m-1))
            stats["head_steps"] += 1
        expected = pair(zero, pair(tags[j], start(j, t)))
        need(u == guarded(I, expected), "wrong delayed successor")
        u = one(u, (0, 1, 0, 0, 0))
        u = one(u, (0,)*6)
        stats["guard_steps"] += 2
        need(u == lam(1, app(f, f, g, zero, app(0, expected), app(g, f, g, zero))),
             "head guards")
        stats["drivers"] += 1


def checks():
    check_graphs()
    for h, r in product((3, 6), range(1, 5)):
        check_driver(r, h)
    print(json.dumps(stats, sort_keys=True))


STDIN = r"""import Init
namespace Ordered
set_option autoImplicit false
abbrev Side := Nat × Bool
variable {A : Type} (edge : Side → A) (x : A) (C : Nat → A → Prop)

def Both (i : Nat) : Prop :=
  C (i+1) (edge (i,false)) ∧ C (i+1) (edge (i,true))

def Split (s t : Side) : Prop :=
  s.1 < t.1 ∧ C t.1 (edge s) ∧ C (t.1+1) (edge t) ∧
    (C (t.1+1) (edge s) → Both edge C t.1)

inductive Trail (strict : Bool) : Side → Side → Prop where
  | stop {s} : edge s = x → Trail strict s s
  | go {s t u} : Split edge C s t → (strict = true → ¬Both edge C t.1) →
      Trail strict t u → Trail strict s u

variable {edge x C} {s t u v : Side}

theorem cut (h : Trail edge x C false s u) :
    Trail edge x C true s u ∨ ∃ a : Side, Both edge C a.1 ∧ Trail edge x C true a u := by
  induction h with
  | stop z => exact .inl (.stop z)
  | @go a b c step _ _ ih =>
    rcases ih with w | e
    · by_cases t : Both edge C b.1
      · exact .inr ⟨_,t,w⟩
      · exact .inl (.go step (fun _ => t) w)
    · exact .inr e

theorem selectLast (d : Both edge C s.1) (h : Trail edge x C false s u) :
    ∃ a : Side, Both edge C a.1 ∧ Trail edge x C true a u := by
  rcases cut h with w | e
  · exact ⟨_,d,w⟩
  · exact e

theorem uniqueStep (mono : ∀ {i j a}, i ≤ j → C j a → C i a)
    (b : Split edge C s t) (d : ¬Both edge C t.1)
    (b' : Split edge C s v) (d' : ¬Both edge C v.1) : t = v := by
  have e : t.1 = v.1 := by
    rcases Nat.lt_trichotomy t.1 v.1 with lt | eq | gt
    · exact False.elim (d (b.2.2.2 (mono lt b'.2.1)))
    · exact eq
    · exact False.elim (d' (b'.2.2.2 (mono gt b.2.1)))
  have l := b.2.2.1
  have r := b'.2.2.1
  rcases t with ⟨i,a⟩
  rcases v with ⟨j,f⟩
  change i = j at e
  subst j
  cases a <;> cases f
  · rfl
  · exact False.elim (d ⟨l,r⟩)
  · exact False.elim (d ⟨r,l⟩)
  · rfl

theorem suffix (mono : ∀ {i j a}, i ≤ j → C j a → C i a) (self : ∀ i, C i x)
    (p : Trail edge x C true s u) (q : Trail edge x C true s v) : u = v := by
  induction p generalizing v with
  | stop h =>
    cases q with
    | stop _ => rfl
    | go b d _ => exact False.elim (d rfl (b.2.2.2 (h.symm ▸ self _)))
  | go b d _ ih =>
    cases q with
    | stop h => exact False.elim (d rfl (b.2.2.2 (h.symm ▸ self _)))
    | go f g r =>
      cases uniqueStep (edge := edge) (C := C) (fun z a => mono z a) b (d rfl) f (g rfl)
      exact ih r

def Hit (edge : Side → A) (x : A) (C : Nat → A → Prop) (u : Side) :=
  ∃ s : Side, Both edge C s.1 ∧ Trail edge x C false s u

theorem bound (mono : ∀ {i j a}, i ≤ j → C j a → C i a) (self : ∀ i, C i x) :
    ∃ f : {u // Hit edge x C u} → {i // Both edge C i} × Bool,
      ∀ u v, f u = f v → u = v := by
  have h (a : {u // Hit edge x C u}) :
      ∃ t : Side, Both edge C t.1 ∧ Trail edge x C true t a.val := by
    obtain ⟨_,d,w⟩ := a.property
    exact selectLast d w
  let g (a) := Classical.choose (h a)
  have spec (a) : Both edge C (g a).1 ∧ Trail edge x C true (g a) a.val :=
    Classical.choose_spec (h a)
  refine ⟨fun a => (⟨(g a).1,(spec a).1⟩,(g a).2),?_⟩
  intro a b eq
  have j : g a = g b :=
    congrArg (fun v : {i // Both edge C i} × Bool => (v.1.val,v.2)) eq
  have z := (spec a).2
  rw [j] at z
  exact Subtype.ext (suffix (edge := edge) (C := C) (fun e r => mono e r) self z (spec b).2)

#print axioms bound
#print axioms selectLast
#print axioms suffix
end Ordered"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        checks()
    else:
        raise SystemExit("usage: trace.py [--stdin]")
