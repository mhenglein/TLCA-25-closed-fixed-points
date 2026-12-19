"""Enumerate identifications in finite action prefixes; print Lean with --stdin.

No third-party modules. See notes/history-link.md for the infinite proof.
"""
from collections import Counter
from itertools import product
import json
import sys


LEAN = r"""import FrontierResearch.CongruenceFeedback.Rows

namespace FrontierResearch.Basin
open T Injective CongruenceFeedback.Rows
local infixl:70 " •ₗ " => T.app
set_option autoImplicit false
variable {B G J x y : Closed}

theorem lift (h : Row G B (fun x => J •ₗ x))
    (link : ∀ u v : Closed, Periodic G u → Periodic G v →
      Beta (fst u) (fst v) → Beta (J •ₗ u) (J •ₗ v))
    {k : Nat} (p : Beta (it B (k+1) x) x) :
    ∃ y : Closed, Beta (it G (k+1) y) y ∧ Beta (fst y) x ∧
      ∀ z, Periodic G z → Beta (fst z) x → Beta z y := by
  let y := CongruenceFeedback.Rows.back G x k
  have r : Beta (it G (k+1) y) y := over h p
  have e : Beta (fst y) x := fstBox _ _
  refine ⟨y,r,e,?_⟩
  intro z q b
  have m := b.trans e.symm
  have w : Periodic G y := ⟨k,r⟩
  exact cancelPeriodic q w ((h z).trans
    ((boxCongr (.app .refl m) (link z y q w m)).trans (h y).symm))

-- The rest is the quotient calculation. A packet is either a data
-- class in M or an arbitrary input class in C.
namespace Graph
variable {M C L : Type} {f : M → M} {g : C → C} {e : M → C} {on : M → Prop}
    {l : M ⊕ C → L} {p : M → Prop} {q : C → Prop}

def group (f : M → M) (e : M → C) (on : M → Prop) (v : M) : M ⊕ C → Prop
  | .inl w => w = v
  | .inr t => ∃ u, on u ∧ f u = v ∧ e u = t

structure Data (f : M → M) (g : C → C) (e : M → C) (on : M → Prop)
    (l : M ⊕ C → L) (p : M → Prop) (q : C → Prop) : Prop where
  act : ∀ u, on u → g (e u) = e (f u)
  carry : ∀ u, p u → p (f u)
  lift : ∀ u, p u → q (e u)
  perinj : ∀ u v, p u → p v → e u = e v → u = v
  prev : ∀ x, q x → ∃ y, q y ∧ g y = x
  data : ∀ u v, e u = e v → l (.inl u) = l (.inl v)
  mixed : ∀ x v, g x = e v → l (.inr x) = l (.inl v)
  pair : ∀ x y, g x = g y → l (.inr x) = l (.inr y)
  read : ∀ a b, l a = l b → ∀ W : M ⊕ C → Prop,
    (∀ u i j, group f e on u i → group f e on u j → W i → W j) → W a → W b

def privateAt (e : M → C) (p : M → Prop) (q : C → Prop) (u : M) :=
  (q (e u) → p u) ∧ ∀ v, e u = e v → u = v

variable (d : Data f g e on l p q) {v : M}
include d

theorem test (h : ∀ u, on u → f u = v → privateAt e p q u)
    (b : M ⊕ C) (z : l (.inl v) = l b) : group f e on v b := by
  refine d.read _ _ z (group f e on v) ?_ rfl
  intro w i j a r s
  have m : w = v := by
    cases i with
    | inl t => exact Eq.trans (Eq.symm a) s
    | inr t =>
      obtain ⟨u,k,y,m⟩ := a
      obtain ⟨u',k',y',m'⟩ := s
      have eq := (h u' k' y').2 u (m'.trans m.symm)
      exact y.symm.trans ((congrArg f eq.symm).trans y')
  exact m ▸ r

theorem pred (h : ∀ u, on u → f u = v → privateAt e p q u) (x : C) :
    g x = e v ↔ ∃ u, on u ∧ f u = v ∧ e u = x := by
  constructor
  · intro a
    exact test d h (.inr x) (d.mixed x v a).symm
  · rintro ⟨u,k,rfl,rfl⟩
    exact d.act u k

theorem step (h : ∀ u, on u → f u = v → privateAt e p q u) :
    privateAt e p q v := by
  constructor
  · intro z
    obtain ⟨y,a,b⟩ := d.prev _ z
    obtain ⟨u,k,t,rfl⟩ := (pred d h y).mp b
    exact t ▸ d.carry u ((h u k t).1 a)
  · intro w eq
    have t : w = v := test d h (.inl w) (d.data _ _ eq)
    exact t.symm

theorem pause (r : M → Nat) (lt : ∀ u, on u → ¬ p (f u) → r u < r (f u)) :
    ∀ v, privateAt e p q v := by
  have low (n : Nat) (w : M) (b : r w < n) (m : ¬ p w) : privateAt e p q w := by
    induction n generalizing w with
    | zero => exact False.elim (Nat.not_lt_zero _ b)
    | succ n ih =>
      apply step d
      rintro u k rfl
      exact ih u (Nat.lt_of_lt_of_le (lt u k m) (Nat.le_of_lt_succ b))
        (fun i => m (d.carry u i))
  have basic (w : M) := low (r w + 1) w (Nat.lt_succ_self _)
  intro v
  by_cases a : p v
  · refine ⟨fun _ => a,?_⟩
    intro w eq
    by_cases b : p w
    · exact d.perinj _ _ a b eq
    · exact ((basic w b).2 v eq.symm).symm
  · exact basic v a

theorem fibres (all : ∀ v, privateAt e p q v) (x y : C) :
    g x = g y ↔ x = y ∨ ∃ u v, on u ∧ on v ∧ f u = f v ∧ e u = x ∧ e v = y := by
  constructor
  · intro a
    by_cases b : ∃ u, on u ∧ e u = x
    · obtain ⟨u,k,rfl⟩ := b
      obtain ⟨v,j,s,t⟩ := (pred d (fun w _ _ => all w) y).mp
        (a.symm.trans (d.act u k))
      exact .inr ⟨u,v,k,j,s.symm,rfl,t⟩
    · left
      have i := d.read _ _ (d.pair _ _ a) (fun z => Sum.inr x = z) ?_ rfl
      · exact Sum.inr.inj i
      rintro u i j c _ rfl
      obtain ⟨w,k,_,e⟩ := c
      exact False.elim (b ⟨w,k,e⟩)
  · rintro (rfl | ⟨u,v,k,j,s,rfl,rfl⟩)
    · rfl
    · exact (d.act u k).trans ((congrArg e s).trans (d.act v j).symm)

end Graph
#print axioms lift
#print axioms Graph.pause
#print axioms Graph.pred
#print axioms Graph.fibres
end FrontierResearch.Basin
"""


def partitions(n, seen=0):
    if n == 0:
        yield ()
        return
    for a in range(seen + 1):
        for b in partitions(n - 1, max(seen, a + 1)):
            yield (a,) + b


def shift(f, indices):
    return tuple(f[i] for i in indices)


def subsets(indices):
    for bits in product((False, True), repeat=len(indices)):
        yield tuple(i for i, b in zip(indices, bits) if b)


def labels(f, block, active):
    # Start with a separate A for each vertex and D for each block, plus
    # one more D for an unlisted input. Join only printed pairs.
    n = len(f)
    packet = list(range(n + max(block) + 2))
    for i in active:
        a, b = packet[f[i]], packet[n + block[i]]
        if a != b:
            packet = [a if t == b else t for t in packet]
    return packet[:n], packet[n:]


def allowed(f, block, active):
    # Single-valued action on active inputs, and equal embedded vertices
    # have equal A-labels, even if some of the inputs are inactive.
    outputs = {}
    for i in active:
        if outputs.setdefault(block[i], block[f[i]]) != block[f[i]]:
            return False
    left, right = labels(f, block, active)
    values = {}
    for i, b in enumerate(block):
        if values.setdefault(b, left[i]) != left[i]:
            return False
    # Check exact predecessors against all D, including the outsider.
    for v, val in enumerate(left):
        assert {i for i, x in enumerate(right) if x == val} == {
            block[i] for i in active if block[f[i]] == block[v]
        }
    # Check the entire D kernel independently of the data packet tests.
    for i in range(len(right)):
        for j in range(i):
            assert (right[i] == right[j]) == (
                i in outputs and j in outputs and outputs[i] == outputs[j]
            )
    return True


def audit(n, count):
    vertices = tuple(range(n))
    parts = tuple(partitions(n))
    pairs = tuple((i, j) for i in vertices for j in range(i))
    for f in product(vertices, repeat=n):
        count["actions"] += 1
        far = vertices
        for _ in vertices:
            far = shift(f, far)
        cycle = tuple(sorted(set(far)))
        rest = tuple(i for i in vertices if i not in cycle)
        # In the common-time quotient, each class has one periodic point.
        assert len({far[i] for i in cycle}) == len(cycle)
        assert all(sum(far[i] == far[j] for j in cycle) == 1 for i in vertices)
        for extra in subsets(rest):
            active = cycle + extra
            count["prefixes"] += 1
            for b in parts:
                count["comparisons"] += 1
                prediction = all(
                    i in cycle and j in cycle and b[f[i]] == b[f[j]]
                    for i, j in pairs if b[i] == b[j]
                )
                answer = allowed(f, b, active)
                assert prediction == answer, (f, b, active)
                if answer:
                    if len(set(b)) == n:
                        count["distinct"] += 1
                    else:
                        count["cycle_mergers"] += 1
    assert count["distinct"] == count["prefixes"]


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    elif len(sys.argv) == 1:
        if not __debug__:
            raise SystemExit("replay needs assertions enabled")
        counts = Counter()
        for size in range(1, 6):
            audit(size, counts)
        print(json.dumps(counts, sort_keys=True))
    else:
        raise SystemExit("usage: replay.py [--stdin]")
