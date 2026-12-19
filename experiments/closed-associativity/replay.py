"""Finite controls for notes/closed-associativity.md. Use --stdin for Lean."""
from itertools import product
import sys


def nesting():
    # A shared a,b,c at separate positions. Fix b at the leftmost address
    # by flipping branches. Include empty address as a possible whole copy.
    b = "000"
    others = [format(i, "03b") for i in range(1, 8)]
    blocks = [b[:i] for i in range(4)]
    valid = 0
    for left, right, a, c in product(blocks, blocks, others, others):
        if a == c or a.startswith(right) or c.startswith(left):
            continue
        valid += 1
        assert not (a.startswith(left) and c.startswith(right))
    # Allow a and c to be interior on the opposite side. The claim then fails.
    assert any(a.startswith(left) and c.startswith(right)
               for left, right, a, c in product(blocks[1:], blocks[1:],
                                                 others, others) if a != c)
    print(valid, "nested shared-b tests with both exterior restrictions")


def reverse(relation):
    return {(b, a) for a, b in relation}


def path(*relations):
    current = {"source"}
    for relation in relations:
        current = {b for a, b in relation if a in current}
    return "target" in current


def assignments():
    into = {("source", "+")}
    out = {("+", "target")}
    same = {("+", "+"), ("-", "-")}
    middle = {("+", "-"), ("-", "+"), ("-", "-")}
    count = 0
    for k in range(5):
        links = [{(i, s) for i, s in enumerate(ss) if s != "."}
                 for ss in product("+.-", repeat=k)]
        for l, r in product(links, repeat=2):
            assert not path(into, same, reverse(l), l, middle, reverse(r),
                            r, same, out)
            count += 1
    # Direction matters in the seven-step test.
    first = same | {("-", "+")}
    last = reverse(first)
    assert not path(into, same, first, middle, last, same, out)
    assert path(into, same, last, middle, last, same, out)
    assert path(into, same, first, middle, first, same, out)
    assert path(into, same, first, middle | same, last, same, out)
    # One slot reaching both signs or changing sides can defeat the test.
    x, y = {(0, "+")}, {(0, "-")}
    assert path(into, reverse(x), y, middle, out)
    assert path(into, reverse(x | y), x | y, middle, out)
    assert path({("source", "t")}, {("t", "target")})
    print(count, "assignment pairs, both orientations and relaxed controls")


def partitions():
    # Independently variable sets of + copies need not synchronize.
    # Refine a slot into bit strings, independently on each side.
    for k in range(3, 9):
        cells = list(product([False, True], repeat=k))
        for a, b, c in product(range(k), repeat=3):
            def possible(i, j):
                return i[a] and j[c] and not (i[b] and j[b])

            # Separate the tests to avoid a search quadratic in cell count.
            found = (any(i[a] and not i[b] for i in cells) or
                     any(j[c] and not j[b] for j in cells))
            if k < 6:
                assert found == any(possible(i, j) for i, j in product(cells, repeat=2))
            assert found == (a != b or b != c)
    print("independent refinements through eight splits can defeat alignment")


LEAN = r"""namespace SplitComparison

universe u
variable {A : Type u}
def between (S T : A → Prop) (R : A → A → Prop) (m : A) : Prop :=
  (∀ i, S i → ¬ R i m) ∧ (∀ j, T j → ¬ R m j)

def apart (R : A → A → Prop) (x y : A) := ¬ R x y ∧ ¬ R y x

-- A value from the waiting tuple chosen for each finite list.
-- The two implications express the two possible replies.
theorem extend (S T : A → Prop) (R : A → A → Prop)
    (noLink : ∀ i, S i → ∀ j, T j → ¬ R i j)
    (next : List A → A)
    (toJ : ∀ L, ((∃ i, S i ∧ R i (next L)) ∨ (∃ x ∈ L, R x (next L))) →
        T (next L))
    (toI : ∀ L, ((∃ j, T j ∧ R (next L) j) ∨ (∃ x ∈ L, R (next L) x)) →
        S (next L))
    (L : List A) (ok : ∀ x ∈ L, between S T R x) :
    between S T R (next L) ∧ ∀ x ∈ L, apart R x (next L) := by
  constructor
  · constructor
    · intro i hi h
      exact noLink i hi _ (toJ L (.inl ⟨i, hi, h⟩)) h
    · intro j hj h
      exact noLink _ (toI L (.inl ⟨j, hj, h⟩)) j hj h
  · intro x hx
    constructor
    · intro h
      exact (ok x hx).2 _ (toJ L (.inr ⟨x, hx, h⟩)) h
    · intro h
      exact (ok x hx).1 _ (toI L (.inr ⟨x, hx, h⟩)) h

def builtList (next : List A → A) : Nat → List A
  | 0 => []
  | n+1 => next (builtList next n) :: builtList next n

theorem antichain (S T : A → Prop) (R : A → A → Prop)
    (noLink : ∀ i, S i → ∀ j, T j → ¬ R i j)
    (next : List A → A)
    (toJ : ∀ L, ((∃ i, S i ∧ R i (next L)) ∨ (∃ x ∈ L, R x (next L))) →
        T (next L))
    (toI : ∀ L, ((∃ j, T j ∧ R (next L) j) ∨ (∃ x ∈ L, R (next L) x)) →
        S (next L)) :
    ∀ i j : Nat, i < j → apart R (next (builtList next i)) (next (builtList next j)) := by
  have step := extend S T R noLink next toJ toI
  have ok (n : Nat) : ∀ x ∈ builtList next n, between S T R x := by
    induction n with
    | zero => intro x h; cases h
    | succ n ih =>
      intro x hx
      change x ∈ next (builtList next n) :: builtList next n at hx
      cases hx with
      | head => exact (step _ ih).1
      | tail _ h => exact ih x h
  intro i j hij
  apply (step _ (ok j)).2
  induction hij with
  | refl => exact .head _
  | step _ ih => exact .tail _ ih

#print axioms extend
#print axioms antichain

-- The two links are directed in opposite traversal orders.
theorem blocked {Sign : Type} (plus : Sign)
    (left mid right : Sign → Sign → Prop)
    (hl : ∀ b, left plus b → b = plus)
    (hm : ¬ mid plus plus)
    (hr : ∀ a, right a plus → a = plus) :
    ¬ ∃ i j, left plus i ∧ mid i j ∧ right j plus := by
  intro ex
  obtain ⟨i,j,li,mij,rj⟩ := ex
  rw [hl i li, hr j rj] at mij
  exact hm mij

theorem through {Sign Slots : Type} (s : Slots → Option Sign)
    (a b : Sign) (h : ∃ i, s i = some a ∧ s i = some b) : a = b := by
  obtain ⟨i,ha,hb⟩ := h
  exact Option.some.inj (ha.symm.trans hb)

#print axioms blocked
#print axioms through
end SplitComparison"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    else:
        assert len(sys.argv) == 1
        nesting()
        assignments()
        partitions()
