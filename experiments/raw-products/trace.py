"""Exhaustive small comparisons for raw-products.md, no random input."""
from itertools import combinations, combinations_with_replacement, product
import json
import sys


LEAN = r'''namespace RawProducts
set_option autoImplicit false

variable {D : Type} (m : D → D → D)
local infixl:70 " ⋆ " => m

def Factors (e x : D) : Prop := ∃ y, e = x ⋆ y
def ProductBits (b : D → Prop) : Prop :=
  ∀ x y : D, b (x ⋆ y) ↔ b x ∧ b y

theorem bitsOfIdem (A : ∀ x y z : D, x ⋆ y ⋆ z = x ⋆ (y ⋆ z))
    (C : ∀ x y : D, x ⋆ y = y ⋆ x)
    (e : D) (ie : e ⋆ e = e) :
    ProductBits m (Factors m e) := by
  intro x y
  constructor
  · rintro ⟨v,h⟩
    exact ⟨⟨y ⋆ v, h.trans (A _ _ _)⟩, ⟨x ⋆ v, by rw [h,C x y, A]⟩⟩
  · rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
    refine ⟨a ⋆ b, ?_⟩
    calc
      _ = e ⋆ e := ie.symm
      _ = x ⋆ a ⋆ (y ⋆ b) := (congrArg (fun t => t ⋆ e) p).trans (congrArg (m (x ⋆ a)) q)
      _ = x ⋆ y ⋆ (a ⋆ b) := by rw [A, ← A a, C a y, A y, A]

theorem forcing (A : ∀ x y z : D, x ⋆ y ⋆ z = x ⋆ (y ⋆ z))
    (C : ∀ x y : D, x ⋆ y = y ⋆ x)
    (e x : D) (ie : e ⋆ e = e) :
    (∀ b, ProductBits m b → b e → b x) ↔ Factors m e x := by
  constructor
  · intro h
    exact h _ (bitsOfIdem m A C e ie) ⟨e,ie.symm⟩
  · rintro ⟨y,hy⟩ b bits he
    rw [hy] at he
    exact ((bits x y).mp he).1

theorem variableBit (A : ∀ x y z : D, x ⋆ y ⋆ z = x ⋆ (y ⋆ z))
    (C : ∀ x y : D, x ⋆ y = y ⋆ x)
    (o z e : D) (one : ∀ x : D, o ⋆ x = x)
    (zero : ∀ x : D, z ⋆ x = z) (ie : e ⋆ e = e) :
    (e ≠ o ∧ e ≠ z) ↔
    ∃ b c : D → Prop, ProductBits m b ∧ ProductBits m c ∧
      b o ∧ c o ∧ ¬ b z ∧ ¬ c z ∧ b e ∧ ¬ c e := by
  constructor
  · rintro ⟨ho,hz⟩
    refine ⟨Factors m e, Factors m o, bitsOfIdem m A C e ie,
      bitsOfIdem m A C o (one o), ⟨e,(one e).symm⟩, ⟨o,(one o).symm⟩,
      ?_, ?_, ⟨e,ie.symm⟩, ?_⟩
    · rintro ⟨x,h⟩
      exact hz (h.trans (zero x))
    · rintro ⟨x,h⟩
      have p := h.trans (zero x)
      exact hz (by rw [← one e, p, zero])
    · rintro ⟨x,h⟩
      apply ho
      calc
        _ = o ⋆ e := (one e).symm
        _ = e ⋆ (e ⋆ x) := by rw [C o, h]
        _ = o := by rw [← A, ie, ← h]
  · rintro ⟨b,c,_,_,_,hc,hb,_,p,q⟩
    exact ⟨fun eq => q (eq.symm ▸ hc), fun eq => hb (eq ▸ p)⟩

#print axioms bitsOfIdem
#print axioms forcing
#print axioms variableBit
end RawProducts'''


def check(test):
    if not test:
        raise AssertionError("comparison failed")


def closure(start, equations):
    reached = set(start)
    while True:
        old = len(reached)
        for u, v in equations:
            if reached.issuperset(u):
                reached.update(v)
            if reached.issuperset(v):
                reached.update(u)
        if len(reached) == old:
            return reached


def value(word, bits):
    return int(all(bits[i] for i in word))


def presentations():
    # Force letter 0 to be the absorbing element. Words have length 0,1,2.
    letters = range(4)
    words = [()] + [(i,) for i in letters] + list(combinations_with_replacement(letters, 2))
    zero = [((0, i), (0,)) for i in letters]
    tables = collapsed = starts = 0
    for a, b in combinations(combinations(words, 2), 2):
        table = [a, b] + zero
        # Independent check: all truth-table assignments, including all ones.
        models = [bits for bits in product(range(2), repeat=4)
                  if all(value(u, bits) == value(v, bits) for u, v in table)]
        tables += 1
        collapsed += all(bits[0] for bits in models)
        for w in words:
            forced = {i for i in letters if all(bits[i] for bits in models if value(w, bits))}
            check(closure(w, table) == forced)
            starts += 1
    # Committing to zero at an undecided idempotent.
    old = zero + [((1, 1), (1,))]
    unit, kill = ((1,), ()), ((1,), (0,))
    check(closure((), old) == set() and closure((1,), old) == {1})
    check(closure((), old+[unit]) == {1})
    check(0 in closure((), old+[kill, unit]))
    return dict(tables=tables, collapsed=collapsed, starts=starts)


def monoids():
    counts = {}
    for n in range(2, 6):
        letters = range(n)
        pairs = list(combinations_with_replacement(range(2, n), 2))
        checked = by_power = variable = 0
        for row in product(letters, repeat=len(pairs)):
            table = [[0]*n for _ in letters]
            for i in letters:
                table[i][1] = table[1][i] = i
            for (i, j), a in zip(pairs, row):
                table[i][j] = table[j][i] = a
            if any(table[i][table[j][k]] != table[table[i][j]][k]
                   for i, j, k in product(letters, repeat=3)):
                continue
            checked += 1
            equations = [((i, j), (table[i][j],)) for i, j in combinations_with_replacement(letters, 2)]
            equations.append(((1,), ()))
            # Enumerate all characters independently of the marking algorithm.
            characters = [(0, 1) + bits for bits in product(range(2), repeat=n-2)
                          if all(value(u, (0, 1)+bits) == value(v, (0, 1)+bits)
                                 for u, v in equations)]
            for i in letters:
                powers = set()
                x = 1
                while x not in powers:
                    powers.add(x)
                    x = table[x][i]
                divisors = {d for d in letters if powers.intersection(table[d])}
                reached = closure((i,), equations)
                check(divisors == reached)
                by_power += 1
                if table[i][i] == i:
                    vals = {bits[i] for bits in characters}
                    check((i == 0) == (0 in reached) == (vals == {0}))
                    check((i == 1) == (i in closure((), equations)) == (vals == {1}))
                    check((i >= 2) == (len(vals) == 2))
                    variable += i >= 2
        counts[n] = dict(monoids=checked, power_tests=by_power, variable_idempotents=variable)
    return counts


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif sys.argv[1:]:
        raise SystemExit("expected no arguments or --stdin")
    else:
        print(json.dumps(dict(presentations=presentations(), monoids=monoids()),
                         indent=2, sort_keys=True))
