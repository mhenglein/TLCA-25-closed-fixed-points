"""Finite controls for the multiplication tests. Use --stdin for Lean."""
import itertools as it
import json
import sys
from collections import Counter
from functools import cache


LEAN = r'''import FrontierResearch.Spectrum

namespace FrontierResearch.CornerRows
open T Spectrum Projection
local infixl:70 " ·ₗ " => T.app

variable {D : Type} (op : D → D → D)
local infixl:75 " ⬝ " => op

theorem absorb (u : D → D) (a b : D)
    (L : ∀ s, s ⬝ u s = a) (R : ∀ s, u s ⬝ s = b)
    (assoc : ∀ s t w, s ⬝ t ⬝ w = s ⬝ (t ⬝ w))
    (fl : ∀ s, ∃ y, s ⬝ y = y) (fr : ∀ s, ∃ y, y ⬝ s = y) :
    a = b ∧ ∀ s, s ⬝ a = a ∧ a ⬝ s = a := by
  have l (s : D) : s ⬝ a = a := by
    obtain ⟨y,h⟩ := fl s
    rw [← L y, ← assoc, h]
  have r (s : D) : b ⬝ s = b := by
    obtain ⟨y,h⟩ := fr s
    rw [← R y, assoc, h]
  have e := (l b).symm.trans (r a)
  exact ⟨e, fun s => ⟨l s, by rw [e,r]⟩⟩

theorem inverse (z e : D)
    (assoc : ∀ s t w, s ⬝ t ⬝ w = s ⬝ (t ⬝ w))
    (zero : ∀ x, x ⬝ z = z ∧ z ⬝ x = z)
    (idem : ∀ x, x ⬝ x = x → x = e ∨ x = z)
    (s x : D) (h : x ⬝ s ⬝ x = x) (ne : x ≠ z) :
    x ⬝ s = e ∧ s ⬝ x = e := by
  constructor
  · rcases idem (x ⬝ s) (by rw [← assoc, h]) with p|p
    · exact p
    · rw [p, (zero x).2] at h
      exact (ne h.symm).elim
  · rcases idem (s ⬝ x) (by rw [assoc, ← assoc x, h]) with p|p
    · exact p
    · rw [assoc,p, (zero x).1] at h
      exact (ne h.symm).elim

def row (Q : Closed) : Closed := lam (lam
  (ren some (ren some Q) ·ₗ
    (ren some (ren some Q) ·ₗ var none ·ₗ var (some none)) ·ₗ var none))

theorem rowBeta (Q s x : Closed) :
    Beta (row Q ·ₗ s ·ₗ x) (Q ·ₗ (Q ·ₗ x ·ₗ s) ·ₗ x) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub, up, plug, BohmSeed.shift, cancel]
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl

structure Realizes (D : Type) (f : D → D → D) where
  d : D → Closed
  r : Closed → D
  stable : ∀ {X Y : Closed}, Beta X Y → r X = r Y
  split : ∀ x, r (d x) = x
  Q : Closed
  run : ∀ X Y, Beta (Q ·ₗ X ·ₗ Y) (d (f (r X) (r Y)))

variable (c : Realizes D op)

theorem read (s : D) (X : Closed) :
    Fixed (row c.Q ·ₗ c.d s) X ↔ ∃ x, x ⬝ s ⬝ x = x ∧ Beta X (c.d x) := by
  have a := (rowBeta c.Q (c.d s) X).trans
    ((Beta.app (Beta.app .refl (c.run X (c.d s))) .refl).trans
      (c.run (c.d (op (c.r X) (c.r (c.d s)))) X))
  rw [c.split, c.split] at a
  constructor
  · intro h
    have b := h.symm.trans a
    have eq := c.stable b
    rw [c.split] at eq
    rw [← eq] at b
    exact ⟨_,eq.symm,b⟩
  · rintro ⟨x,h,p⟩
    rw [c.stable p,c.split,h] at a
    exact a.trans p.symm

theorem spectrum (z e : D) (ne : e ≠ z)
    (unit : ∀ x, x ⬝ e = x)
    (zero : ∀ x, x ⬝ z = z ∧ z ⬝ x = z)
    (idem : ∀ x, x ⬝ x = x → x = e ∨ x = z) (n : Nat) :
    Exactly (Fixed (chain (row c.Q) n ·ₗ c.d e)) (n+1) := by
  apply every (B := c.d z)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    have eq := c.stable h
    rw [c.split,c.split] at eq
    exact ne eq
  · intro X
    rw [read]
    constructor
    · rintro ⟨x,h,p⟩
      rw [unit] at h
      rcases idem x h with rfl|rfl
      · exact .inl p
      · exact .inr p
    · rintro (p|p)
      · exact ⟨e, by rw [unit,unit], p⟩
      · exact ⟨z, by rw [unit,(zero z).1], p⟩
  · intro X
    rw [read]
    constructor
    · rintro ⟨x,h,p⟩
      rw [(zero x).1, (zero x).2] at h
      rwa [h]
    · exact fun p => ⟨z, by rw [(zero z).1,(zero z).1], p⟩

#print axioms absorb
#print axioms inverse
#print axioms read
#print axioms spectrum
end FrontierResearch.CornerRows
'''


def semigroups():
    # Direct satisfaction on ordered pairs vs a partition into groups of units.
    counts = Counter()
    for n in range(1, 4):
        d = range(n)
        for tab in it.product(d, repeat=n*n):
            def mul(x, y):
                return tab[n*x+y]

            if not all(mul(mul(x, y), z) == mul(x, mul(y, z))
                       for x, y, z in it.product(d, repeat=3)):
                continue
            counts["associative"] += 1
            idem = {x for x in d if mul(x, x) == x}
            zeros = {x for x in d if all(mul(y, x) == mul(x, y) == x for y in d)}
            # In the proof, finite range gives constant left and right products.
            # Here test just the consequences of those constants when available.
            const = set.intersection(*[
                {(mul(s, u), mul(u, s)) for u in d if mul(mul(u, s), u) == u}
                for s in d])
            both = all(any(mul(s, y) == y for y in d) and
                       any(mul(y, s) == y for y in d) for s in d)
            for a, b in const:
                if both:
                    assert a == b and a in zeros
                    counts["constant_choices_with_fixed_translations"] += 1
                elif not zeros:
                    counts["counterexamples_without_fixed_translations"] += 1
            for e in idem:
                corner = {mul(mul(e, x), e) for x in d}
                local_z = {x for x in corner if all(mul(y, x) == mul(x, y) == x for y in corner)}
                if len(idem & corner) != 2 or not local_z:
                    continue
                z, = local_z
                for s in corner:
                    solutions = {x for x in d if
                                 mul(mul(mul(mul(e, x), e), s), mul(mul(e, x), e)) == x}
                    units = {x for x in corner if mul(x, s) == mul(s, x) == e}
                    assert solutions == {z} | units
                    counts["inverse_rows"] += 1
            if any(mul(x, y) != mul(y, x) for x, y in it.product(d, repeat=2)):
                continue
            counts["commutative"] += 1
            blocks = {}
            for e in idem:
                blocks[e] = {x for x in d if mul(e, x) == x and
                             any(mul(x, y) == e and mul(e, y) == y for y in d)}
            for a, b, c, f in it.product(range(3), repeat=4):
                if b*c == 0 or a+b+c+f == 2:
                    continue  # Only strongly connected systems with branching.
                for s, t in it.product([*d, None], repeat=2):
                    def row(i, j, k, x, y):
                        word = ([k] if k is not None else []) + [x]*i + [y]*j
                        z = word[0]
                        for w in word[1:]:
                            z = mul(z, w)
                        return z

                    direct = {(x, y) for x, y in it.product(d, repeat=2) if
                              (row(a, b, s, x, y), row(c, f, t, x, y)) == (x, y)}
                    by_group = []
                    for e, group in blocks.items():
                        def coefficient(k):
                            return e if k is None else mul(e, k)

                        v, w = coefficient(s), coefficient(t)
                        if v in group and w in group:
                            by_group.extend((x, y) for x, y in it.product(group, repeat=2) if
                                            (row(a, b, v, x, y), row(c, f, w, x, y)) == (x, y))
                    assert direct == set(by_group) and len(direct) == len(by_group)
                    for x, y in direct:
                        for e, group in blocks.items():
                            if x in group:
                                lifts = [(mul(x, u), mul(y, u)) for u in idem if mul(u, e) == u]
                                assert set(lifts) <= direct and len(set(lifts)) == len(lifts)
                    counts["branch_systems"] += 1
                    counts["branch_solutions"] += len(direct)
    return counts


def terms():
    # Program outputs are 0, a sorted word (including the empty word), or unknown.
    letters = range(3)
    words = [w for k in range(4) for w in it.combinations_with_replacement(letters, k)]
    programs = [None, 0] + [w for w in words if len(w) <= 2]
    counts = Counter()

    def join(fields):
        return 0 if 0 in fields else tuple(sorted(it.chain.from_iterable(fields)))

    for p in it.product(programs, repeat=3):
        @cache
        def path(i, seen):
            if i in seen or p[i] == 0:
                return 0
            if p[i] is None:
                return (i,)
            return join([path(j, seen | {i}) for j in p[i]])

        direct = [path(i, frozenset()) for i in letters]
        # Alternative: evaluate available nodes until no move. Every remaining
        # node can reach an instruction cycle, even if not itself on that cycle.
        done = {i: (i,) if p[i] is None else 0 for i in letters if p[i] in (None, 0)}
        while True:
            batch = {i: join([done[j] for j in p[i]]) for i in letters
                     if i not in done and all(j in done for j in p[i])}
            if not batch:
                break
            done.update(batch)
        assert direct == [done.get(i, 0) for i in letters]
        for i in letters:
            if p[i] not in (None, 0):
                assert direct[i] == join([direct[j] for j in p[i]])
        for w in words:
            x = join([direct[j] for j in w])
            assert (x == join([x, x])) == (x in (0, ()))
            counts["words"] += 1
        counts["tables"] += 1
        counts["reaches_cycle"] += int(len(done) < len(direct))
    return counts


def interruptions():
    # Posets in linear extension order. Run the finite prefix forced by a
    # hypothetical alarm with exponent 1 at i and exponent 0 elsewhere.
    counts = Counter()
    vertices = range(4)
    pairs = list(it.combinations(vertices, 2))
    for bits in it.product(range(2), repeat=len(pairs)):
        order = {p for p, bit in zip(pairs, bits) if bit}
        if any((a, c) not in order for a, b in order for x, c in order if b == x):
            continue
        counts["orders"] += 1
        for h in range(5):
            for i in vertices:
                @cache
                def exponent(j, t):
                    if t == h:
                        return int(j == i)
                    return exponent(j, t+1) + sum(exponent(k, 0) for k in range(t+1)
                                                   if (k, j) in order)
                weights = [exponent(j, 0) for j in vertices]
                assert weights[i] == 1
                for diff in it.product(range(-2, 3), repeat=4):
                    if diff[i] <= 0 or any(diff[j] and (i, j) in order for j in vertices):
                        continue
                    assert sum(a*b for a, b in zip(diff, weights)) == diff[i]
                    counts["positive_maximal"] += 1
    return counts


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert not sys.argv[1:] and __debug__
        print(json.dumps({"operations": semigroups(), "names": terms(),
                          "alarms": interruptions()}, indent=2, sort_keys=True))
