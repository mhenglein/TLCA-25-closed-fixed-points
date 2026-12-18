"""Finite checks for selector-blocks.md. No search through lambda terms."""
from itertools import product
import sys


def entails(equations, left, right):
    """Least congruence on ground subterms of these first-order equations."""
    terms = {}

    def visit(x):
        if x in terms:
            return
        terms[x] = len(terms)
        if isinstance(x, tuple):
            for child in x[1:]:
                visit(child)

    for a, b in equations + [(left, right)]:
        visit(a)
        visit(b)
    while True:
        size = len(set(terms.values()))
        edges = list(equations)
        seen = {}
        for x in terms:
            if isinstance(x, tuple):
                key = (x[0], tuple(terms[y] for y in x[1:]))
                edges.append((x, seen.setdefault(key, x)))
        for a, b in edges:
            ta, tb = terms[a], terms[b]
            if ta != tb:
                terms = {x: ta if label == tb else label for x, label in terms.items()}
        if len(set(terms.values())) == size:
            return terms[left] == terms[right]


def equations():
    p, s, t, v, u, w = "pstvuw"
    axioms = []
    for op, r in zip("TVUW", (t, v, u, w)):
        axioms.extend([((op, p, r, s), p), ((op, r, s, r), s)])

    # Each R names the same term producing the two coordinates from five
    # closed parameters. Only these two unfoldings are asserted.
    def build(a, b, c, d, e):
        term = ("R", a, b, c, d, e)
        first, second = ("fst", term), ("snd", term)
        h = ("U", first, a, b)
        k = ("W", p, second, h)
        val = ("V", k, c, d)
        axioms.extend([(first, ("T", e, h, val)), (second, val)])
        return h, k, first, second

    hx, kx, _, _ = build(u, s, s, v, p)
    _, _, z1, z2 = build(s, u, v, s, t)
    replies = [(t, hx), (v, kx), (u, z1), (w, z2)]
    assert entails(axioms + replies, p, s)
    for i in range(len(replies)):
        assert not entails(axioms + replies[:i] + replies[i + 1:], p, s)
    print("ground equations: p = s. Removing each of 4 replies loses entailment.")


def hitting(family, size):
    # Search all leaf sets, independently of levels or predicted bound.
    return min(x.bit_count() for x in range(1 << size)
               if all(x & member for member in family))


def selections(family, m, depth):
    if depth == 0:
        return {1}
    sub = selections(family, m, depth - 1)
    shift = m ** (depth - 1)
    out = set()
    for row in family:
        children = [sub if row & (1 << j) else {0} for j in range(m)]
        for choice in product(*children):
            out.add(sum(x << (j * shift) for j, x in enumerate(choice)))
    return out


def trees():
    tested = 0
    for m, depth in [(1, 2), (2, 2), (2, 3), (3, 2)]:
        for mask in range(1, 1 << (2**m - 1)):
            family = [t for t in range(1, 1 << m) if (mask >> (t - 1)) & 1]
            leaves = selections(family, m, depth)
            expected = hitting(family, m) ** depth
            assert hitting(leaves, m**depth) == expected
            tested += 1
        if m == 3:
            major = [x for x in range(1, 1 << m) if x.bit_count() > m // 2]
            assert hitting(selections(major, m, depth), m**depth) == 4
    print(f"recursive selections: {tested} nonempty family/depth pairs")


def events(m):
    # Enumerate pairs of disjoint sets, then every family meeting the two
    # cross-intersection conditions, including pairs with an empty side.
    all_bits = range(1 << m)
    candidates = [(a, b) for a in all_bits for b in all_bits if not a & b]
    count, largest = 0, 0

    def extend(rest, taken):
        nonlocal count, largest
        if taken:
            count += 1
            largest = max(largest, len(taken))
            used = set()
            for a, b in taken:
                block = {x for x in all_bits if not x & a and x & b == b}
                assert used.isdisjoint(block)
                assert len(block) == 2 ** (m - (a | b).bit_count())
                used |= block
        for i, (a, b) in enumerate(rest):
            keep = [(c, d) for c, d in rest[i + 1:] if a & d and b & c]
            extend(keep, taken + [(a, b)])

    extend(candidates, [])
    print(f"bit events on {m} positions: {count} families, largest {largest}")


LEAN = r'''import Std
namespace Slots
variable {I : Type}
def CanForce (H : (I → Prop) → Prop) : Nat → (List I → Nat) → Prop
  | 0, cost => cost [] = 0
  | n+1, cost => ∃ J, H J ∧ ∀ i, J i → CanForce H n (fun p => cost (i :: p))
def total (L : List I) : Nat → (List I → Nat) → Nat
  | 0, cost => cost []
  | n+1, cost => (L.map (fun i => total L n (fun p => cost (i :: p)))).sum
theorem sum_bound (k : Nat) (w : I → Nat) (p : I → Bool)
    (h : ∀ i, p i = true → k ≤ w i) (L : List I) :
    k * (L.filter p).length ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rename_i act
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm (w a)]
      exact Nat.add_le_add ih (h a act)
    · exact Nat.le_trans ih (Nat.le_add_left _ _)
theorem tree_bound (H : (I → Prop) → Prop) (L : List I) (τ : Nat)
    (hit : ∀ p : I → Bool, (∀ J, H J → ∃ i, J i ∧ p i = true) →
                         τ ≤ (L.filter p).length)
    (n : Nat) (cost : List I → Nat) (blocked : ¬ CanForce H n cost) :
    τ ^ n ≤ total L n cost := by
  induction n generalizing cost with
  | zero =>
    simp [CanForce] at blocked
    rw [Nat.pow_zero, total]
    exact Nat.pos_of_ne_zero blocked
  | succ n ih =>
    let w := fun i => total L n (fun p => cost (i :: p))
    let p := fun i => decide (τ ^ n ≤ w i)
    have h : ∀ J, H J → ∃ i, J i ∧ p i = true := by
      intro J hj
      apply Classical.byContradiction
      intro fail
      apply blocked
      refine ⟨J,hj,?_⟩
      intro i hi
      apply Classical.byContradiction
      intro child
      exact fail ⟨i,hi,decide_eq_true (ih _ child)⟩
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (hit p h))
      (sum_bound _ w p (fun _ e => of_decide_eq_true e) L)
#print axioms tree_bound
end Slots

namespace Four
variable {A : Type}
def Fires (p s r : A) (C : A → A → A → A) : Prop :=
  C p r s = p ∧ C r s r = s

theorem conflict (p s t v u w : A)
    (T V U W : A → A → A → A)
    (ht : Fires p s t T) (hv : Fires p s v V)
    (hu : Fires p s u U) (hw : Fires p s w W)
    (R : A → A → A → A → A → A × A) (X Z : A × A)
    (cx : X = R u s s v p) (cz : Z = R s u v s t)
    (tx : t = U X.1 u s) (vx : v = W p X.2 t)
    (uz : u = Z.1) (wz : w = Z.2)
    (x₂ : X.2 = V (W p X.2 (U X.1 u s)) s v)
    (x₁ : X.1 = T p (U X.1 u s) X.2)
    (z₂ : Z.2 = V (W p Z.2 (U Z.1 s u)) v s)
    (z₁ : Z.1 = T t (U Z.1 s u) Z.2) :
    p = s := by
  rw [← tx, ← vx, hv.2] at x₂
  rw [← tx, x₂, ht.1] at x₁
  have tp : t = p := by rw [tx, x₁, hu.1]
  have hy : U Z.1 s u = s := by rw [← uz, hu.2]
  have ky : W p Z.2 (U Z.1 s u) = p := by rw [hy, ← wz, hw.1]
  rw [ky, hv.1] at z₂
  rw [hy, z₂, ← tp, ht.2] at z₁
  have us := uz.trans z₁
  have wp := wz.trans z₂
  have vs : v = s := by rw [vx, tp, x₂, ← wp, hw.2]
  have e : X = Z := by rw [cx, cz, us, vs, tp]
  exact x₁.symm.trans ((congrArg Prod.fst e).trans z₁)
#print axioms conflict

theorem clamp (p s : A)
    (bad : p ≠ s → ∃ t, ∀ C : A → A → A → A, ¬ Fires p s t C)
    (N : A → A → A → A → A)
    (h₁ : ∀ t, N t p t s = p) (h₂ : ∀ t, N t t s t = s) :
    p = s := by
  exact Classical.byContradiction fun ne =>
    let ⟨r,hn⟩ := bad ne
    hn (N r) ⟨h₁ r,h₂ r⟩
#print axioms clamp
end Four
'''


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN)
    elif len(sys.argv) == 1:
        equations()
        trees()
        events(4)
    else:
        raise SystemExit("usage: replay.py [--stdin]")
