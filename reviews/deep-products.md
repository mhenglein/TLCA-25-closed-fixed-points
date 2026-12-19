# Checks for infinite products and shifts

19 December 2026 · [Proof](../notes/deep-products.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865180704) · Base `fd6d1745bdd0c3207ff7acb01185c314e62cc01d`

## Proof review

* One independent reading checked the [symmetric distances](../notes/symmetric-pins.md#2-several-paths-at-once) for each computably enumerable theory and the [two-colour inequality](../notes/product-paths.md#2-what-happens-to-paths). In the finite-prefix argument neither the list of equations nor a convergent subsequence is claimed computable. Commutation is needed only eventually for each pair. The reader strengthened the intersection to metric closures and pointed out the special case x=x²y.
* A second reading checked the unequal-offset test and supplied the stream f(y,x). Its value uses the extra last argument x under a variable head. Merely picking the constant stream K y would lose the x label. A first exceptional return makes each factor a power of one element. The test for equality does not compare multiplicities along arbitrary noncommutative divisibility.
* The first idea sought exact inverse histories of the map on pairs. When a commutes with all the tails it suffices to arrange zᵢ=a zᵢ₊₁³. Then the pair (zᵢ,azᵢ) is the transform of the next pair. The proof uses only the presence of all finite prefixes aⁿ. This avoids both the cube and the commutation assumption for those tails.
* Taking a maximal extension separating arbitrary x,ax and concluding that d(e,a) is finite would be invalid. The theorem about **all** translations uses the maximal extensions at 0,e. On the other hand (4) pays explicitly for each connection to the chosen source pair.
* Final readings of the written argument confirmed (4), (6), the arbitrary-c construction and the label proof. The statement now distinguishes being fixed from being the only point with arbitrarily deep preimages, and repeats the hypothesis at free arguments.

## Replay

The Lean question was whether the discrete estimate including rounding makes arbitrary prefixes suffice even without commutativity, and whether a first exceptional return detects precisely the unequal offsets. For the distance argument restrict to the finite-distance component of e before scaling. It is closed under multiplication because e²=e and the tolerance is compatible. Here the paths are finite. The component can have infinitely many elements. For the terminal calculation alone d can be identically zero.

`System.half` assumes the two-colour inequality in integer form. `shrink` bounds the distance at exponent (3ʳ−1)/2 by k when the starting distance is at most 2ʳk. `orbit` derives adjacency for any element with arbitrary prefixes. `terminal` checks both directions of the offset test even when a tested index is the last stage. The λ constructions, their self-reference, the limiting pseudometric and the theory statements remain ordinary proofs.

Pinned Lean 4.33.1 through stdin from `formal/`. Only `Std` is imported.

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/deep-products.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
'Deep.formula' depends on axioms: [propext, Quot.sound]
'Deep.shrink' depends on axioms: [propext, Quot.sound]
'Deep.orbit' depends on axioms: [propext, Quot.sound]
'Deep.terminal' depends on axioms: [propext, Quot.sound]
```

```lean
import Std
namespace Deep
set_option autoImplicit false

structure System (A : Type) where
  e : A
  m : A → A → A
  unitL : ∀ u, m e u = u
  unitR : ∀ u, m u e = u
  assoc : ∀ u v w, m (m u v) w = m u (m v w)
  d : A → A → Nat
  right : ∀ u v t, d (m u t) (m v t) ≤ d u v
  half : ∀ u v, m u v = m v u →
    2 * d (m (m u u) v) (m u (m v v)) ≤ d u v + 1

variable {A : Type} (S : System A)
local infixl:65 " ⊙ " => S.m

def power (a : A) : Nat → A
  | 0 => S.e
  | i+1 => S.m a (power a i)

theorem add (a : A) (i j : Nat) :
    power S a i ⊙ power S a j = power S a (i+j) := by
  induction i with
  | zero => simp [power, S.unitL]
  | succ i ih =>
    rw [power, S.assoc, ih, Nat.succ_add, power]

def index : Nat → Nat
  | 0 => 0
  | r+1 => 3 * index r + 1

theorem formula (r : Nat) : 2 * index r + 1 = 3^r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [index, Nat.pow_succ, ← ih]
    omega

theorem lower (a : A) (i : Nat) :
    2 * S.d (power S a (3*i+1)) (power S a (3*i+1+1)) ≤
      S.d (power S a i) (power S a (i+1)) + 1 := by
  have h := S.half (power S a i) (power S a (i+1)) (by
    rw [add, add, Nat.add_comm])
  simp only [add] at h
  rwa [show 3*i+1 = i+i+(i+1) by omega,
       show i+i+(i+1)+1 = i+(i+1+(i+1)) by omega]

theorem shrink (a : A) (r k : Nat) (h : S.d S.e a ≤ 2^r * k) :
    S.d (power S a (index r)) (power S a (index r + 1)) ≤ k := by
  induction r generalizing k with
  | zero => simpa [index, power, S.unitR] using h
  | succ r ih =>
    have g := ih (2*k) (by rw [← Nat.mul_assoc, ← Nat.pow_succ]; exact h)
    have q := lower S a (index r)
    rw [index]
    omega

theorem orbit (a z : A) (factor : ∀ n, ∃ t, z = power S a n ⊙ t) :
    S.d z (a ⊙ z) ≤ 1 := by
  let r := S.d S.e a
  have h := shrink S a r 1 (by
    rw [Nat.mul_one]
    exact Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨t, ht⟩ := factor (index r)
  rw [ht, ← S.assoc]
  exact Nat.le_trans (S.right _ _ t) h

theorem terminal (a : A) (z : Nat → A) (N i j p q : Nat)
    (inj : ∀ r s, power S a r = power S a s → r = s)
    (last : z N = S.e) (step : ∀ k, k < N → z k = a ⊙ z (k+1))
    (hi : i ≤ N) (hj : j ≤ N) :
    power S a p ⊙ z i = power S a q ⊙ z j ↔ p+j = q+i := by
  have aux : ∀ k l, l+k = N → z l = power S a k := by
    intro k
    induction k with
    | zero =>
      intro l h
      rw [show l = N by omega]
      exact last
    | succ k ih =>
      intro l h
      rw [step l (by omega), ih (l+1) (by omega), power]
  rw [aux (N-i) i (by omega), aux (N-j) j (by omega), add, add]
  constructor
  · intro h
    have := inj _ _ h
    omega
  · intro h
    rw [show p+(N-i) = q+(N-j) by omega]

end Deep
#print axioms Deep.formula
#print axioms Deep.shrink
#print axioms Deep.orbit
#print axioms Deep.terminal
```
