"""Print the size and cost checks for Lean on stdin."""
print(r"""import FrontierResearch
open FrontierResearch FrontierResearch.T
namespace Tower
set_option autoImplicit false

def nodes {A : Type} : T A → Nat
  | var _ => 1
  | lam body => nodes body + 1
  | app m n => nodes m + nodes n + 1

variable {A B : Type} {k : Nat}
theorem positive (m : T A) : 1 ≤ nodes m := by
  cases m <;> simp [nodes]

theorem renamed (r : A → B) (m : T A) : nodes (ren r m) = nodes m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ ll rr => simp only [ren, nodes, ll, rr]
  | lam _ a => simp only [ren, nodes, a]

theorem substituted (m : T A) (s : A → T B) (pos : 1 ≤ k) (b : ∀ x, nodes (s x) ≤ k) :
    nodes (sub s m) ≤ nodes m * k := by
  induction m generalizing B with
  | var x => simpa only [sub, nodes, Nat.one_mul] using b x
  | app m n l r =>
    have il := l s b
    have ir := r s b
    simp only [sub, nodes, Nat.add_mul, Nat.one_mul]
    omega
  | lam body a =>
    have lifted : ∀ x, nodes (up s x) ≤ k := by
      intro x
      cases x with
      | none => exact pos
      | some x => simpa only [up, renamed] using b x
    have ih := a (up s) lifted
    simp only [sub, nodes, Nat.add_mul, Nat.one_mul]
    omega

theorem binary (n : Nat) (pos : 1 ≤ n) : 2 ≤ 2^n := by
  simpa using Nat.pow_le_pow_right (show 0 < 2 by decide) pos

theorem growth {m n : T A} (h : Par m n) : nodes n ≤ 2 ^ nodes m := by
  induction h with
  | var x => simp [nodes]
  | @lam _ m n a ih =>
    have := binary _ (positive m)
    simp only [nodes, Nat.pow_succ]
    omega
  | @app _ m n p q a b ih jh =>
    have u := binary _ (positive m)
    have v := binary _ (positive n)
    have x := Nat.mul_le_mul_left (2 ^ nodes m) v
    have y := Nat.mul_le_mul_right (2 ^ nodes n) u
    simp only [nodes, Nat.pow_succ, Nat.pow_add]
    omega
  | @root _ m p n q l r ih jh =>
    have z : ∀ x, nodes (plug q x) ≤ nodes q := by
      intro x
      cases x with
      | none => exact Nat.le_refl _
      | some => exact positive q
    have lim := Nat.le_trans (substituted p (plug q) (positive q) z) (Nat.mul_le_mul ih jh)
    simp only [nodes, Nat.pow_succ, Nat.pow_add]
    rw [Nat.mul_right_comm (2 ^ nodes m) 2 (2 ^ nodes n)]
    omega

def sizeAt (s : Nat) : Nat → Nat
  | 0 => s
  | n+1 => 2 ^ sizeAt s n

-- Bound the cost in *single* contractions of r+1 complete developments.
-- The per-round assumption on cost is the inside-out traversal.
inductive Waves : Nat → T A → T A → Nat → Prop where
  | finish {u v : T A} {k : Nat} : Par u v → k ≤ nodes u → Waves 0 u v k
  | more {u v w : T A} {n k j : Nat} :
      Waves n u v k → Par v w → j ≤ nodes v → Waves (n+1) u w (k+j)

theorem twice (s : Nat) : 2*s ≤ 2^s := by
  induction s with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      rw [Nat.pow_succ]
      omega

theorem cost {u v : T A} {r q : Nat} (w : Waves r u v q) :
    q ≤ 2 * sizeAt (nodes u) r ∧ nodes v ≤ sizeAt (nodes u) (r+1) := by
  induction w with
  | finish h k =>
    refine ⟨?_, growth h⟩
    simp only [sizeAt]
    omega
  | @more u v w n k j old h c ih =>
    have x := twice (sizeAt (nodes u) n)
    change 2 * sizeAt (nodes u) n ≤ sizeAt (nodes u) (n+1) at x
    exact ⟨by omega, Nat.le_trans (growth h)
      (Nat.pow_le_pow_right (show 0 < 2 by decide) ih.2)⟩

theorem duration {u v : T A} {r q L : Nat} (w : Waves r u v q)
    (projection : L ≤ 2 * 4^q) : L ≤ 2 * 4^(2 * sizeAt (nodes u) r) :=
  Nat.le_trans projection (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (cost w).1))

-- Numeric part of the loop induction. M bounds the old state aliases.
-- d at 0, f at M+1, k/g at M+2, p/l at M+3, z/v at M+4, s at M+5.
def prev (n : Nat) := 5*n+1

theorem next {j n s p : Nat} (hn : n ≤ j+2) (hs : s ≤ prev j + 5)
    (hp : p ≤ prev j + 3) : max n (max s p) ≤ prev (j+1) := by
  unfold prev at *
  omega

#print axioms next
#print axioms duration
#print axioms growth
#print axioms cost
end Tower""")
