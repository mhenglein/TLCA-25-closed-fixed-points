# Agenda.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Chrono
-- a activations available in one written source, plus one idle choice.
theorem choices (a : Nat) : (a+1)^10 ≤ 2^(7*a+3) := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases small : a=0
    · subst a; decide
    have d := Nat.pow_le_pow_left (show 2*(a+1+1)≤3*(a+1) by omega) 10
    rw [Nat.mul_pow,Nat.mul_pow] at d
    rw [show 7*(a+1)+3=7*a+3+7 by omega,Nat.pow_add]
    omega

def countChoices : List Nat → Nat
 | [] => 1
 | a::r => (a+1)*countChoices r
def cost : List Nat → Nat
 | [] => 0
 | a::r => (7*a+3)+cost r

theorem packed (ls : List Nat) : (countChoices ls)^10 ≤ 2^(cost ls) := by
  induction ls with
  | nil => decide
  | cons a r ih =>
    rw [countChoices,cost,Nat.mul_pow,Nat.pow_add]
    exact Nat.mul_le_mul (choices a) ih

theorem spare (p : Nat) (nine : 9 ≤ p) : 19*p+16 ≤ 4*2^p := by
  induction p with
  | zero => omega
  | succ a ih =>
    by_cases h : a=8
    · subst a;decide
    have := ih (by omega)
    rw [Nat.pow_succ];omega

theorem budget {n i p b : Nat} {ls : List Nat}
    (size : cost ls+p≤n) (index : 2^n≤i+1) (half : b=i/2) (nine : 9≤p) :
    8*p*(countChoices ls)^10+7+11*p < 8*b := by
  have pos (l : List Nat) : 1 ≤ countChoices l := by
    induction l with
    | nil => exact Nat.le_refl 1
    | cons a r ih => exact Nat.mul_le_mul (show 1≤a+1 by omega) ih
  have minR := Nat.pow_le_pow_left (pos ls) 10
  rw [Nat.one_pow] at minR
  have small := Nat.pow_le_pow_right (show 0<2 by decide) size
  rw [Nat.pow_add] at small
  have bounds := Nat.mul_le_mul (packed ls) (spare p nine)
  rw [show 2^(cost ls)*(4*2^p)=4*(2^(cost ls)*2^p) by ac_rfl] at bounds
  rw [Nat.mul_add,Nat.mul_comm _ (19*p),Nat.mul_assoc] at bounds
  have extra := Nat.mul_le_mul_left (11*p) minR
  rw [Nat.mul_one,Nat.mul_assoc] at extra
  rw [Nat.mul_assoc 8 p]
  omega

-- A bounded potential on the overlapping ten-block states is impossible.
theorem walk {W E : Nat → Nat} (j J p b cap : Nat)
    (lim : ∀ l, W l ≤ cap)
    (growth : 8*(j+b) ≤ E j+7) (trim : J≤j) (drop : E j ≤ E J+p)
    (low : E 10 ≤ 10*p) (room : cap+7+11*p < 8*b)
    (len : 10≤J)
    (edge : ∀ k, 10≤k → k<J → W k + E (k+1) ≤ W (k+1) + E k + 8) :
    False := by
  have telesc (k : Nat) (ge : 10≤k) (le : k≤J) :
      E k ≤ W k + E 10 + 8*(k-10) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=9
      · subst k;change E 10 ≤ W 10 + E 10 + 8*(10-10);omega
      have := edge k (by omega) le
      have := ih (by omega) (by omega)
      omega
  have := telesc J len (Nat.le_refl _)
  have := lim J
  omega
#print axioms packed
#print axioms budget
#print axioms walk
end Chrono

```
