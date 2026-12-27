# Window.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- §28.2. A moving address can be used once. Check cancellation
   and the shared tail threshold for arbitrary relative shifts. -/
namespace Geometry.Window
set_option autoImplicit false
variable {A : Type} {s t u k d : Nat} {b p a : Nat → A → Nat}

def window (w : Nat → A → Nat) (i : Nat) (x : A) : Nat → Nat
 | 0 => 0
 | n+1 => window w i x n + w (i+n) x

theorem advance (w : Nat → A → Nat) (i : Nat) (x : A) (n : Nat) :
    window w (i+1) x n + w i x = window w i x (n+1) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    change window w (i+1) x n + w (i+1+n) x + w i x =
      window w i x (n+1) + w (i+(n+1)) x
    rw [show i+1+n = i+(n+1) from by omega]
    omega

theorem periodic (per : ∀ i x, p (i+d) x = p i x) (i j : Nat) (x : A) :
    window p (i+j) x d = window p i x d := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    have q := advance p (i+j) x d
    change window p (i+j+1) x d + p (i+j) x =
      window p (i+j) x d + p (i+j+d) x at q
    rw [per, ih] at q
    omega

def Balance (p a : Nat → A → Nat) (s t u : Nat) :=
  ∀ i x, p (i+s) x + a (i+s) x + a (i+t) x ≤ p (i+u) x + a (i+u) x

theorem add (bal : Balance p a s t u) (i : Nat) (x : A) (n : Nat) :
  window p (i+s) x n + window a (i+s) x n + window a (i+t) x n ≤
    window p (i+u) x n + window a (i+u) x n := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
    simp only [window, show i+s+n = i+n+s from by omega,
      show i+t+n = i+n+t from by omega, show i+u+n = i+n+u from by omega]
    have q := bal (i+n) x
    omega

theorem fewer (ineq : ∀ i x, b (i+s) x + b (i+t) x ≤ b (i+u) x)
    (bound : ∀ i x, b i x ≤ d) :
    ∃ k, ∀ i x, k ≤ i → b i x = 0 := by
  induction d generalizing b with
  | zero =>
    exact ⟨0,fun i x _ => Nat.eq_zero_of_le_zero (bound i x)⟩
  | succ d ih =>
    let c := fun i x => b (i + (s+t)) x
    have low : ∀ i x, c i x ≤ d := by
      intro i x
      have l := ineq (i+t) x
      have r := ineq (i+s) x
      have z := ineq (i+u) x
      have w := bound (i+u+u) x
      dsimp [c]
      rw [show i+t+s = i+(s+t) from by omega,
        show i+t+u = i+u+t from by omega] at l
      rw [show i+s+t = i+(s+t) from by omega,
        show i+s+u = i+u+s from by omega] at r
      omega
    have cin : ∀ i x, c (i+s) x + c (i+t) x ≤ c (i+u) x := by
      intro i x
      dsimp [c]
      rw [show i+s+(s+t) = i+(s+t)+s from by omega,
        show i+t+(s+t) = i+(s+t)+t from by omega,
        show i+u+(s+t) = i+(s+t)+u from by omega]
      exact ineq _ _
    obtain ⟨n,h⟩ := ih cin low
    refine ⟨n+(s+t),?_⟩
    intro i x hi
    have w := h (i-(s+t)) x (by omega)
    dsimp [c] at w
    rwa [show i-(s+t)+(s+t) = i from by omega] at w

theorem exclude (bal : Balance p a s t u) (one : ∀ i x, a i x ≤ 1)
    (per : ∀ i x, p (i+d) x = p i x) (pos : 0 < d) :
    ∃ k, ∀ i x, k ≤ i → a i x = 0 := by
  let w := fun i x => window a i x d
  have b : ∀ i x, w (i+s) x + w (i+t) x ≤ w (i+u) x := by
    intro i x
    have e := add bal i x d
    rw [periodic per i s x,periodic per i u x] at e
    dsimp [w]
    omega
  have le : ∀ i x n, window a i x n ≤ n := by
    intro i x n
    induction n with
    | zero => simp [window]
    | succ n ih =>
      rw [window]
      have := one (i+n) x
      omega
  obtain ⟨k,h⟩ := fewer b (d := d) (fun i x => le i x d)
  refine ⟨k,?_⟩
  intro i x lo
  have e := h i x lo
  dsimp [w] at e
  cases d with
  | zero => omega
  | succ d =>
    have := advance a i x d
    omega

#print axioms fewer
#print axioms exclude
end Geometry.Window

```
