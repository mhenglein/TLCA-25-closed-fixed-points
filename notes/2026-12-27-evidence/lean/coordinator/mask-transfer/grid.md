# grid.lean

Historical Lean input for coordinator/mask-transfer. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
/- Does a comparison on all identical readings of u_1, plus the base
print floor, suffice at every projected split? W and T are weights on
the fixed u_j and C_j[u_{j+1}], R and S are their unweighted readings.
Readings include the actual path and selected sites. -/
namespace MaskTransfer
set_option autoImplicit false

structure Grid where
  W : Nat → Type
  T : Nat → Type
  R : Nat → Type
  S : Nat → Type
  A : ∀ j, W j → T j
  B : ∀ j, W j → W (j+1)
  D : ∀ j, T j → T (j+1)
  child : ∀ j, T j → W (j+1)
  price : ∀ j, W j → R j → Nat
  cost : ∀ j, T j → S j → Nat
  other : ∀ j, S j → Prop
  preA : ∀ j, S j → R j
  preB : ∀ j, R (j+1) → R j
  preD : ∀ j, S (j+1) → S j
  inOld : ∀ j, R (j+1) → S j
  -- Same-weight tile and exact restriction at the surviving old operand.
  tile : ∀ j w, A (j+1) (B j w) = D j (A j w)
  restrictD : ∀ j t, child (j+1) (D j t) = B (j+1) (child j t)
  -- Concatenate before measuring. No premise compares different weights.
  evalA : ∀ j w s, price j w (preA j s) = cost j (A j w) s
  evalB : ∀ j w r, price j w (preB j r) = price (j+1) (B j w) r
  evalD : ∀ j t s, cost j t (preD j s) = cost (j+1) (D j t) s
  evalOld : ∀ j t r, cost j t (inOld j r) = price (j+1) (child j t) r
  -- Only preservation of the specified old site, even when a print is new.
  persists : ∀ j s, other (j+1) s → other j (preD j s)

namespace Grid
variable (g : Grid) (w : g.W 0) (μ : Nat)
def assigned : (j : Nat) → g.W j
  | 0 => w
  | n+1 => g.child n (g.A n (assigned n))

def Observed (j : Nat) : Prop :=
  ∀ r, g.price (j+1) (g.B j (g.assigned w j)) r ≤
       g.price (j+1) (g.assigned w (j+1)) r

def Excluded (j : Nat) : Prop :=
  ∀ s, g.other j s → μ < g.cost j (g.A j (g.assigned w j)) s

theorem transfer (obs : g.Observed w 0) (floor : g.Excluded w μ 0) :
    ∀ j, g.Observed w j ∧ g.Excluded w μ j := by
  intro j
  induction j with
  | zero => exact ⟨obs, floor⟩
  | succ j ih =>
    have compare (s : g.S (j+1)) :
        g.cost (j+1) (g.D j (g.A j (g.assigned w j))) s ≤
        g.cost (j+1) (g.A (j+1) (g.assigned w (j+1))) s := by
      have h := ih.1 (g.preA (j+1) s)
      rw [g.evalA, g.evalA, g.tile] at h
      exact h
    constructor
    · intro r
      have h := compare (g.inOld (j+1) r)
      rw [g.evalOld, g.evalOld, g.restrictD] at h
      exact h
    · intro s hs
      have h := ih.2 (g.preD j s) (g.persists j s hs)
      rw [g.evalD] at h
      exact Nat.lt_of_lt_of_le h (compare s)

theorem noCheaper (obs : g.Observed w 0) (floor : g.Excluded w μ 0)
    (minimum : ∀ r, μ ≤ g.price 0 w r) :
    ∀ j r, μ ≤ g.price j (g.assigned w j) r := by
  intro j
  induction j with
  | zero => exact minimum
  | succ j ih =>
    intro r
    have h := ih (g.preB j r)
    rw [g.evalB] at h
    exact Nat.le_trans h ((g.transfer w μ obs floor j).1 r)

#print transfer
#print axioms transfer
#print axioms noCheaper
end Grid
end MaskTransfer

```
