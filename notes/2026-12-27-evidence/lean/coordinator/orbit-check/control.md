# control.lean

Historical Lean input for coordinator/orbit-check. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace OrbitCheck
set_option autoImplicit false
-- under u v means u is equal to or below v.
theorem onePrefix {Site Letter : Type} (under : Site → Site → Prop)
    (node : (Nat → Letter) → Nat → Site) (b : Site) (r : Nat)
    (fallback : Nat → Letter)
    (trans : ∀ a c d, under a c → under c d → under a d)
    (tree : ∀ a c d, under a c → under a d → under c d ∨ under d c)
    (truncateAt : ∀ x n, r ≤ n → under (node x n) (node x r))
    (read : ∀ x y, under (node x r) (node y r) → ∀ i < r, x i = y i)
    (deep : ∀ x n, ¬ under (node x n) b) :
    ∃ z : Nat → Letter, ∀ x n, r ≤ n →
      (under b (node x n) ∨ under (node x n) b) → ∀ i < r, z i = x i := by
  by_cases h : ∃ y, under b (node y r)
  · obtain ⟨y,hy⟩ := h
    refine ⟨y, ?_⟩
    intro x n le comp i hi
    have hx := trans _ _ _ (comp.resolve_right (deep x n)) (truncateAt x n le)
    rcases tree _ _ _ hy hx with e | e
    · exact read y x e i hi
    · exact (read x y e i hi).symm
  · refine ⟨fallback, ?_⟩
    intro x n le comp
    exact False.elim (h ⟨x, trans _ _ _ (comp.resolve_right (deep x n)) (truncateAt x n le)⟩)
#print axioms onePrefix
end OrbitCheck

```
