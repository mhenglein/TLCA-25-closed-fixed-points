import FrontierResearch.MixedGrid.Rows
import FrontierResearch.MixedGrid.Signed

/-! Apply both tests to the actual return maps, keeping the quantifier over the universal sequence outside them. -/
namespace FrontierResearch.MixedGrid.Main
open T Slots Projection SwapLabels
open _root_.FrontierResearch.ZeroReturn.Probes (comp)
open Injective (box)
open Graph Packing Count Sample Signed Rows ZeroReturn.Sequence
local infixl:70 " ·ₗ " => T.app

variable {C U V : Closed}

/-- Even with a specified reader the two maps are allowed to change. -/
theorem criterion (k : Realizes 1 C) :
    (∃ U V, Laws C U V) ↔ (∃ M, Reads C M) ∧ ∃ F, Flips (bundle C) F := by
  rw [substitution k]
  constructor
  · rintro ⟨m,_,t⟩
    exact ⟨m,singleFlip t⟩
  · rintro ⟨m,_,t⟩
    exact ⟨m,_,flipSingle t⟩

/-- This is the input-output statement from C016, evaluated on
    the genuine slots assembled from the exposed pair. -/
theorem splits (k : Realizes 1 C) (h : Laws C U V) : Splits C (expose U) (expose V) := by
  constructor
  · intro X
    obtain ⟨a,b,t,v⟩ := h.1 (ZeroReturn.Probes.form ·ₗ X)
    exact ⟨a,b,(comp _ _ _).trans t,(comp _ _ _).trans v⟩
  · intro a b
    obtain ⟨_,_,t,v⟩ := h.1 (out C a b)
    have g := v.trans (SwapLabels.reverse k (t.symm.trans (h.2 a b)))
    exact ⟨(exposeApply _ _ _).trans (h.2 a b),(exposeApply _ _ _).trans g⟩

theorem necessary (w : Nat → Closed) (g : Universal w)
    (k : Realizes 1 C) (h : Laws C U V) :
    (∃ F, Flips C F) ∨
      ((∃ z, Large C (expose (assemble U V)) (atIndex z)) ∧
       ∃ n, ∀ i ≥ n, Additional C (expose U) (expose V) (w i) ∧
         Additional C (transpose (expose V)) (transpose (expose U)) (w i)) := by
  rcases Signed.dichotomy k (exposed (sufficient k h)) with ⟨_,d⟩|u
  · exact .inl (singleFlip d)
  rcases Rows.both k (splits k h) g with ⟨_,d⟩|v
  · exact .inl (singleFlip d)
  exact .inr ⟨u,v⟩

theorem counts (k : Realizes 1 C) (h : Laws C U V) :
    Exactly (Fixed (after (assemble U V))) 2 ∧
    ∃ F : Closed, Exactly (Fixed F) 2 ∧
      (∀ X, Fixed F X ↔ ∃ i : Fin 2, Beta X (box (rep C i) (rep C i))) ∧
      ∀ X : Closed, Beta (F ·ₗ (F ·ₗ (F ·ₗ X))) (F ·ₗ X) :=
  ⟨unrestricted k (sufficient k h),graphCount k (exposed (sufficient k h))⟩

end FrontierResearch.MixedGrid.Main
