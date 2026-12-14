import FrontierResearch.MixedGrid.Packing

/-! Every single-label solution would give a unary endomorphism with exactly two fixed classes on all closed inputs. -/
namespace FrontierResearch.MixedGrid.Count
open T Slots Projection SwapLabels
open _root_.FrontierResearch.ZeroReturn.Probes (compose comp)
open Injective (box boxCongr)
open Graph Packing
local infixl:70 " ·ₗ " => T.app

variable {C H F : Closed}

def Flips (C F : Closed) := (∀ X : Closed, ∃ a b, Beta (F ·ₗ X) (label C a b)) ∧ Partner C F

theorem singleFlip (h : Single C H) : ∃ F, Flips C F := by
  obtain ⟨_,_,e⟩ := rangeIff.mp (h.1 Factor.omegaTerm)
  obtain ⟨_,V,t⟩ := Slots.uniform e
  refine ⟨V,?_,fun x y => (recover ((t _).symm.trans (h.2 x y))).2⟩
  intro X
  obtain ⟨a,b,b₀⟩ := rangeIff.mp (h.1 X)
  exact ⟨_,_,(recover ((t _).symm.trans b₀)).2⟩

theorem flipSingle (h : Flips C F) : Single C (assemble (compose F F) F) := by
  have act (X a b : Closed) (e : Beta (F ·ₗ X) (label C a b)) :
      Beta (assemble (compose F F) F ·ₗ X) (out C b a) :=
    (assembleApply _ _ _).trans
      (encCongr ((comp _ _ _).trans ((Beta.app .refl e).trans (h.2 a b))) e)
  refine ⟨fun X => ?_,fun x y => act _ _ _ (h.2 x y)⟩
  obtain ⟨a,b,e⟩ := h.1 X
  exact rangeIff.mpr ⟨_,_,act _ _ _ e⟩

theorem acts (h : Flips C F) (X : Closed) : Beta (F ·ₗ (F ·ₗ (F ·ₗ X))) (F ·ₗ X) := by
  obtain ⟨a,b,e⟩ := h.1 X
  exact (Beta.app .refl ((Beta.app .refl e).trans (h.2 a b))).trans
    ((h.2 b a).trans e.symm)

theorem fixed (k : Realizes 1 C) (h : Flips C F) (X : Closed) :
    Fixed F X ↔ ∃ i : Fin 2, Beta X (rep C i) := by
  constructor
  · intro v
    obtain ⟨a,b,e⟩ := h.1 X
    have u := v.symm.trans e
    obtain ⟨i,t⟩ := (symmIff k a b).mp (e.symm.trans ((Beta.app .refl u).trans (h.2 a b)))
    exact ⟨i,u.trans t⟩
  · rintro ⟨i,u⟩
    exact (Beta.app .refl u).trans ((h.2 _ _).trans
      (((k _ _ _ _).mpr (pairRelSwapSelf i)).symm.trans u.symm))

theorem exactly (k : Realizes 1 C) (h : Flips C F) : Exactly (Fixed F) 2 :=
  ⟨rep C,fun _ _ => distinct k,fixed k h⟩

/-- No reader M is assumed. The fixed terms here are the two *bundled*
    labels, not the corresponding T-encodings. -/
theorem graphCount (r : Realizes 1 C) (h : Corrects C H) :
    ∃ F : Closed, Exactly (Fixed F) 2 ∧
      (∀ X, Fixed F X ↔ ∃ i : Fin 2, Beta X (box (rep C i) (rep C i))) ∧
      ∀ X : Closed, Beta (F ·ₗ (F ·ₗ (F ·ₗ X))) (F ·ₗ X) := by
  obtain ⟨J,w⟩ := (equivalence C).mp ⟨H,h⟩
  obtain ⟨F,a⟩ := singleFlip w
  refine ⟨F,exactly (exactBundle r) a,fun X => ?_,acts a⟩
  have u (i : Fin 2) : Beta (rep (bundle C) i) (box (rep C i) (rep C i)) :=
    (bundleApply C _ _).trans (boxCongr .refl ((r _ _ _ _).mpr (pairRelSwapSelf i)).symm)
  rw [fixed (exactBundle r) a]
  exact ⟨fun ⟨i,e⟩ => ⟨i,e.trans (u i)⟩,fun ⟨i,e⟩ => ⟨i,e.trans (u i).symm⟩⟩

theorem replacement :
    (∃ C H, Realizes 1 C ∧ Corrects C H) ↔ ∃ C F, Realizes 1 C ∧ Flips C F := by
  constructor
  · rintro ⟨C,H,k,h⟩
    obtain ⟨_,w⟩ := (equivalence C).mp ⟨_,h⟩
    obtain ⟨F,q⟩ := singleFlip w
    exact ⟨bundle C,F,exactBundle k,q⟩
  · rintro ⟨C,F,k,h⟩
    exact ⟨C,_,k,fromSingle (flipSingle h)⟩

end FrontierResearch.MixedGrid.Count
