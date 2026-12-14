import FrontierResearch.WideTest.Mixed

/-! A hit at Ω supplies a first-label map. This lets the very same
    zero as in WideTest separate any two opposite actions. -/
namespace FrontierResearch.Opposite.Compare
open T Factor Slots Projection SwapLabels
open WideTest.Two (TestAt choose)
open FeedbackReturn.General
open CycleInputs (Guard testInput)
open ZeroReturn.Probes (compose comp)
open OpenLabels.Wait (Zero)
open Injective (it)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {n j m k : Nat} {C U H X Y Z G R S K u v : Closed} {sign : Bool}
variable {a b : Fin (n+1)}

def Reads (C U : Closed) :=
  ∀ p q, Beta (U ·ₗ out C p q) (label C p q)

theorem readFromOmega (h : Acts C H sign) (o : InRange C (it H j omegaTerm)) :
    ∃ U, Reads C U := by
  have w := (advanceRange h o (show j ≤ 2*j by omega)).transport (powerApply _ _ _)
  obtain ⟨_,_,d⟩ := rangeIff.mp w
  obtain ⟨U,_,e⟩ := Slots.uniform d
  refine ⟨U,fun p q => ?_⟩
  exact (recover ((e _).symm.trans ((powerApply _ _ _).trans
    (h.even (onRange C p q) j)))).1

def pair (U R S : Closed) := assemble (compose U R) (compose U S)

theorem pairAt (U R S Y : Closed) :
    Beta (pair U R S ·ₗ Y) (enc (U ·ₗ (R ·ₗ Y)) (U ·ₗ (S ·ₗ Y))) :=
  (assembleApply _ _ _).trans (encCongr (comp _ _ _) (comp _ _ _))

theorem fixes (u₁ : Reads C U) (r : Acts C R false) (s : Acts C S true)
    (e : InRange C Y) : Fixed (pair U R S) Y := by
  obtain ⟨p,q,d⟩ := rangeIff.mp e
  have l : Beta (R ·ₗ Y) (out C p q) := (r _ e).trans d
  have t : Beta (S ·ₗ Y) (out C q p) := (s _ e).trans (exchange d)
  exact (pairAt _ _ _ _).trans ((encCongr ((Beta.app .refl l).trans (u₁ p q))
    ((Beta.app .refl t).trans (u₁ q p))).trans d.symm)

theorem separate (c : Realizes n C) (x : TestAt C (pointAt C a) (pointAt C b) Z X)
    (u₁ : Reads C U) (r : Acts C R false) (s : Acts C S true)
    (e : InRange C (G ·ₗ X)) (l : Beta (G ·ₗ (K ·ₗ u)) (pointAt C a))
    (t : Beta (G ·ₗ (K ·ₗ v)) (pointAt C b)) :
    ¬ Beta (R ·ₗ (G ·ₗ (K ·ₗ Z))) (S ·ₗ (G ·ₗ (K ·ₗ Z))) := by
  let F := compose (pair U R S) G
  have ok (T₀ : Closed) (w : InRange C (G ·ₗ T₀)) :
      Beta (F ·ₗ T₀) (G ·ₗ T₀) := (comp _ _ _).trans (fixes u₁ r s w)
  have atPoint (i : Fin (n+1)) (z : Closed) (d : Beta (G ·ₗ z) (pointAt C i)) :
      Beta (F ·ₗ z) (pointAt C i) :=
    (ok _ (((restrictedIff c _).mpr ⟨i,.refl⟩).1.transport d)).trans d
  intro agree
  apply x F K u v (e.transport (ok X e)) (atPoint a _ l) (atPoint b _ t)
  have w : Beta (F ·ₗ (K ·ₗ Z)) (enc (U ·ₗ (S ·ₗ (G ·ₗ (K ·ₗ Z))))
      (U ·ₗ (S ·ₗ (G ·ₗ (K ·ₗ Z))))) :=
    (comp _ _ _).trans ((pairAt _ _ _ _).trans (encCongr (.app .refl agree) .refl))
  exact (Beta.app .refl w).trans ((fixedControl _).trans w.symm)

/-- The hit at Ω need not have the same depth as the one at X.
    The cutoff uses only the latter depth. -/
theorem cutoff (c : Realizes n C) (z : Guard n C Z) (d : a ≠ b) :
    ∃ X, Zero X ∧ ∀ H sign, Acts C H sign →
      ∀ j, InRange C (it H j omegaTerm) → ∀ m, InRange C (it H m X) →
      ∀ k, m ≤ k → ∀ K u v,
      Beta (it H k (K ·ₗ u)) (pointAt C a) → Beta (it H k (K ·ₗ v)) (pointAt C b) →
      ∀ R S, Acts C R false → Acts C S true →
      ¬ Beta (R ·ₗ it H k (K ·ₗ Z)) (S ·ₗ it H k (K ·ₗ Z)) := by
  obtain ⟨X,o,x⟩ := choose c z d
  refine ⟨X,o,?_⟩
  intro H sign h j w m e k le K u v l t R S r s eq
  obtain ⟨U,g⟩ := readFromOmega h w
  have f := powerApply H (K ·ₗ Z) k
  exact separate c x g r s ((advanceRange h e le).transport (powerApply H X k))
    ((powerApply _ _ _).trans l) ((powerApply _ _ _).trans t)
    ((Beta.app .refl f).trans (eq.trans (.app .refl f.symm)))

end FrontierResearch.Opposite.Compare
