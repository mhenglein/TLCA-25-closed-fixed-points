import FrontierResearch.FeedbackReturn.Cutoff

/-! One zero input for arbitrary two witnesses, without an index
    for a family of mixed terms in the search. -/
namespace FrontierResearch.WideTest.Two
open T Factor Slots Projection SwapLabels Equations
open FeedbackReturn.Test
open Data D Histories
open CycleInputs (Guard)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C A B Z X : Closed} {n : Nat}

/-- Searching for this pattern uses only positive certificates. -/
def pattern (A B Z C x y g k u v w : Closed) : Prop :=
  Beta (g ·ₗ x) (P C ·ₗ w) ∧ Beta y (k ·ₗ Z) ∧
  Beta (g ·ₗ (k ·ₗ u)) A ∧ Beta (g ·ₗ (k ·ₗ v)) B ∧ Fixed L (g ·ₗ y)

def check (A B Z C x y : Closed) (d : D) :=
  pattern A B Z C x y (Interpret.term (l d)) (Interpret.term (l (r d)))
    (Interpret.term (l (r (r d)))) (Interpret.term (l (r (r (r d)))))
    (Interpret.term (r (r (r (r d)))))

theorem positive (A B Z C : Closed) : cert (check A B Z C) := by
  have g := made.term (.left .input)
  have k := made.term (.left (.right .input))
  have u := made.term (.left (.right (.right .input)))
  have v := made.term (.left (.right (.right (.right .input))))
  have w := made.term (.right (.right (.right (.right .input))))
  exact ((g.ap made.left).eq ((made.fixed (P C)).ap w)).both
    ((made.right.eq (k.ap (.fixed Z))).both
      (((g.ap (k.ap u)).eq (.fixed A)).both
        (((g.ap (k.ap v)).eq (.fixed B)).both
          (((made.fixed L).ap (g.ap made.right)).eq (g.ap made.right)))))

/-- One protected Z. Replacing it by U and V separately would give
    two different labels for a single symmetric datum. -/
theorem impossible (r₀ : Realizes n C) (s : Guard n C Z)
    {a b : Fin (n+1)} (d : a ≠ b) (x y g k u v w : Closed) (e : Beta x y) :
    ¬ pattern (pointAt C a) (pointAt C b) Z C x y g k u v w := by
  rintro ⟨p₁,q,f,h,t⟩
  have hit : InRange C (g ·ₗ y) := ⟨w,(Beta.app .refl e.symm).trans p₁⟩
  obtain ⟨j,eq⟩ := (restrictedIff r₀ _).mp ⟨hit,t⟩
  have same (i : Fin (n+1)) (input : Closed)
      (a₁ : Beta (g ·ₗ (k ·ₗ input)) (pointAt C i)) : j = i := by
    apply Classical.byContradiction
    intro ne
    exact s j i ne input (.chain (.base (eq.symm.trans (.app .refl q)))
      (.chain (.apply (.base .refl) (.apply (.base .refl) (.add ⟨rfl,rfl⟩))) (.base a₁)))
  exact d ((same a u f).symm.trans (same b v h))

def TestAt (C A B Z X : Closed) : Prop :=
  ∀ g k u v : Closed, InRange C (g ·ₗ X) →
    Beta (g ·ₗ (k ·ₗ u)) A → Beta (g ·ₗ (k ·ₗ v)) B →
    ¬ Fixed L (g ·ₗ (k ·ₗ Z))

theorem choose (r₀ : Realizes n C) (s : Guard n C Z)
    {a b : Fin (n+1)} (d : a ≠ b) :
    ∃ X, Zero X ∧ TestAt C (pointAt C a) (pointAt C b) Z X := by
  obtain ⟨x,o,t⟩ := oneTest (positive (pointAt C a) (pointAt C b) Z C)
    (fun _ _ _ => impossible r₀ s d _ _ _ _ _ _ _)
  refine ⟨x,o,?_⟩
  rintro g k u v ⟨w,c⟩ e₁ e₂ f
  obtain ⟨i,hg⟩ := Interpret.covers g
  obtain ⟨j,hk⟩ := Interpret.covers k
  obtain ⟨m,hu⟩ := Interpret.covers u
  obtain ⟨n₁,hv⟩ := Interpret.covers v
  obtain ⟨q,hw⟩ := Interpret.covers w
  obtain ⟨y,hy⟩ := Interpret.covers (k ·ₗ Z)
  have eq := Beta.app hg hy
  exact t y (p i (p j (p m (p n₁ q)))) ⟨(Beta.app hg .refl).trans (c.trans (.app .refl hw.symm)),
    hy.trans (.app hk.symm .refl),(Beta.app hg (.app hk hu)).trans e₁,
    (Beta.app hg (.app hk hv)).trans e₂,(Beta.app .refl eq).trans (f.trans eq.symm)⟩

end FrontierResearch.WideTest.Two
