import FrontierResearch.Opposite.Compare

/-! A one-step test that is stable under all later iterations.
    The signed list supplying the three hypotheses is an ordinary proof. -/
namespace FrontierResearch.Opposite.Control
open T Factor Slots Projection SwapLabels
open CycleInputs (Guard testInput)
open FeedbackReturn.General
open WideTest.Two (impossible)
open WideTest.Mixed (family atZ covers)
open Injective (it itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {n k : Nat} {C H X Z : Closed} {a b : Fin (n+1)}

/-- This is required even on mixed inputs which are already data. -/
def Stable (C H : Closed) :=
  ∀ u v, Fixed H (H ·ₗ enc (label C u v) (label C u v))

/-- A symmetric output suffices for the input to have been data. -/
def Reflects (C H : Closed) :=
  ∀ t, Fixed L (H ·ₗ t) → InRange C t

/-- Every positive iterate passes every individual asymmetry test. -/
theorem individual (c : Realizes n C) (h : Acts C H true) (r : Reflects C H)
    (z : Guard n C Z) (d : a ≠ b) (k : Nat) (K u v : Closed)
    (p : Beta (it H (k+1) (K ·ₗ u)) (pointAt C a))
    (q : Beta (it H (k+1) (K ·ₗ v)) (pointAt C b)) :
    ¬ Fixed L (it H (k+1) (K ·ₗ Z)) := by
  intro f
  have w := h.stays (r _ f)
  obtain ⟨t,e⟩ := w
  have y := powerApply H (K ·ₗ Z) (k+1)
  exact impossible c z d (K ·ₗ Z) (K ·ₗ Z) (power H (k+1)) K u v t .refl
    ⟨y.trans e,.refl,(powerApply _ _ _).trans p,(powerApply _ _ _).trans q,
      (Beta.app .refl y).trans (f.trans y.symm)⟩

/-- A coincidence of the two opposite actions I and H at every positive step. -/
theorem later (s : Fixed H (H ·ₗ X)) (k : Nat) : Fixed H (it H (k+1) X) := by
  induction k with
  | zero => exact s
  | succ _ ih => exact .app .refl ih

theorem together (s : Stable C H) (Z : Closed) (i k : Nat) :
    Fixed H (it H (k+1) (testInput C Z i)) := later (s _ _) k

theorem offData (c : Realizes n C) (pos : 0 < n) (h : Acts C H true)
    (s : Stable C H) (z : Guard n C Z) (i : Nat) :
    ¬ InRange C (H ·ₗ testInput C Z i) := by
  obtain ⟨a,b,d⟩ := CycleInputs.two pos
  have v : CycleInputs.Varies n C H := ⟨a,b,a,b,d,h.fixedAnchor c a,h.fixedAnchor c b⟩
  intro e
  exact (CycleInputs.cycle c z (CycleInputs.mapInput c v Z i) e).1
    ((h _ e).symm.trans (together s Z i 0))

theorem many (c : Realizes n C) (pos : 0 < n) (h : Acts C H true) (s : Stable C H) :
    ∃ f : Nat → Closed, (∀ i, Fixed H (f i) ∧ ¬ InRange C (f i)) ∧
      ∀ i j, Beta (f i) (f j) → i = j := by
  obtain ⟨Z,z⟩ := CycleInputs.guard c
  obtain ⟨a,b,d⟩ := CycleInputs.two pos
  have v : CycleInputs.Varies n C H := ⟨a,b,a,b,d,h.fixedAnchor c a,h.fixedAnchor c b⟩
  refine ⟨fun i => H ·ₗ testInput C Z i,fun i => ⟨together s Z i 0,offData c pos h s z i⟩,?_⟩
  intro i j eq
  exact Classical.byContradiction fun ne =>
    CycleInputs.apart z ne (CycleInputs.mapInput c v Z i) (CycleInputs.mapInput c v Z j) eq

/-- For the very same selected zero, no depth works if a first-label map
    exists. It suffices to have the displayed fixedness for one mixed input. -/
theorem prevents (c : Realizes n C) (z : Guard n C Z) (d : a ≠ b)
    (x : WideTest.Two.TestAt C (pointAt C a) (pointAt C b) Z X)
    {U : Closed} (u₁ : Compare.Reads C U) (h : Acts C H true)
    (i : Nat) (s : Fixed H (H ·ₗ testInput C Z i)) (k : Nat) :
    ¬ InRange C (it H k X) := by
  intro e
  have w := (h.stays e).transport (powerApply H X (k+1))
  have gets (j : Fin (n+1)) :
      ∃ y, Beta (power H (k+1) ·ₗ (family C i ·ₗ y)) (pointAt C j) := by
    obtain ⟨y,f⟩ := covers C i j
    exact ⟨y,(Beta.app .refl f).trans (FeedbackReturn.Cutoff.powersAnchor c h j _)⟩
  obtain ⟨u,l⟩ := gets a
  obtain ⟨v,t⟩ := gets b
  have id : Acts C ident false := fun Y _ => identFixed Y
  apply Compare.separate c x u₁ id h w l t
  have f := later s k
  have r := (powerApply H (family C i ·ₗ Z) (k+1)).trans
    (itCongr .refl (k+1) (atZ C i Z))
  exact (identFixed _).trans (r.trans (f.symm.trans (.app .refl r.symm)))

end FrontierResearch.Opposite.Control
