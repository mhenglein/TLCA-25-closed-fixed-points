import FrontierResearch.SlotEvaluation.Choice

/-! A closed tag is necessary even for two evaluations in the first
field of a slot with completely unrestricted second fields. -/
namespace FrontierResearch.SlotEvaluation.Pair
open T Factor BohmSeed Bohm Recurrence Probes Slots Choice OpenFixedEquations
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open ClosedChoices.Orbit (cancelArg)
open Address (omegaInert)
variable {D : Closed} {b : Choice.Body}

def item (b : Choice.Body) (H : Closed) := lam (closedIn H ·ₗ b)
def Range (b : Choice.Body) (X : Closed) := ∃ t : Closed, Beta (sub (plug t) b) X

theorem applyItem (b : Choice.Body) (H t : Closed) :
    Beta (item b H ·ₗ t) (H ·ₗ sub (plug t) b) := by
  apply Beta.trans .root
  rw [sub,closedSub,closedSelf]; exact .refl

theorem constItem (b : Choice.Body) :
    Beta (item b (const omegaTerm)) (const omegaTerm) :=
  .lam (constApply loopZero b)

theorem extra (X : Closed) : ¬ Beta (omegaTerm ·ₗ X) omegaTerm := by
  intro h
  have v := toZero h.symm
  obtain ⟨_,_,g,_,l,_⟩ := ClosedChoices.Orbit.separate omegaInert v
  rw [omegaControl.2.1 _ l] at g; cases g

def At (b : Choice.Body) (X D H : Closed) :=
  ∃ V : Closed, Beta (D ·ₗ item b H) (enc (H ·ₗ X) V)

theorem focus (a : Beta (D ·ₗ const omegaTerm) (enc omegaTerm U))
    (g : Beta (D ·ₗ item b omegaTerm) (enc (omegaTerm ·ₗ X) V)) : Range b X := by
  have e := (Beta.app (Beta.refl (m := D)) (abstraction (closedIn omegaTerm ·ₗ b))).trans g
  rcases choose a with h|⟨K,h⟩
  · exact (extra X (h _ _ _ e)).elim
  have j := (h _ _ _ e).trans (applyItem b _ _)
  exact ⟨_,cancelArg omegaInert j.symm⟩

theorem extract (a : At b X D (const omegaTerm)) (g : At b X D omegaTerm) :
    Range b X := by
  obtain ⟨U,d⟩ := a
  obtain ⟨V,e⟩ := g
  exact focus ((Beta.app .refl (constItem b).symm).trans
    (d.trans (encCongr (constApply _ _) .refl))) e

def evaluate (t u : Closed) : Closed :=
  lam (enc (var none ·ₗ closedIn t) (var none ·ₗ closedIn u))

theorem evaluateAt (t u H : Closed) :
    Beta (evaluate t u ·ₗ H) (enc (H ·ₗ t) (H ·ₗ u)) := by
  apply Beta.trans .root
  simp only [encSub,sub,closedSub,closedSelf]
  exact .refl

theorem realize (a : Range b X) (g : Range b Y) :
    ∃ D : Closed, ∀ H, Beta (D ·ₗ item b H) (enc (H ·ₗ X) (H ·ₗ Y)) := by
  obtain ⟨t,r⟩ := a
  obtain ⟨u,s⟩ := g
  refine ⟨evaluate t u,?_⟩
  intro H
  exact (evaluateAt _ _ _).trans (encCongr ((applyItem _ _ _).trans (.app .refl r))
    ((applyItem _ _ _).trans (.app .refl s)))

theorem two :
    (∃ D, At b X D (const omegaTerm) ∧ At b X D omegaTerm) ↔ Range b X := by
  constructor
  · exact fun ⟨_,h,k⟩ => extract h k
  intro h
  obtain ⟨_,u⟩ := realize h h
  exact ⟨_,⟨_,u _⟩,⟨_,u _⟩⟩


end FrontierResearch.SlotEvaluation.Pair
