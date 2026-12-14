import FrontierResearch.ExceptionalRow.Unique

/-! Away from one prescribed value, adding equality to that value can still preserve any given inequation. -/
namespace FrontierResearch.ExceptionalRow.Avoid
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard Test Filter RepresentedActions TestPair
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
variable {a b t : Closed}

theorem other (C : Closed) : ∃ t : Closed, ¬ Beta C t := by
  by_cases e : Beta C (witness 0)
  · exact ⟨witness 1,fun v => Nat.zero_ne_one (witnessDistinct _ _ (e.symm.trans v))⟩
  exact ⟨_,e⟩

theorem safe (C : Closed) (d : ¬ Beta a b) :
    ∃ x : Closed, ¬ Beta x C ∧ ∀ y, ¬ Extend x y a b := by
  obtain ⟨t,e⟩ := other C
  have q : Find fun x y => Extend x y a b ∨ (Beta x C ∧ Beta y t) :=
    Alarm.union (Certificate.find first second (lit _) (lit _))
      (both (TestPair.eq first (lit _)) (TestPair.eq second (lit _)))
  obtain ⟨x,h⟩ := avoid q
    (fun _ _ u v => v.elim (fun p => d (Equations.collapse u p))
      (fun p => e (p.1.symm.trans (u.trans p.2))))
    (fun _ _ _ u v => v.imp (fun p => Certificate.move p .refl u .refl .refl)
      (fun p => ⟨p.1,u.symm.trans p.2⟩))
  exact ⟨x,fun v => h t (.inr ⟨v,.refl⟩),fun y v => h y (.inl v)⟩

theorem all (h : ∀ c : Closed, ¬ Beta c C → Extend c C a b) : Beta a b := by
  apply Classical.byContradiction
  intro d
  obtain ⟨x,p,q⟩ := safe C d
  exact q C (h x p)

theorem choice (r : Off F C b) (s : ∀ c : Closed, ¬ Beta c C → Fixed (F ·ₗ c) (H ·ₗ c)) :
    Beta (H ·ₗ C) b := by
  apply all (C := C)
  intro c p
  exact .chain (.flip (context (generated _) H (.add ⟨rfl,rfl⟩))) (r _ _ p (s _ p))

theorem canonical (r : Off F C b) (s : Choices.Fpc H) : Beta (H ·ₗ (F ·ₗ C)) b := by
  apply all (C := C)
  intro c p
  have f : Fixed (F ·ₗ c) (H ·ₗ (F ·ₗ c)) := (Canonical.called s .refl).fixed
  exact .chain (.flip (context (generated _) H (context (generated _) F (.add ⟨rfl,rfl⟩))))
    (r _ _ p f)

theorem forced (r : Off F C b) : Fixed (F ·ₗ C) b :=
  (Spectrum.fixedCongr .refl (canonical r Choices.turing)).mp (Unique.returns _ _)

end FrontierResearch.ExceptionalRow.Avoid
