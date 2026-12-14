import FrontierResearch.TailAssignments
import FrontierResearch.ClosedChoices.Mark

/-! One history gives histories for every f. The head programs
    already unfold with f free. -/
namespace FrontierResearch.ChoiceOrbits.Stream
open T Histories Equations RawChange.Ground Choices
open Injective (it itCongr box fst snd fstBox sndBox subBox boxCongr Periodic periodicCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G A B X Y a b x y u v : Closed} {P : TailAssignments.Test} {s : Nat → Closed}

open DuplicationGroups.Unary (Productive)
open ClosedChoices.Mark (underBinder)
open Factor (weaken)

def link : Closed :=
  lam (lam (box (var (some none) ·ₗ fst (var none)) (var none)))
def roll : Closed :=
  lam (lam (ren some (ren some link) ·ₗ var none ·ₗ (var (some none) ·ₗ var none)))

def read (Y : Closed) := lam (fst (call Y))

theorem linkAt (F : Closed) : Beta (link ·ₗ F) (StreamGap.step F) := by
  apply Beta.trans Beta.root
  simp only [sub,subBox,fst,up,plug]
  exact .refl

theorem rollAt (Y : Closed) : Beta (roll ·ₗ Y)
    (lam (ren some link ·ₗ fresh ·ₗ call Y)) := by
  apply Beta.trans Beta.root
  simp only [sub,BohmSeed.shift,up,plug,cancel]
  exact .refl

theorem evaluate (Y F : Closed) : Beta (roll ·ₗ Y ·ₗ F) (StreamGap.step F ·ₗ (Y ·ₗ F)) := by
  apply (Beta.app (rollAt _) .refl).trans
  apply Beta.trans Beta.root
  simp only [sub,call,cancel,fresh,plug]
  exact .app (linkAt _) .refl

theorem commute (X F : Closed) (n : Nat) :
    Beta (it roll n X ·ₗ F) (it (StreamGap.step F) n (X ·ₗ F)) := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact (evaluate _ _).trans (.app .refl ih)

theorem store (h : Back roll s) (F : Closed) :
    Back (StreamGap.step F) (fun j => s j ·ₗ F) :=
  fun j => (evaluate _ _).symm.trans (.app (h j) .refl)

theorem applyRead (Y F : Closed) : Beta (read Y ·ₗ F) (fst (Y ·ₗ F)) := by
  apply Beta.trans Beta.root
  simp only [sub,call,fst,cancel,fresh,plug]
  exact .refl

theorem heads (h : Back roll s) (F : Closed) : Back F (fun j => read (s j) ·ₗ F) :=
  fun j => (Beta.app .refl (applyRead _ _)).trans
    ((StreamGap.heads (store h F) j).trans (applyRead _ _).symm)

theorem unfolding (h : Back roll s) (j : Nat) :
    Beta (call (read (s j))) (fresh ·ₗ call (read (s (j+1)))) := by
  have e := weaken ((h j).symm.trans (rollAt _)) (some : Empty → Option Empty)
  have b : Beta (call (s j))
      (box (fresh ·ₗ fst (call (s (j+1)))) (call (s (j+1)))) := by
    apply (Beta.app e .refl).trans
    apply (underBinder _).trans
    apply (Beta.app Beta.root .refl).trans
    apply Beta.trans Beta.root
    exact .refl
  apply (underBinder _).trans
  apply (Beta.app b .refl).trans
  apply Beta.trans _ (.app .refl (underBinder _).symm)
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem productive (h : Back roll s) (j : Nat) : Productive (call (read (s j))) := by
  intro i
  induction i generalizing j with
  | zero => exact ⟨_,.refl,.skip⟩
  | succ _ ih =>
    obtain ⟨_,r,v⟩ := ih (j+1)
    exact BohmView.Observes.beta ⟨_,Red.app .refl r,.ap (.sym _) .sym v⟩
      (unfolding h j).symm

end FrontierResearch.ChoiceOrbits.Stream
