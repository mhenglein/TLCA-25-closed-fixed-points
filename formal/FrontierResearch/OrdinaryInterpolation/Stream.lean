import FrontierResearch.FiniteInterpolation.Main
import FrontierResearch.StreamGap
import FrontierResearch.EquationStreams

/-! One stream advances by applying the identity twice. A second projection
    at the current cell returns any prescribed closed program, at some index. -/
namespace FrontierResearch.OrdinaryInterpolation.Stream
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Data ZeroReturn.Sequence
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open Injective (boxCongr subBox)
open DeedBox.Missed (post applyPost)
open StreamGap (select selectRun)

def body (N D : Closed) : Closed :=
  lam (lam (box
    (ren some (ren some (K : Closed)) ·ₗ (ren some (ren some (K : Closed)) ·ₗ
      (var (some none) ·ₗ (ren some (ren some N) ·ₗ var none))))
    (ren some (ren some Interpret.read) ·ₗ (ren some (ren some D) ·ₗ var none))))

theorem loop (N D t : Closed) :
    Beta (point (body N D) ·ₗ t)
      (box (K ·ₗ (K ·ₗ (point (body N D) ·ₗ (N ·ₗ t)))) (Interpret.read ·ₗ (D ·ₗ t))) := by
  apply (Beta.app (pointFixed _).symm .refl).trans
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub,subBox,BohmSeed.shift]
  apply Beta.trans Beta.root
  simp only [subBox,sub,up,plug,cancel]
  exact .refl

theorem advance (a b : Closed) :
    Beta (box (K ·ₗ (K ·ₗ a)) b ·ₗ ident ·ₗ ident) a := by
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [sub,sub,cancel,cancel]
  apply Beta.trans (Beta.app (.app (identFixed _) .refl) .refl)
  have k (u v : Closed) : Beta (K ·ₗ u ·ₗ v) u :=
    (Beta.app Beta.root .refl).trans (constApply _ _)
  exact (Beta.app (k _ _) .refl).trans (k _ _)

def Feeds (v : Nat → Closed) :=
  (∀ i, Beta (v i ·ₗ ident ·ₗ ident) (v (i+1))) ∧
  ∀ t, ∃ i, Beta (snd (v i)) t

theorem existsStream : ∃ v, Feeds v := by
  obtain ⟨N,next⟩ := buildSound listing.nextBuild
  obtain ⟨D,decode⟩ := buildSound listing.decodeBuild
  let v := fun i => point (body N D) ·ₗ Data.lit (listing.word i)
  have eq (i : Nat) : Beta (v i) (box (K ·ₗ (K ·ₗ v (i+1))) (prog i)) := by
    unfold v
    rw [listing.step]
    exact (loop _ _ _).trans (boxCongr (.app .refl (.app .refl (.app .refl (next _))))
      ((Beta.app .refl (decode _)).trans (Interpret.readSound _)))
  refine ⟨v,fun i => (Beta.app (.app (eq i) .refl) .refl).trans (advance _ _),?_⟩
  intro t
  obtain ⟨i,b⟩ := FiniteInterpolation.Sequence.listed t
  exact ⟨i,(Beta.app (eq i) .refl).trans ((sndBox _ _).trans b)⟩

end FrontierResearch.OrdinaryInterpolation.Stream
