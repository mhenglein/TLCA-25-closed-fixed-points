import FrontierResearch.ChoiceOrbits.Bridge
import FrontierResearch.JointImages.Test
import FrontierResearch.TwoImages.Separate
import FrontierResearch.Canonical

/-! A single test with the operator supplied as part of the argument.
    Only periodic points that keep the same first component are identified. -/
namespace FrontierResearch.PeriodAmplification.Book
open T Stages Recurrence LiteralReturn Histories DeedBox.Missed
open Injective (box subBox boxCongr project fst snd fstBox sndBox it itAdd itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q F H A B : Closed} {c : Stages.Data} {i j k n : Nat}

open Data D
open JointImages.Test (fstBuild sndBuild compare)
open ChoiceOrbits.Bridge (iterBuild)
open Injective (periodicCongr)

def keeps (t : Closed) :=
  Beta (fst (fst t ·ₗ snd t)) (fst (snd t))

def accept (t : Closed) :=
  Periodic (fst t) (snd t) ∧ keeps t

def Roles (c : Stages.Data) :=
  (∀ k, accept (entry c k)) ∧
  (∀ k, Beta (twice c k) (entry c 0)) ∧
  ∀ t, accept t → ∃ k, Beta (entry c k) t

theorem stable : ClosedUnder accept := by
  rintro x y e ⟨h,q⟩
  exact ⟨periodicCongr (.app e .refl) (.app e .refl) h,
    (Beta.app (Beta.app (Beta.app e.symm .refl) (Beta.app e.symm .refl)) .refl).trans
      (q.trans (.app (.app e .refl) .refl))⟩

theorem pair (H X : Closed) :
    accept (box H X) ↔ Periodic H X ∧ Beta (fst (H ·ₗ X)) (fst X) := by
  have h := fstBox H X
  have g := sndBox H X
  have a : Beta (fst (fst (box H X) ·ₗ snd (box H X))) (fst (H ·ₗ X)) := .app (.app h g) .refl
  have b : Beta (fst (snd (box H X))) (fst X) := .app g .refl
  exact ⟨fun ⟨u,k⟩ => ⟨periodicCongr h g u,a.symm.trans (k.trans b)⟩,
    fun ⟨u,k⟩ => ⟨periodicCongr h.symm g.symm u,a.trans (k.trans b.symm)⟩⟩

theorem periodSearch : Search (fun x => Periodic (fst x) (snd x)) := by
  let a := JointImages.Test.firstD
  let b := JointImages.Test.secondD
  let test := fun x d => comparison.verify
    (p (p (power (a x) (ns (l d)) (b x)) (b x)) (r d))
  refine ⟨test,comparison.build.after (.pair (.pair
    (iterBuild.two (.pair (.fixed z) (.left (.right .input)))
      (.pair (fstBuild (.left .input)) (sndBuild (.left .input))))
    (sndBuild (.left .input))) (.right (.right .input))),?_⟩
  intro X
  have d (w : D) : test (syntaxOf X) w =
      comparison.verify (p (p (syntaxOf (it (fst X) (depth (l w)+1) (snd X)))
        (syntaxOf (snd X))) (r w)) := by
    change comparison.verify (p (p (power (syntaxOf (fst X)) (ns (l w)) (syntaxOf (snd X)))
      (syntaxOf (snd X))) (r w)) = _
    rw [powerCode]
    rfl
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨q,t⟩ := (comparison.correct _ _).mp h
    exact ⟨p (unary i) q,by rw [d,l,r,depthUnary]; exact t⟩
  · rintro ⟨w,e⟩
    rw [d] at e
    exact ⟨_,(comparison.correct _ _).mpr ⟨_,e⟩⟩

theorem search : Search accept :=
  ZeroReturn.Interpolation.bothTest periodSearch
    (JointImages.Test.compare (fstBuild (.pair (fstBuild .input) (sndBuild .input)))
      (fstBuild (sndBuild .input)) (fun _ => rfl) (fun _ => rfl))

theorem existsBook : ∃ c, Roles c := by
  have g : accept (box ident ident) :=
    (pair _ _).mpr ⟨Injective.idPeriod _,.app (identFixed _) .refl⟩
  exact JointImages.Block.menu search stable g

variable (b : Roles c)
include b

theorem second (i : Nat) : accept (twice c i) := stable (b.2.1 i).symm (b.1 0)

theorem member (h : accept X) :
    Beta (classifier c ·ₗ X) (classifier c ·ₗ entry c 0) := by
  obtain ⟨k,e⟩ := b.2.2 _ h
  exact (Beta.app .refl e.symm).trans ((Links.realize c k).trans (.app .refl (b.2.1 k)))

theorem kernel : JointImages.Block.Exact accept (classifier c) := by
  intro X Y
  constructor
  · intro e
    apply Links.least (D := fun x y => Beta x y ∨ accept x ∧ accept y) Or.inl
      (fun d => d.imp Beta.symm And.symm) _ _ e
    · intro a y t l r
      rcases l with l|l <;> rcases r with r|r
      · exact .inl (l.trans r)
      · exact .inr ⟨stable l.symm r.1,r.2⟩
      · exact .inr ⟨l.1,stable r l.2⟩
      · exact .inr ⟨l.1,r.2⟩
    exact fun k => .inr ⟨b.1 k,second b k⟩
  rintro (e|⟨a,d⟩)
  · exact .app .refl e
  exact (member b a).trans (member b d).symm

theorem smaller (ne : X ≠ Y) (e : ¬ accept (box H X))
    (l : Red (J c (box H X)) R) (r : Red (J c (box H Y)) R) :
    Shorten.Smaller X Y R := by
  have d : box H X ≠ box H Y := fun h => ne (separateBox h).2
  obtain ⟨_,w,v,M,a,f,k⟩ := leave (Links.extract l r) d
  cases w with
  | start => exact (v rfl).elim
  | stop => exact LiteralReturn.weaken (TwoImages.Separate.rightBox a f) k
  | first i => exact (e (stable (f.sound.trans a.sound.symm) (b.1 i))).elim
  | second i => exact (e (stable (f.sound.trans a.sound.symm) (second b i))).elim

end FrontierResearch.PeriodAmplification.Book
