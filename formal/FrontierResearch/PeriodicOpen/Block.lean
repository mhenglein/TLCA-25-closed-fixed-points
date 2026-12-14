import FrontierResearch.JointImages.Test
import FrontierResearch.ChoiceOrbits.Bridge

/-! One class of inputs, closed under taking the next iterate.
    Every orbit enters it. No bound on the time is assumed. -/
namespace FrontierResearch.PeriodicOpen.Block
open T Histories Data D
open Injective (it itAdd itCongr Periodic box boxCongr fst snd fstBox sndBox)
open JointImages.Test (fstBuild sndBuild firstD secondD)
open ChoiceOrbits.Bridge (iterBuild)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {G H X Y : Closed} {i k n : Nat}

def source (i : Nat) := Interpret.term (EnumData.decode (EnumData.word i))

theorem listAll (X : Closed) : ∃ i, Beta (source i) X := by
  obtain ⟨d,h⟩ := Interpret.covers X
  obtain ⟨i,e⟩ := EnumData.covers d
  exact ⟨i,by rw [source,e]; exact h⟩

def Hit (H X : Closed) := ∃ i k, Beta X (it H (i+k) (source i))

theorem change (u : Beta H G) (v : Beta X Y) (e : Hit H X) : Hit G Y := by
  obtain ⟨i,k,h⟩ := e
  exact ⟨i,k,v.symm.trans (h.trans (itCongr u _ .refl))⟩

theorem advance (e : Hit H X) : Hit H (H ·ₗ X) := by
  obtain ⟨i,k,h⟩ := e
  exact ⟨i,k+1,.app .refl h⟩

theorem forward (e : Hit H X) (n : Nat) : Hit H (it H n X) := by
  induction n with
  | zero => exact e
  | succ _ ih => exact advance ih

theorem enters (H X : Closed) : ∃ i, Hit H (it H i X) := by
  obtain ⟨i,h⟩ := listAll X
  exact ⟨i,i,0,itCongr .refl i h.symm⟩

theorem periodic (p : Periodic H X) : Hit H X := by
  obtain ⟨n,h⟩ := p
  obtain ⟨i,t⟩ := enters H X
  have g := Injective.times h i
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm,itAdd] at g
  exact change .refl g (forward t _)

def accept (x : Closed) := Hit (fst x) (snd x)

theorem stable : DeedBox.Missed.ClosedUnder accept :=
  fun h e => change (.app h .refl) (.app h .refl) e

theorem pair (H X : Closed) : accept (box H X) ↔ Hit H X :=
  ⟨change (fstBox _ _) (sndBox _ _),change (fstBox _ _).symm (sndBox _ _).symm⟩

theorem words : Build (fun d => EnumData.word (depth d)) := by
  let f := fun d (_ : D) => EnumData.word (depth d)
  have b : Build (pack2 f) := by
    apply Build.tree f r r (fun d => EnumData.nextWord (r (r d)))
    · exact .fixed _
    · exact .right .input
    · exact .right .input
    · exact EnumData.nextBuild.after (.right (.right .input))
    · intro _ _ _; rfl
  exact b.two .input (.fixed z)

theorem search : Search accept := by
  let test := fun x d => comparison.verify
    (p (p (secondD x) (power (firstD x) (l (r d))
      (power (firstD x) (l d) (syntaxOf (source (depth (l d))))))) (r (r d)))
  have a : Build (fun x => syntaxOf (source (depth (l (r x))))) :=
    Interpret.codeBuild.after (EnumData.decodeBuild.after (words.after (.left (.right .input))))
  have f := fstBuild (.left .input)
  refine ⟨test,comparison.build.after (.pair (.pair (sndBuild (.left .input))
    (iterBuild.two (.left (.right (.right .input))) (.pair f
      (iterBuild.two (.left (.right .input)) (.pair f a))))) (.right (.right (.right .input)))),?_⟩
  intro X
  have e (w : D) : test (syntaxOf X) w = comparison.verify
      (p (p (syntaxOf (snd X)) (syntaxOf (it (fst X) (depth (l w) + depth (l (r w)))
        (source (depth (l w)))))) (r (r w))) := by
    change comparison.verify (p (p _ (power (syntaxOf (fst X)) _
      (power (syntaxOf (fst X)) _ _))) _) = _
    rw [powerCode,powerCode,itAdd]; rfl
  constructor
  · rintro ⟨i,k,h⟩
    obtain ⟨d,t⟩ := (comparison.correct _ _).mp h
    exact ⟨p (unary i) (p (unary k) d),by rw [e,l,r,l,r,depthUnary,depthUnary]; exact t⟩
  · rintro ⟨w,h⟩
    rw [e] at h
    exact ⟨_,_,(comparison.correct _ _).mpr ⟨_,h⟩⟩

def Book (c : Stages.Data) := JointImages.Block.Exact accept (Stages.classifier c)

theorem existsBook : ∃ c, Book c := by
  have g := (pair ident ident).mpr (periodic (Injective.idPeriod _))
  obtain ⟨c,d,f,h⟩ := JointImages.Block.menu search stable g
  have member {x} (e : accept x) :
      Beta (Stages.classifier c ·ₗ x) (Stages.classifier c ·ₗ Stages.entry c 0) := by
    obtain ⟨k,r⟩ := h x e
    exact (Beta.app .refl r.symm).trans ((Links.realize c k).trans (.app .refl (f k)))
  refine ⟨c,fun _ _ => ⟨?_,?_⟩⟩
  · apply Links.least (D := fun x y => Beta x y ∨ accept x ∧ accept y) Or.inl
      (fun u => u.imp Beta.symm And.symm) _ _
    · intro x y z l r
      rcases l with l|l <;> rcases r with r|r
      · exact .inl (l.trans r)
      · exact .inr ⟨stable l.symm r.1,r.2⟩
      · exact .inr ⟨l.1,stable r l.2⟩
      · exact .inr ⟨l.1,r.2⟩
    · exact fun k => .inr ⟨d k,stable (f k).symm (d 0)⟩
  · rintro (e|⟨a,b⟩)
    · exact .app .refl e
    · exact (member a).trans (member b).symm

end FrontierResearch.PeriodicOpen.Block
