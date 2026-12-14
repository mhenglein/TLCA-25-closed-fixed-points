import FrontierResearch.TwoCoordinate.Paths
import FrontierResearch.PeriodAmplification.Book

/-! All the controls use one list. A link is available only at an
    edge on a closed path whose first projection stays put. -/
namespace FrontierResearch.TwoCoordinate.Switch
open T Stages Recurrence
open Injective (box fst snd boxCongr fstBox sndBox project it itCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {U V X Y Z A B F P Q R H : Closed} {i j n : Nat} {c : Stages.Data}
open Paths (accept reads can stable same follow edge)
open LiteralReturn (J leave separateBox)
variable {α δ : Type}

def Good (c : Stages.Data) :=
  (∀ i, accept (entry c i)) ∧ (∀ i, Beta (twice c i) (entry c 0)) ∧
  ∀ x, accept x → ∃ i, Beta (entry c i) x

theorem existsGood : ∃ c, Good c :=
  JointImages.Block.menu Paths.search stable Paths.inhabited

def key (c : Stages.Data) := classifier c ·ₗ entry c 0
def raw (h t x : T α) := box (box h t) x

def make (j f h t : T α) :=
  lam (box (ren some f ·ₗ fst (var none))
    (ren some j ·ₗ raw (ren some h) (ren some t) (var none)))

def row (j f h : T α) := lam (make (ren some j) (ren some f) (ren some h) (var none))
def build (j f : T α) := lam (row (ren some j) (ren some f) (var none))
def op (c : Stages.Data) (F : Closed) := point (build (classifier c) F)
def uniform (c : Stages.Data) := lam (point (build (w (classifier c)) (var none)))

theorem makeSub (s : α → T δ) (j f h t : T α) :
    sub s (make j f h t) = make (sub s j) (sub s f) (sub s h) (sub s t) := by
  simp only [make,sub,subBox,raw,BohmSeed.shift,fst,Factor.K,up]
  rfl

theorem rowSub (s : α → T δ) (j f h : T α) :
    sub s (row j f h) = row (sub s j) (sub s f) (sub s h) := by
  simp only [row,sub,makeSub,BohmSeed.shift,up]

theorem uniformAt (c : Stages.Data) (F : Closed) :
    Beta (uniform c ·ₗ F) (op c F) := by
  apply Beta.trans .root
  simp only [point,delta,build,w,sub,BohmSeed.shift,cancel,rowSub]
  exact .refl

theorem step (c : Stages.Data) (F P X : Closed) :
    Beta (op c F ·ₗ P ·ₗ X)
      (box (F ·ₗ fst X) (classifier c ·ₗ raw (op c F) P X)) := by
  apply (Beta.app (.app (pointFixed (build (classifier c) F)).symm .refl) .refl).trans
  apply (Beta.app (.app Beta.root .refl) .refl).trans
  rw [rowSub,cancel,cancel]
  apply (Beta.app Beta.root .refl).trans
  rw [makeSub,cancel,cancel,cancel]
  apply Beta.trans .root
  simp only [subBox,sub,raw,cancel,fst,Factor.K,plug,up]
  exact .refl

theorem first (c : Stages.Data) (F P X : Closed) :
    Beta (fst (op c F ·ₗ P ·ₗ X)) (F ·ₗ fst X) :=
  (Beta.app (step _ _ _ _) .refl).trans (fstBox _ _)

theorem accepted (c : Stages.Data) (F P X : Closed) :
    accept (raw (op c F) P X) ↔ Fixed F (fst X) ∧ can (op c F) (op c F ·ₗ P ·ₗ X) X := by
  unfold raw
  rw [reads]
  exact and_congr_left fun _ =>
    ⟨fun h => (first _ _ _ _).symm.trans h,fun h => (first _ _ _ _).trans h⟩

theorem projection (a : Fixed F (fst X)) (h : can (op c F) X Y) :
    Beta (fst Y) (fst X) := by
  obtain ⟨d,e⟩ := h
  induction d generalizing Y with
  | z => exact .app e.symm .refl
  | p t d _ ih =>
    rw [Paths.run] at e
    exact (Beta.app e.symm .refl).trans ((first _ _ _ _).trans
      ((Beta.app .refl (ih (Y := Paths.run (op c F) d X) .refl)).trans a))

variable (b : Good c)
include b

theorem second (i : Nat) : accept (twice c i) := stable (b.2.1 i).symm (b.1 0)

theorem member (a : accept X) : Beta (classifier c ·ₗ X) (key c) := by
  obtain ⟨i,h⟩ := b.2.2 _ a
  exact (Beta.app .refl h.symm).trans ((Links.realize c i).trans (.app .refl (b.2.1 i)))

theorem split (g : Beta (classifier c ·ₗ X) (classifier c ·ₗ Y)) :
    Beta X Y ∨ accept X ∧ accept Y := by
  apply Links.least (D := fun x y => Beta x y ∨ accept x ∧ accept y) Or.inl
    (fun d => d.imp Beta.symm And.symm) _ _ g
  · intro x y z l r
    rcases l with l|l <;> rcases r with r|r
    · exact .inl (l.trans r)
    · exact .inr ⟨stable l.symm r.1,r.2⟩
    · exact .inr ⟨l.1,stable r l.2⟩
    · exact .inr ⟨l.1,r.2⟩
  exact fun i => .inr ⟨b.1 i,second b i⟩

/-- On passing to the earlier state the two controls can be unrelated. -/
theorem smaller (ne : X ≠ Y) (e : ¬ accept (raw U P X))
    (l : Red (J c (raw U P X)) R) (r : Red (J c (raw U Q Y)) R) :
    Shorten.Smaller X Y R := by
  have d : raw U P X ≠ raw U Q Y := fun h => ne (separateBox h).2
  obtain ⟨_,w,v,M,a,f,k⟩ := leave (Links.extract l r) d
  cases w with
  | start => exact (v rfl).elim
  | stop => exact LiteralReturn.weaken (TwoImages.Separate.rightBox a f) k
  | first i => exact (e (stable (f.sound.trans a.sound.symm) (b.1 i))).elim
  | second i => exact (e (stable (f.sound.trans a.sound.symm) (second b i))).elim

theorem puts (d : Fixed F (fst X)) (h : can (op c F) (op c F ·ₗ P ·ₗ X) X) :
    Beta (op c F ·ₗ P ·ₗ X) (box (fst X) (key c)) :=
  (step _ _ _ _).trans (boxCongr d (member b ((accepted _ _ _ _).mpr ⟨d,h⟩)))

/-- Also inspect the last edge of the return path. If that path is
    empty it is the initial edge that supplies the answer. -/
theorem closedPath (d : Fixed F (fst X)) (h : can (op c F) (op c F ·ₗ P ·ₗ X) X) :
    Beta X (box (fst X) (key c)) := by
  have g := puts b d h
  obtain ⟨w,e⟩ := h
  cases w with
  | z => exact e.symm.trans g
  | p t w =>
    let Y := Paths.run (op c F) w (op c F ·ₗ P ·ₗ X)
    have r : can (op c F) X Y := follow (edge _ P _) ⟨w,.refl⟩
    have u := projection d r
    have s := (Spectrum.fixedCongr .refl u).mpr d
    exact e.symm.trans ((puts b s (follow (same _ e) r)).trans (boxCongr u .refl))

end FrontierResearch.TwoCoordinate.Switch
