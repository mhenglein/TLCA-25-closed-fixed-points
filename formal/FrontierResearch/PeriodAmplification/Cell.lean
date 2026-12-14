import FrontierResearch.PeriodAmplification.Base

/-! The input of a cell is a stream of packets, each a pair of a value
    and a marker. Before exposure the entire stream is the last argument. -/
namespace FrontierResearch.PeriodAmplification.Cell
open T Stages Recurrence LiteralReturn Base Book
open Injective (box subBox boxCongr project fst snd fstBox sndBox it itAdd itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q F H A B : Closed} {c : Stages.Data} {i j k n : Nat}

open Canonical (matrix subMatrix)
open TwoClasses.Gate (Pending pending pendingSmaller mixed)

def data (x : T α) := fst (fst x)

def shell (e s d t H u x : T α) :=
  box (data x) (lam (matrix e s d t (box H (u ·ₗ snd x))))

def inside (e s d t H u : T α) :=
  lam (shell (w e) (w s) (w d) (w t) (w H) (w u) (var none))

def half (c : Stages.Data) (H : Closed) :=
  lam (inside (w c.e) (w c.s) (w c.d) (w c.t) (w H) (var none ·ₗ var none))

def build (c : Stages.Data) (H : Closed) := half c H ·ₗ half c H
def state (c : Stages.Data) (H X : Closed) := build c H ·ₗ X
def output (c : Stages.Data) (H X : Closed) :=
  box (data X) (J c (box H (state c H (snd X))))

theorem shellSub {δ : Type} (σ : α → T δ) (e s d t h u x : T α) :
    sub σ (shell e s d t h u x) =
      shell (sub σ e) (sub σ s) (sub σ d) (sub σ t) (sub σ h) (sub σ u) (sub σ x) := by
  simp only [shell,subBox,subMatrix,sub,data,fst,snd,Factor.K,Factor.I,const,up]
  rfl

theorem start (c : Stages.Data) (H : Closed) :
    WeakHead.Head (build c H) (inside c.e c.s c.d c.t H (build c H)) := by
  apply Stages.fire
  simp only [inside,sub,shellSub,w,BohmSeed.shift,cancel]
  rfl

theorem finish (c : Stages.Data) (H X : Closed) :
    WeakHead.Head (inside c.e c.s c.d c.t H (build c H) ·ₗ X) (output c H X) := by
  apply Stages.fire
  simp only [shellSub,w,cancel,sub,plug]
  rw [output,J,outBody]
  rfl

theorem unfolds (c : Stages.Data) (H X : Closed) : Beta (state c H X) (output c H X) :=
  (WeakHead.Head.left (x := X) (start c H)).par.sound.trans (finish _ _ _).par.sound

theorem casesAt (r : Red (state c H X) R) : Pending X R ∨ Red (output c H X) R := by
  rcases Shorten.expose (.left (start c H)) r with q|q
  · exact .inl (pending q)
  exact (Shorten.expose (finish c H X) q).imp pending id

theorem value (c : Stages.Data) (H X : Closed) :
    Beta (fst (state c H X)) (data X) :=
  (Beta.app (unfolds _ _ _) .refl).trans (fstBox _ _)

theorem dataCongr (e : Beta X Y) : Beta (data X) (data Y) := .app (.app e .refl) .refl

theorem cellCongr (c : Stages.Data) (H : Closed) (e : Beta X Y) :
    Beta (state c H X) (state c H Y) := .app .refl e

theorem advance (c : Stages.Data) (u : Beta (snd Y) X) (d : Beta (F ·ₗ data X) (data Y)) :
    Beta (run c F ·ₗ state c (run c F) X) (state c (run c F) Y) := by
  apply (Base.step _ _ _).trans
  apply Beta.trans _ (unfolds _ _ _).symm
  exact boxCongr ((Beta.app .refl (value _ _ _)).trans d)
    ((Beta.app .refl (boxCongr .refl (cellCongr _ _ u.symm))).trans .root)

theorem pass (h : ¬ Fixed F (data X)) :
    ¬accept (box (run c F) (state c (run c F) X)) :=
  fun a => h ((Spectrum.fixedCongr .refl (value _ _ _)).mp ((accepted _ _ _).mp a).2)

theorem expose (h : ¬Beta X Y) (l : Red (state c H X) R) (r : Red (state c H Y) R) :
    Red (output c H X) R ∧ Red (output c H Y) R := by
  rcases casesAt l with a|a <;> rcases casesAt r with d|d
  · obtain ⟨_,u,v,_⟩ := pendingSmaller a d
    exact (h (u.sound.trans v.sound.symm)).elim
  · exact (mixed a d).elim
  · exact (mixed d a).elim
  · exact ⟨a,d⟩

variable (b : Roles c)
include b

theorem shorter (h : ¬Beta X Y) (g : ¬Beta (snd X) (snd Y)) (v : ¬Fixed F (data (snd X)))
    (l : Red (state c (run c F) X) R) (r : Red (state c (run c F) Y) R) :
    Shorten.Smaller (state c (run c F) (snd X)) (state c (run c F) (snd Y)) R := by
  obtain ⟨i,j⟩ := expose h l r
  obtain ⟨_,q,w,k⟩ := TwoImages.Separate.rightBox i j
  have ne : state c (run c F) (snd X) ≠ state c (run c F) (snd Y) := by
    intro e
    exact g (by rw [(app.inj e).2]; exact .refl)
  exact LiteralReturn.weaken (smaller b ne (pass v) q w) k

theorem disjoint {D : Closed → Closed → Prop}
    (keep : ∀ X Y, D X Y → D (snd X) (snd Y))
    (apart : ∀ X Y, D X Y → ¬Beta X Y)
    (away : ∀ X Y, D X Y → ¬Fixed F (data X))
    {X Y R : Closed} (d : D X Y) (l : Red (state c (run c F) X) R) (r : Red (state c (run c F) Y) R) : False := by
  have v := keep _ _ d
  obtain ⟨_,p,q,k⟩ := shorter b (apart _ _ d) (apart _ _ v) (away _ _ v) l r
  exact disjoint keep apart away v p q
termination_by nodes R

end FrontierResearch.PeriodAmplification.Cell
