import FrontierResearch.TwoCoordinate.Count
import FrontierResearch.PeriodAmplification.Cycle

/-! Control reads the cell builder and the current stream. Its
    computations can be arbitrary. The previous state occurs separately
    as the last payload, so it can be recovered at smaller size. -/
namespace FrontierResearch.TwoCoordinate.Cells
open T Stages Recurrence
open Injective (box fst snd boxCongr fstBox sndBox project it itCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {U V X Y Z A B F P Q R H : Closed} {i j n : Nat} {c : Stages.Data}
open Switch (op Good raw)
open LiteralReturn (J)
open Canonical (matrix subMatrix)
open PeriodAmplification
open TwoClasses.Gate (Pending pending pendingSmaller mixed)
variable {α δ : Type}

def shell (e s d t h f u x : T α) :=
  box (Cell.data x) (lam (matrix e s d t (raw h (f ·ₗ u ·ₗ x) (u ·ₗ snd x))))

def inside (e s d t h f u : T α) :=
  lam (shell (w e) (w s) (w d) (w t) (w h) (w f) (w u) (var none))

def half (c : Stages.Data) (H P : Closed) :=
  lam (inside (w c.e) (w c.s) (w c.d) (w c.t) (w H) (w P) (var none ·ₗ var none))

def build (c : Stages.Data) (H P : Closed) := half c H P ·ₗ half c H P
def state (c : Stages.Data) (H P X : Closed) := build c H P ·ₗ X
def output (c : Stages.Data) (H P X : Closed) :=
  box (Cell.data X) (J c (raw H (P ·ₗ build c H P ·ₗ X) (state c H P (snd X))))

theorem shellSub (σ : α → T δ) (e s d t h f u x : T α) :
    sub σ (shell e s d t h f u x) = shell (sub σ e) (sub σ s) (sub σ d)
      (sub σ t) (sub σ h) (sub σ f) (sub σ u) (sub σ x) := by
  simp only [shell,subBox,subMatrix,sub,raw,Cell.data,fst,snd,Factor.K,Factor.I,const,up]
  rfl

theorem start (c : Stages.Data) (H P : Closed) :
    WeakHead.Head (build c H P) (inside c.e c.s c.d c.t H P (build c H P)) := by
  apply Stages.fire
  simp only [inside,sub,shellSub,w,BohmSeed.shift,cancel]
  rfl

theorem finish (c : Stages.Data) (H P X : Closed) :
    WeakHead.Head (inside c.e c.s c.d c.t H P (build c H P) ·ₗ X) (output c H P X) := by
  apply Stages.fire
  simp only [shellSub,w,cancel,sub,plug]
  rw [output,J,outBody]
  rfl

theorem unfolds (c : Stages.Data) (H P X : Closed) : Beta (state c H P X) (output c H P X) :=
  (WeakHead.Head.left (x := X) (start c H P)).par.sound.trans (finish _ _ _ _).par.sound

theorem casesAt (r : Red (state c H P X) R) : Pending X R ∨ Red (output c H P X) R := by
  rcases Shorten.expose (.left (start c H P)) r with q|q
  · exact .inl (pending q)
  exact (Shorten.expose (finish c H P X) q).imp pending id

theorem value (c : Stages.Data) (H P X : Closed) :
    Beta (fst (state c H P X)) (Cell.data X) :=
  (Beta.app (unfolds _ _ _ _) .refl).trans (fstBox _ _)

theorem advance (u : Beta (snd Y) X) (d : Beta (F ·ₗ Cell.data X) (Cell.data Y))
    (t : Beta (P ·ₗ build c (op c F) P ·ₗ Y) Q) :
    Beta (op c F ·ₗ Q ·ₗ state c (op c F) P X) (state c (op c F) P Y) := by
  apply (Switch.step _ _ _ _).trans
  apply Beta.trans _ (unfolds _ _ _ _).symm
  exact boxCongr ((Beta.app .refl (value _ _ _ _)).trans d)
    ((Beta.app .refl (boxCongr (boxCongr .refl t.symm) (.app .refl u.symm))).trans .root)

theorem expose (h : ¬Beta X Y) (l : Red (state c H P X) R) (r : Red (state c H Q Y) R) :
    Red (output c H P X) R ∧ Red (output c H Q Y) R := by
  rcases casesAt l with a|a <;> rcases casesAt r with d|d
  · obtain ⟨_,u,v,_⟩ := pendingSmaller a d
    exact (h (u.sound.trans v.sound.symm)).elim
  · exact (mixed a d).elim
  · exact (mixed d a).elim
  · exact ⟨a,d⟩

variable (b : Good c) (p : Beta (it F (n+1) A) A) (h : ¬Fixed F A)
include b p h

/-- The control programs on opposite sides can even be different. -/
theorem disjoint {X Y R : Closed} (d : Cycle.Different F A n X Y)
    (l : Red (state c (op c F) P X) R) (r : Red (state c (op c F) Q Y) R) : False := by
  obtain ⟨i,j⟩ := expose (Cycle.apart _ _ _ _ _ d) l r
  obtain ⟨_,q,w,k⟩ := TwoImages.Separate.rightBox i j
  have v := Cycle.keep _ _ _ _ _ d
  have ne : state c (op c F) P (snd X) ≠ state c (op c F) Q (snd Y) := by
    intro e
    exact Cycle.apart _ _ _ _ _ v (by rw [(app.inj e).2]; exact .refl)
  have avoid (t : Closed) : ¬ Paths.accept (raw (op c F) t (state c (op c F) P (snd X))) :=
    fun a => Cycle.away p h _ _ v
      ((Spectrum.fixedCongr .refl (value _ _ _ _)).mp ((Switch.accepted _ _ _ _).mp a).1)
  obtain ⟨_,e,g,lt⟩ := Switch.smaller b ne (avoid _) q w
  exact disjoint v e g
termination_by nodes R
decreasing_by exact Nat.lt_trans lt k

def phase (c : Stages.Data) (F P A : Closed) (n : Nat) (X : Closed) (i : Nat) :=
  state c (op c F) P (Packets.stream F A n X i)

theorem distinct (u : i ≤ n) (v : j ≤ n)
    (e : Beta (phase c F P A n X i) (phase c F Q A n Y j)) : i = j ∧ Beta X Y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact disjoint b p h ⟨_,_,_,_,u,v,.refl,.refl,ne⟩ l r

end FrontierResearch.TwoCoordinate.Cells
