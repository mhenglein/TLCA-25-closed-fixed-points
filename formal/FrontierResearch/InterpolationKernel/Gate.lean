import FrontierResearch.InterpolationKernel.Diagonal

/-! Precompose by a map that fixes every slot and uses the current table on a
copy of the input space. Every argument to the gate stabilizes separately. -/
namespace FrontierResearch.InterpolationKernel.Gate
open T Slots Projection SwapLabels Print Read Matrix Diagonal FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box subBox boxCongr fstBox sndBox)
open DeedBox.Missed (post applyPost)
open OrdinaryInterpolation.Copy (shift)

def put (x : Closed) := const (const (lam (var none ·ₗ ren some x)))

theorem get (x y z t : Closed) : Beta (put x ·ₗ y ·ₗ z ·ₗ t) (t ·ₗ x) := by
  apply (Beta.app (Beta.app (constApply _ _) .refl) .refl).trans
  apply (Beta.app (constApply _ _) .refl).trans
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact .refl

theorem faithful (e : Beta (put x) (put y)) : Beta x y := by
  have b (v : Closed) := (get v ident ident ident).trans (identFixed v)
  exact (b x).symm.trans ((Beta.app (.app (.app e .refl) .refl) .refl).trans (b y))

def view (x z : Closed) := x ·ₗ const (Factor.K : Closed) ·ₗ x ·ₗ const z
def gate (t : Closed) : Closed :=
  lam (var none ·ₗ ren some (const (Factor.K : Closed)) ·ₗ var none ·ₗ
    const (ren some t ·ₗ var none))

theorem gateAt (t x : Closed) : Beta (gate t ·ₗ x) (view x (t ·ₗ x)) := by
  apply Beta.trans Beta.root
  simp only [const,view,sub,cancel,Head.shift,plug]
  exact .refl

theorem opened (t x : Closed) : Beta (gate t ·ₗ put x) (t ·ₗ put x) :=
  (gateAt _ _).trans ((get _ _ _ _).trans (constApply _ _))

theorem closed (t x y : Closed) : Fixed (gate t) (enc x y) := by
  apply (gateAt _ _).trans
  apply (Beta.app (Beta.app ((shift x y _).trans (constApply _ _)) .refl) .refl).trans
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

def encode (C X : Closed) := out C ident X

theorem embeds (h : Realizes n C) : Embeds (encode C) := by
  refine ⟨fun e => encCongr (.app .refl (boxCongr .refl e)) (.app .refl (boxCongr e .refl)),?_⟩
  intro X Y t
  rcases (h _ _ _ _).mp (recover t).1 with u | u | ⟨j,b,d⟩
  · exact u.2
  · exact u.1.symm.trans u.2
  have no := witnessNe (i := 0) (j := j.val+1) (by omega)
  rcases b with b|b <;> rcases d with d|d
  · exact b.2.trans d.2.symm
  · exact (no d.1).elim
  · exact (no b.1).elim
  · exact (no b.1).elim

def quote (m : Stages.Data) (s : Data.D) : Closed :=
  lam (ren some (Stages.classifier m) ·ₗ box (var none) (ren some (Data.lit s)))

theorem quoteAt (m : Stages.Data) (s : Data.D) (X : Closed) :
    Beta (quote m s ·ₗ X) (tag m X s) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox,cancel]
  exact .refl

def request (C t : Closed) : Closed :=
  lam (ren some (P C) ·ₗ box (ren some t ·ₗ var none) (ren some ident))

theorem requestAt (C t X : Closed) : Beta (request C t ·ₗ X) (out C (t ·ₗ X) ident) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox,sub,cancel,cancel]
  apply (applyP _ _).trans
  exact encCongr (.app .refl (boxCongr (fstBox _ _) (sndBox _ _)))
    (.app .refl (boxCongr (sndBox _ _) (fstBox _ _)))

def current (m : Stages.Data) (C : Closed) (i : Nat) :=
  gate (request C (quote m (grid (approx m (encode C) i) i)))

variable {m : Stages.Data}

def Settles (q : Nat → Closed) :=
  ∀ x : Closed, ∃ Y, Late fun i => Beta (q i ·ₗ x) Y

theorem quoteLimit (w : Prints m) (C : Closed) (p : Earliest X k) :
    Late fun i => Beta (quote m (grid (approx m (encode C) i) i) ·ₗ X)
      (tag m X (grid (answer m (encode C)) k)) := by
  obtain ⟨u,h⟩ := stabilizes w p (converges m (encode C))
  exact ⟨u,fun i b => (quoteAt _ _ _).trans (h i b)⟩

theorem requestLimit (w : Prints m) (C : Closed) (p : Earliest X k) :
    Late fun i => Beta (request C (quote m (grid (approx m (encode C) i) i)) ·ₗ X)
      (out C (tag m X (grid (answer m (encode C)) k)) ident) := by
  obtain ⟨u,h⟩ := quoteLimit w C p
  exact ⟨u,fun i b => (requestAt _ _ _).trans
    (encCongr (.app .refl (boxCongr (h i b) .refl)) (.app .refl (boxCongr .refl (h i b))))⟩

theorem every (w : Prints m) (C : Closed) : Settles (current m C) := by
  intro x
  obtain ⟨k,e⟩ := existsEarliest x
  obtain ⟨u,h⟩ := requestLimit w C e
  refine ⟨view x (out C (tag m x (grid (answer m (encode C)) k)) ident),u,fun i b => ?_⟩
  exact (gateAt _ _).trans (.app .refl (.lam (Factor.weaken (h i b) some)))

theorem onCopy (w : Prints m) (C : Closed) (p : Earliest (put x) k) :
    Late fun i => Beta (current m C i ·ₗ put x)
      (out C (tag m (put x) (grid (answer m (encode C)) k)) ident) := by
  obtain ⟨u,h⟩ := requestLimit w C p
  exact ⟨u,fun i b => (opened _ _).trans (h i b)⟩

end FrontierResearch.InterpolationKernel.Gate
