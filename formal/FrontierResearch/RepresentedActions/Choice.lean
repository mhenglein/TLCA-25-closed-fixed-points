import FrontierResearch.RepresentedActions.Outside
import FrontierResearch.RepresentedActions.Barrier

/-! The extra reader can prevent simultaneous selection at three
    parameters. The test concerns only the indicated rows of this reader. -/
namespace FrontierResearch.RepresentedActions.Choice
open T Stages Recurrence LiteralReturn Tags Cover Histories DeedBox.Missed Trial Equations
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

variable {s : System α} {a b : α} {t : α → α} {L : Closed}

def Solution (s : System α) (c : Stages.Data) (t : α → α) (Z : Closed) :=
  ∃ a b, Beta Z (copy s c b) ∧ s.step (s.combine (t a) b) = b

def Unequal (S : Closed → Prop) (x y : Closed) := S x ∧ S y ∧ ¬ Beta x y

/-- Other parameters of the binary reader may implement other operations,
    for instance undoing the action on its range. -/
structure Test (s : System α) (c : Stages.Data) (t : α → α) : Prop where
  inputs : ∃ L : Closed, (∀ X, ∃ a, s.code (L ·ₗ X) (t a)) ∧
    ∀ a, s.code (L ·ₗ s.rep a) (t a)
  two : ∃ a b : α, a ≠ b
  separate : ∀ a b z, s.step (s.combine (t a) z) = z → s.step (s.combine (t b) z) = z → a = b
  detect : Detects (Unequal (Solution s c t))
  recognize : Search (inside s c)

theorem stable (s : System α) (c : Stages.Data) (t : α → α) :
    ClosedUnder (Solution s c t) := by
  rintro x y h ⟨a,b,e,u⟩
  exact ⟨a,b,h.symm.trans e,u⟩

theorem insideClosed (s : System α) (c : Stages.Data) : ClosedUnder (inside s c) := by
  rintro x y h ⟨a,e⟩
  exact ⟨a,h.symm.trans e⟩

theorem special {S : Closed → Prop} (u : ClosedUnder S) (p : Detects (Unequal S)) :
    ∃ z : Closed, ∀ P Y : Closed, S (P ·ₗ z) → S (P ·ₗ Y) → Beta (P ·ₗ z) (P ·ₗ Y) := by
  obtain ⟨_,g,_,dis,all⟩ := p
  obtain ⟨z,h⟩ := protect g dis
  refine ⟨z,?_⟩
  intro P Y d e
  obtain ⟨x,y,v,w,b⟩ := h Y (P ·ₗ z) (P ·ₗ Y) (.apply (.base .refl) (.add ⟨rfl,rfl⟩))
  exact Classical.byContradiction fun ne =>
    b (all x y ⟨u v.symm d,u w.symm e,fun a => ne (v.symm.trans (a.trans w))⟩)

def rows (c : Stages.Data) (L : Closed) : Closed :=
  lam (lam (w (w (action c)) ·ₗ (w (w (binary c)) ·ₗ
    (w (w (LiteralReturn.op c 0)) ·ₗ (w (w L) ·ₗ var (some none))) ·ₗ var none)))

theorem rowsAt (c : Stages.Data) (L X Y : Closed) :
    Beta (rows c L ·ₗ X ·ₗ Y)
      (action c ·ₗ (binary c ·ₗ (LiteralReturn.op c 0 ·ₗ (L ·ₗ X)) ·ₗ Y)) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,w,BohmSeed.shift,up,plug,cancel]
  exact .refl

variable (m : Menu s c)
include m

theorem useRow (g : s.code (L ·ₗ X) a) (h : Beta Y (copy s c b)) :
    Beta (rows c L ·ₗ X ·ₗ Y) (copy s c (s.step (s.combine a b))) := by
  have u : Beta (LiteralReturn.op c 0 ·ₗ (L ·ₗ X)) (copy s c a) :=
    (applyOp _ _ _).trans (label m g)
  have v := (Beta.app (Beta.app (Beta.refl (m := binary c)) u) h).trans (combine m a b)
  exact (rowsAt _ _ _ _).trans ((Beta.app .refl v).trans (step m _))

theorem read (g : s.code (L ·ₗ X) a) (h : Beta Y (copy s c b))
    (k : Beta (rows c L ·ₗ X ·ₗ Y) Y) : s.step (s.combine a b) = b :=
  (Cover.eq m).mp ((useRow m g h).symm.trans (k.trans h))

theorem three (p : Test s c t) :
    ∃ L X Y Z, Sends (inside s c) (rows c L) [X,Y,Z] ∧
      ∀ P, ¬Selects (inside s c) (rows c L) [X,Y,Z] P := by
  obtain ⟨L,f,g⟩ := p.inputs
  obtain ⟨a,b,n⟩ := p.two
  obtain ⟨Z,k⟩ := special (stable _ _ _) p.detect
  refine ⟨L,s.rep a,s.rep b,Z,?_,?_⟩
  · rintro X _ _ ⟨_,e⟩
    obtain ⟨_,u⟩ := f X
    exact ⟨_,useRow m u e⟩
  intro P u
  obtain ⟨⟨b₀,r⟩,d⟩ := u Z (by simp)
  obtain ⟨_,h⟩ := f Z
  have z : Solution s c t (P ·ₗ Z) := ⟨_,_,r,read m h r d⟩
  have both (x : α) (l : s.rep x ∈ [s.rep a,s.rep b,Z]) :
      s.step (s.combine (t x) b₀) = b₀ := by
    obtain ⟨⟨_,e⟩,q⟩ := u _ l
    have w := k P (s.rep x) z ⟨x,_,e,read m (g x) e q⟩
    exact read m (g x) (w.symm.trans r) q
  exact n (p.separate _ _ _ (both a (by simp)) (both b (by simp)))

theorem small (p : Test s c t) : Barrier.Small (inside s c) := by
  obtain ⟨_,_,_,_,h,b⟩ := three m p
  exact Barrier.barrier (insideClosed s c) p.recognize h b

end FrontierResearch.RepresentedActions.Choice
