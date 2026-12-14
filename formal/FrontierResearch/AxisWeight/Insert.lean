import FrontierResearch.AxisWeight.Nested
import FrontierResearch.AxisWeight.Guard

/-! Insert one item at level k. One direction uses a link after k.
    The converse only uses the weight of the inserted payload. -/
namespace FrontierResearch.AxisWeight.Insert
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open Stages Nested Recurrence

variable {c : Stages.Data} {k i : Nat} {M N P Q X Y : Closed} {R S : Body}

def raise (c : Stages.Data) : Nat → Body → Body
  | 0, r => r
  | k+1, r => raise c k (stage c k (entry c k) (r ·ₗ gAt c k))

def write (c : Stages.Data) (k : Nat) (M N : Closed) : Closed :=
  lam (raise c k (stage c k M (item c (k+1) N ·ₗ gAt c k)))

theorem down (l : Beta R (item c k M)) :
    Beta (raise c k R) (item c 0 M) := by
  induction k generalizing R with
  | zero => exact l
  | succ k ih =>
    exact ih ((Beta.app .refl (.app l .refl)).trans (Links.advance _ _ _).sound.symm)

theorem same (l : Beta (item c (k+1) N) (item c (k+1) (twice c k))) :
    Beta (write c k M N) (J c M) := by
  rw [J,outBody]
  have g := ((Stages.left (reachG c) (w (index c k))).trans (.step (finalG c k) .refl)).red
  exact .lam (down (.app .refl ((Beta.app l .refl).trans g.sound.symm)))

def Has (f : Score c) (k : Nat) (R : Body) (x : Int) :=
  ∃ M U j, R = stage c k M U ∧ Nested.Tail f k U j ∧ x = f.val M + j

theorem upScore {f : Score c} {x : Int} (a : Has f k R x) :
    Has f 0 (raise c k R) x := by
  induction k generalizing R with
  | zero => exact a
  | succ k ih =>
    obtain ⟨M,U,j,rfl,h,e⟩ := a
    refine ih ⟨_,_,_,rfl,.cons h .nil,?_⟩
    omega

theorem agree {f : Score c} {x y : Int} (a : Has f k R x) (b : Has f k S y)
    (e : Beta (lam R) (lam S)) : x = y := by
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  obtain ⟨z,rfl,l⟩ := Shorten.binder p
  obtain ⟨_,eq,r⟩ := Shorten.binder q
  cases lam.inj eq
  obtain ⟨_,_,_,rfl,h,rfl⟩ := a
  obtain ⟨_,_,_,rfl,g,rfl⟩ := b
  exact (Nested.compare f z).1 h g l r

theorem weight (f : Score c) (b : Beta (write c k M N) (J c P)) :
    f.val M + (f.val N - f.val (entry c k)) = f.val P := by
  rw [J,outBody] at b
  have a : Has f k (stage c k M (item c (k+1) N ·ₗ gAt c k))
      (f.val M + (f.val N - f.val (entry c k))) :=
    ⟨_,_,_,rfl,.cons .nil .nil,by omega⟩
  exact agree (upScore a) ⟨_,_,_,rfl,.nil,by omega⟩ b

theorem image (c : Stages.Data) (e : Beta M N) : Beta (J c M) (J c N) :=
  (show Beta (classifier c ·ₗ M) (J c M) from .root).symm.trans ((Beta.app .refl e).trans .root)

theorem ends (c : Stages.Data) (k : Nat) : Beta (J c (twice c k)) (J c (entry c k)) :=
  (show Beta (classifier c ·ₗ twice c k) (J c (twice c k)) from .root).symm.trans
    ((Links.realize c k).symm.trans .root)

def color (c : Stages.Data) (Q : Closed) (N : Closed) := Beta (J c Q) (J c N)

theorem change {A B : Closed} (e : Beta (J c A) (J c B)) :
    color c Q A = color c Q B :=
  propext ⟨fun h => h.trans e,fun h => h.trans e.symm⟩

noncomputable def check (c : Stages.Data) (Q : Closed) : Score c where
  val X := Links.mark (color c Q X)
  same i := congrArg Links.mark (change (ends c i))
  respects e := congrArg Links.mark (change (image c e))

theorem cancelEntry (b : Beta (write c k M N) (J c M)) :
    Beta (J c (entry c k)) (J c N) := by
  let a := entry c k
  have h := weight (check c a) b
  have pos : color c a (entry c k) := .refl
  by_cases g : color c a N
  · exact g
  simp [check,Links.mark,pos,g] at h
  omega

end FrontierResearch.AxisWeight.Insert
