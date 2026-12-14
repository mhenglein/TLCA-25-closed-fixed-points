import FrontierResearch.AxisWeight.Diagonal

/-! An actual closed term carrying the two payloads. -/
namespace FrontierResearch.AxisWeight.Term
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open Stages
open Injective (fst snd fstBox sndBox)
open _root_.FrontierResearch.AxisWeight.Insert
variable {c : Stages.Data} {k : Nat} {M N X Y : Closed} {R S : Body}

def upBody (m : Body) := ren (Option.map some) m

def wrapAt (c : Stages.Data) : Nat → Shorten.Template → Shorten.Template
  | 0, r => r
  | i+1, r => wrapAt c i (upBody (Stages.op c i (entry c i)) ·ₗ (r ·ₗ upBody (gAt c i)))

theorem fillAt (c : Stages.Data) (i : Nat) (x : Closed) (r : Shorten.Template) :
    sub (up (plug x)) (wrapAt c i r) = raise c i (sub (up (plug x)) r) := by
  induction i generalizing r with
  | zero => rfl
  | succ i ih =>
    rw [wrapAt,ih,sub,sub,upBody,upBody,dropOuter,dropOuter]
    rfl

def piece (c : Stages.Data) (k : Nat) (m : Body) : Shorten.Template :=
  upBody (fAt c k) ·ₗ (var none ·ₗ ren some m)

def insert (c : Stages.Data) (k : Nat) : Closed :=
  lam (lam (wrapAt c k (piece c k (fst (var none)) ·ₗ
    ((piece c (k+1) (snd (var none)) ·ₗ upBody (gAt c (k+1))) ·ₗ upBody (gAt c k)))))

theorem fillPiece (c : Stages.Data) (i : Nat) (x : Closed) (m : Body) :
    sub (up (plug x)) (piece c i m) = Stages.op c i (sub (plug x) m) := by
  rw [piece,sub,upBody,dropOuter,sub,BohmSeed.shift]
  rfl

theorem insertApply (c : Stages.Data) (i : Nat) (x : Closed) :
    Beta (insert c i ·ₗ x) (Insert.write c i (fst x) (snd x)) := by
  apply Beta.trans Beta.root
  rw [sub,fillAt,sub,fillPiece,sub,sub,fillPiece,upBody,upBody,dropOuter,dropOuter]
  exact .refl

theorem congrAt (c : Stages.Data) (i : Nat) (e : Beta R S) :
    Beta (raise c i R) (raise c i S) := by
  induction i generalizing R S with
  | zero => exact e
  | succ i ih => exact ih (.app .refl (.app e .refl))

theorem congr (c : Stages.Data) (i : Nat) (l : Beta M X) (r : Beta N Y) :
    Beta (Insert.write c i M N) (Insert.write c i X Y) :=
  .lam (congrAt c i (.app (.app .refl (.app .refl (Factor.weaken l some)))
    (.app (Diagonal.level r) .refl)))

theorem run (c : Stages.Data) (k : Nat) (M N : Closed) :
    Beta (insert c k ·ₗ box M N) (Insert.write c k M N) :=
  (insertApply _ _ _).trans (congr c k (fstBox M N) (sndBox M N))

/-- Given r and labels u,v, compare t applied to their slot with r.
    Leave the second label alone. -/
def family (c : Stages.Data) (k : Nat) (t : Closed) : Closed :=
  let x : T (Option (Option (Option Empty))) := enc (var (some none)) (var none)
  let lift := fun a : Closed => ren some (ren some (ren some a))
  lam (lam (lam (enc (lift (insert c k) ·ₗ box (box x (BohmSeed.tag 1))
    (box (box (lift t ·ₗ x) (var (some (some none)))) (BohmSeed.tag 0))) (var none))))

def firstTag (x : Closed) := box x (witness 1)
def changed (c : Stages.Data) (k : Nat) (t r u v : Closed) :=
  enc (Insert.write c k (firstTag (enc u v)) (raw (t ·ₗ enc u v) r)) v

theorem applyFamily (c : Stages.Data) (k : Nat) (t r u v : Closed) :
    Beta (family c k t ·ₗ r ·ₗ u ·ₗ v) (changed c k t r u v) := by
  apply Beta.trans (.app (.app .root .refl) .refl)
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,encSub,subBox,BohmSeed.tagSub,BohmSeed.shift,up,plug,cancel]
  exact encCongr (run _ _ _ _) .refl

end FrontierResearch.AxisWeight.Term
