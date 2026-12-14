import FrontierResearch.AxisWeight.Term

/-! A two-level modification of a literal list. The lower item has a
    nonempty tail of its own. Scores are used only in proofs. -/
namespace FrontierResearch.RestrictedFeedback.Insert
open T Stages LiteralReturn AxisWeight AxisWeight.Nested
open AxisWeight.Insert (Has raise down upScore agree)
open AxisWeight.Term (wrapAt upBody piece fillAt fillPiece congrAt)
open Injective (box fst snd fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {c : Data} {i k n : Nat} {X Y Z M N P : Closed} {R S : Body}

/-- Move an expression at level i+n back to level i. -/
def liftFrom (c : Data) (i : Nat) : Nat → Body → Body
  | 0, r => r
  | n+1, r => liftFrom c i n (stage c (i+n) (entry c (i+n)) (r ·ₗ gAt c (i+n)))

theorem fold (h : Beta R (item c (i+n) M)) :
    Beta (liftFrom c i n R) (item c i M) := by
  induction n generalizing R with
  | zero => exact h
  | succ n ih => exact ih ((Beta.app .refl (.app h .refl)).trans (Links.advance _ _ _).sound.symm)

theorem liftScore {f : Score c} {x : Int} (a : Has f (i+n) R x) :
    Has f i (liftFrom c i n R) x := by
  induction n generalizing R with
  | zero => exact a
  | succ n ih =>
    obtain ⟨M,U,j,rfl,h,e⟩ := a
    refine ih ⟨_,_,_,rfl,.cons h .nil,?_⟩
    omega

def two (c : Data) (j : Nat) (X Y : Closed) :=
  stage c j X (item c (j+1) Y ·ₗ gAt c j)

theorem front (h : Beta X (entry c i)) :
    Beta (two c i X Y) (item c i Y) :=
  (Beta.app (.app .refl (.app .refl (Factor.weaken h some))) .refl).trans
    (Links.advance _ _ _).sound.symm

theorem back (h : Beta (item c (i+1) Y) (item c (i+1) (twice c i))) :
    Beta (two c i X Y) (item c i X) := by
  have e := ((Stages.left (reachG c) (w (index c i))).trans (.step (finalG c i) .refl)).red
  exact .app .refl ((Beta.app h .refl).trans e.sound.symm)

def nest (c : Data) (k n : Nat) (M X Y : Closed) : Closed :=
  lam (raise c k (stage c k M
    (liftFrom c (k+1) n (two c (k+1+n) X Y) ·ₗ gAt c k)))

theorem reduce (h : Beta (two c (k+1+n) X Y) (item c (k+1+n) Z))
    (b : Beta (two c k M Z) (item c k M)) :
    Beta (nest c k n M X Y) (J c M) := by
  rw [J,outBody]
  exact .lam (down ((Beta.app .refl (.app (fold (i := k+1) (n := n) h) .refl)).trans b))

theorem balance (f : Score c) (e : Beta (nest c k n M X Y) (J c M)) :
    f.val X + f.val Y = f.val (entry c k) + f.val (entry c (k+1+n)) := by
  rw [J,outBody] at e
  let j := k+1+n
  have a : Has f (k+1+n) (two c j X Y) (f.val X + f.val Y - f.val (entry c (k+1+n))) :=
    ⟨_,_,_,rfl,.cons .nil .nil,by omega⟩
  obtain ⟨A,U,i,b,t,r⟩ := liftScore (i := k+1) (n := n) a
  have d : Has f k (stage c k M (liftFrom c (k+1) n (two c j X Y) ·ₗ gAt c k))
      (f.val M + (f.val A + i - f.val (entry c k))) := by
    rw [b]
    exact ⟨_,_,_,rfl,.cons t .nil,by omega⟩
  have z := agree (y := f.val M) (upScore d) ⟨_,_,_,rfl,.nil,by omega⟩ e
  omega

/- Realize the three arguments as the components of ⟨M,⟨X,Y⟩⟩. -/
def frames (c : Data) (i : Nat) : Nat → Shorten.Template → Shorten.Template
  | 0, r => r
  | n+1, r => frames c i n (upBody (Stages.op c (i+n) (entry c (i+n))) ·ₗ
      (r ·ₗ upBody (gAt c (i+n))))

theorem fill (c : Data) (i n : Nat) (x : Closed) (r : Shorten.Template) :
    sub (up (plug x)) (frames c i n r) = liftFrom c i n (sub (up (plug x)) r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [frames,ih,sub,sub,upBody,upBody,dropOuter,dropOuter]
    rfl

def program (c : Data) (k n : Nat) : Closed :=
  let j := k+1+n
  let u := piece c j (fst (snd (var none))) ·ₗ
    ((piece c (j+1) (snd (snd (var none))) ·ₗ upBody (gAt c (j+1))) ·ₗ upBody (gAt c j))
  lam (lam (wrapAt c k (piece c k (fst (var none)) ·ₗ
    (frames c (k+1) n u ·ₗ upBody (gAt c k)))))

theorem applyProgram (c : Data) (k n : Nat) (x : Closed) :
    Beta (program c k n ·ₗ x) (nest c k n (fst x) (fst (snd x)) (snd (snd x))) := by
  apply Beta.trans .root
  rw [sub,fillAt,sub,fillPiece,sub,fill,sub,fillPiece,sub,sub,fillPiece]
  simp only [upBody,dropOuter]
  exact .refl

theorem congrLift (c : Data) (i n : Nat) (e : Beta R S) :
    Beta (liftFrom c i n R) (liftFrom c i n S) := by
  induction n generalizing R S with
  | zero => exact e
  | succ n ih => exact ih (.app .refl (.app e .refl))

theorem run (c : Data) (k n : Nat) (M X Y : Closed) :
    Beta (program c k n ·ₗ box M (box X Y)) (nest c k n M X Y) := by
  have x := (Beta.app (sndBox M (box X Y)) .refl).trans (fstBox X Y)
  have y := (Beta.app (sndBox M (box X Y)) .refl).trans (sndBox X Y)
  apply (applyProgram _ _ _ _).trans
  exact .lam (congrAt c k (.app (.app .refl (.app .refl
    (Factor.weaken (fstBox _ _) some))) (.app (congrLift c _ _ (.app
      (.app .refl (.app .refl (Factor.weaken x some))) (.app (Diagonal.level y) .refl))) .refl)))

end FrontierResearch.RestrictedFeedback.Insert
