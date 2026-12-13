import FrontierResearch.Projection
import FrontierResearch.Payload

/-! A recursive return on two coordinates. The condition on H is a
    comparison at a specified reduct, not just injectivity modulo beta. -/
namespace FrontierResearch.TwoClasses.Return
open T Slots WeakHead Recurrence
open Injective (box boxCongr fst snd subBox fstBox sndBox project)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {H X Y Z a b c d : Closed}

def turn (x : T A) := box (snd x) (fst x)
def value (g x : T A) := enc (g ·ₗ x) (g ·ₗ turn x)
def nextArg (h g x : T A) := box (h ·ₗ value g x)
  (h ·ₗ enc (g ·ₗ turn x) (g ·ₗ x))

def block (h g : T A) := lam (ren some g ·ₗ
  nextArg (ren some h) (ren some g) (var none))
def half (h : T A) := lam (block (ren some h) (var none ·ₗ var none))
def call (h : T A) := half h ·ₗ half h
def step (h x : T A) := nextArg h (call h) x
def showPair (h a b : T A) := value (call h) (box a b)

theorem turnSub (s : A → T B) (x : T A) :
    sub s (turn x) = turn (sub s x) := by
  rw [turn,subBox]; rfl

theorem nextSub (s : A → T B) (h g x : T A) :
    sub s (nextArg h g x) = nextArg (sub s h) (sub s g) (sub s x) := by
  simp only [nextArg,value,subBox,sub,encSub,turnSub]

theorem blockSub (s : A → T B) (h g : T A) :
    sub s (block h g) = block (sub s h) (sub s g) := by
  simp only [block,sub,nextSub,BohmSeed.shift]; rfl

theorem first (H : Closed) : WeakHead.Head (call H) (block H (call H)) := by
  apply Stages.fire
  rw [blockSub,cancel]; rfl

theorem second (H X : Closed) :
    WeakHead.Head (block H (call H) ·ₗ X) (call H ·ₗ step H X) := by
  apply Stages.fire
  rw [sub,nextSub,cancel,cancel]; rfl

theorem advance (H X : Closed) : Red (call H ·ₗ X) (call H ·ₗ step H X) :=
  .step (WeakHead.Head.left (x := X) (first H)).par (.step (second H X).par .refl)

theorem turnBox (a b : Closed) : Beta (turn (box a b)) (box b a) :=
  boxCongr (sndBox _ _) (fstBox _ _)

theorem turnCongr (e : Beta X Y) : Beta (turn X) (turn Y) :=
  boxCongr (.app e .refl) (.app e .refl)

theorem turnTwice (a b : Closed) : Beta (turn (turn (box a b))) (box a b) :=
  (turnCongr (turnBox _ _)).trans (turnBox _ _)

theorem stepCongr (H : Closed) (e : Beta X Y) : Beta (step H X) (step H Y) := by
  have l := Beta.app (Beta.refl (m := call H)) e
  have r := Beta.app (Beta.refl (m := call H)) (turnCongr e)
  exact boxCongr (.app .refl (encCongr l r)) (.app .refl (encCongr r l))

theorem turnStep (H a b : Closed) :
    Beta (turn (step H (box a b))) (step H (turn (box a b))) := by
  have d : Beta (call H ·ₗ box a b) (call H ·ₗ turn (turn (box a b))) :=
    .app .refl (turnTwice _ _).symm
  exact (turnBox _ _).trans (boxCongr (.app .refl (encCongr .refl d))
    (.app .refl (encCongr d .refl)))

theorem turnedAdvance (H a b : Closed) :
    Beta (call H ·ₗ turn (box a b)) (call H ·ₗ turn (step H (box a b))) :=
  (advance _ _).sound.trans (.app .refl (turnStep _ _ _).symm)

theorem idempotent (H a b : Closed) :
    Beta (step H (box a b)) (step H (step H (box a b))) := by
  have l := (advance H (box a b)).sound
  have r := turnedAdvance H a b
  exact boxCongr (.app .refl (encCongr l r)) (.app .refl (encCongr r l))

/-- Raw endpoints before any return, or a last return whose two calls
    can still be reached from the original call in the first position. -/
def Last (H X Z : Closed) : Prop :=
  Red X Z ∨ ∃ V, Red (call H ·ₗ X) (call H ·ₗ V) ∧
    Beta (step H X) (step H V) ∧ Red (step H V) Z

theorem traceLast {a b : Closed} {i : Nat} {V : Closed} (h : Stages.Trace i (call H ·ₗ box a b) V)
    (e : Below V Z) : ∃ l r, Z = l ·ₗ r ∧ Last H (box a b) r := by
  rcases Stages.cut (.step (first H) .refl) h with ⟨_,rfl,_,_⟩ | ⟨j,lt,t⟩
  · cases e with | app _ r => exact ⟨_,_,rfl,.inl r⟩
  · have u := second H (box a b)
    unfold block at u
    have eq := WeakHead.Head.det WeakHead.Head.root u
    rw [eq] at t
    obtain ⟨l,r,z,k⟩ := traceLast (a := H ·ₗ showPair H a b) (b := _) t e
    refine ⟨l,r,z,.inr ?_⟩
    rcases k with k | ⟨w,g,f,p⟩
    · exact ⟨_,.refl,.refl,k⟩
    · exact ⟨_,(advance _ _).trans g,(idempotent _ _ _).trans f,p⟩
termination_by i

theorem last (r : Red (call H ·ₗ box a b) Z) :
    ∃ l s, Z = l ·ₗ s ∧ Last H (box a b) s := by
  obtain ⟨_,h,e⟩ := WeakHead.factor r
  obtain ⟨_,t⟩ := Stages.count h
  exact traceLast t e

theorem shapeSize {u v m : T A} (h : Shape u v m) :
    nodes u < nodes m ∧ nodes v < nodes m := by
  induction h with
  | raw | both => simp only [enc,nodes]; omega
  | one _ _ ih => simp only [nodesRen] at ih; simp only [wrap,nodes,nodesRen]; omega
  | layer _ ih => simp only [wrap,nodes,nodesRen]; omega

theorem encSmaller {R : Closed} (l : Red (enc a b) R) (r : Red (enc c d) R) :
    Shorten.Smaller a c R := by
  obtain ⟨_,_,i,_,e⟩ := (Shape.raw a b).follow l
  obtain ⟨_,_,j,_,f⟩ := (Shape.raw c d).follow r
  obtain ⟨rfl,rfl⟩ := e.det f rfl
  exact ⟨_,i,j,(shapeSize e).1⟩

theorem boxSmaller {R : Closed} (l : Red (box a b) R) (r : Red (box c d) R) :
    Shorten.Smaller a c R := by
  obtain ⟨_,rfl,i⟩ := Shorten.binder l
  obtain ⟨_,s,j⟩ := Shorten.binder r
  cases T.lam.inj s
  obtain ⟨_,_,rfl,u,_⟩ := Payload.aRed i
  obtain ⟨_,_,w,v,_⟩ := Payload.aRed j
  have f := (T.app.inj (T.app.inj w).1).2
  cases f
  obtain ⟨_,p,rfl⟩ := unrename a u
  obtain ⟨_,q,q'⟩ := unrename c v
  have j' := congrArg (sub (plug ident)) q'
  rw [cancel,cancel] at j'
  cases j'
  exact ⟨_,p,q,by simp only [nodes,nodesRen]; omega⟩

/-- A common reduct of the H-images of two slot terms gives a smaller
    common reduct of the first slots. No demand on unrelated inputs. -/
def Reads (H : Closed) : Prop := ∀ a b c d R : Closed,
  Red (H ·ₗ enc a b) R → Red (H ·ₗ enc c d) R → Shorten.Smaller a c R

theorem stepSmaller (read : Reads H) (l : Red (step H X) Z) (r : Red (step H Y) Z) :
    Shorten.Smaller (call H ·ₗ X) (call H ·ₗ Y) Z := by
  obtain ⟨_,i,j,h⟩ := boxSmaller l r
  obtain ⟨_,u,v,t⟩ := read _ _ _ _ _ i j
  exact ⟨_,u,v,Nat.lt_trans t h⟩

def Related (H X Y : Closed) : Prop :=
  Beta X Y ∨ Beta X (step H Y) ∨ Beta (step H X) Y

theorem descend {Z : Closed} (read : Reads H)
    (l : Red (call H ·ₗ box a b) Z) (r : Red (call H ·ₗ box c d) Z) :
    Related H (box a b) (box c d) := by
  obtain ⟨_,_,rfl,i⟩ := last l
  obtain ⟨_,_,e,j⟩ := last r
  obtain ⟨rfl,rfl⟩ := T.app.inj e
  rcases i with i | ⟨_,f,k,i⟩ <;> rcases j with j | ⟨_,g,t,j⟩
  · exact .inl (i.sound.trans j.sound.symm)
  · exact .inr (.inl (i.sound.trans (j.sound.symm.trans t.symm)))
  · exact .inr (.inr (k.trans (i.sound.trans j.sound.symm)))
  · obtain ⟨_,u,v,h⟩ := stepSmaller read i j
    exact descend read (f.trans u) (g.trans v)
termination_by nodes Z
decreasing_by subst_vars; rw [nodes]; omega

theorem kernel (read : Reads H) :
    Beta (call H ·ₗ box a b) (call H ·ₗ box c d) ↔ Related H (box a b) (box c d) := by
  constructor
  · intro e
    obtain ⟨_,l,r⟩ := churchRosser.mp e
    exact descend read l r
  · rintro (h | h | h)
    · exact .app .refl h
    · exact (Beta.app .refl h).trans (advance _ _).sound.symm
    · exact (advance _ _).sound.trans (.app .refl h)

end FrontierResearch.TwoClasses.Return
