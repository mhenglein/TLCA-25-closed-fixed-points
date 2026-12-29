# An open link with a recursive endpoint · Lean input

28 December 2026 · [Reproduction](fresh-replay.md)

[Proof](fresh.md). Full input, including a version of twoListLook that counts only applications. See first, wrapKernel, noFirst, witnesses, infinitely, fixedSeed, exactInner and innerList. Only the single-link instance has an infinitude conclusion here.

SHA-256 `b0e47bb159d20927e4dc89cb00ea4643fdc7bae044fcdf58ed8084ba60ec2ba1`

```lean
/- Two-list structural attempt.  The left and right C021 data are
   deliberately independent; only the right list supplies the D endpoints. -/
import FrontierResearch.FixedTraces.Select
import FrontierResearch.FixedTraces.Shell
import FrontierResearch.Probes
import FrontierResearch.Links
import FrontierResearch.AffineIterates
import FrontierResearch.Factor

namespace FrontierResearch.FreshLink
open T Recurrence Bohm
open FrontierResearch.Recurrence
open FrontierResearch.FixedTraces.Stage
open FrontierResearch.FixedTraces.Track
open FrontierResearch.FixedTraces.Select
open FrontierResearch.FixedTraces.Shell
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A : Type}
variable {c e : Stages.Data} {k : Nat} {X M N x : T A} {D : T A → Prop}
  {R S U V Z W u v : T (Option A)} {r : T A}

def bsize {A : Type} : T A → Nat
  | var _ => 0
  | app l r => bsize l + bsize r + 1
  | lam b => bsize b

theorem bsizeRen {B : Type} (m : T A) (f : A → B) : bsize (ren f m) = bsize m := by
  induction m generalizing B with
  | var => rfl
  | app _ _ l r => rw [ren,bsize,l,r,bsize]
  | lam _ h => rw [ren,bsize,h,bsize]

theorem bsizeSub {B : Type} (m : T A) (f : A → T B) (h : ∀ a, bsize (f a) = 0) :
    bsize (sub f m) = bsize m := by
  induction m generalizing B with
  | var a => exact h a
  | app _ _ l r => rw [sub,bsize,l _ h,r _ h,bsize]
  | lam _ g =>
    rw [sub,bsize,bsize]
    apply g
    rintro (_|a)
    · rfl
    · exact (bsizeRen (f a) some).trans (h a)

def Found (X : T A) (D : T A → Prop) (Z : T (Option A)) : Prop :=
  ∃ Y P, D Y ∧ Red X P ∧ Red Y P ∧ bsize P < bsize Z

theorem larger (w : Found X D U) (l : bsize U < bsize Z) : Found X D Z := by
  obtain ⟨_,_,a,b,h,d⟩ := w
  exact ⟨_,_,a,b,h,Nat.lt_trans d l⟩

def StagesAgree2 (c e : Stages.Data) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → D N → Tail e D k S →
    Red (stage c k M R) Z → Red (stage e k N S) Z → Found X D Z

def TailsAgree2 (c e : Stages.Data) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k R S}, Has c X k R → Tail e D k S →
    Red R Z → Red S Z → Found X D Z

def Smaller2 (c e : Stages.Data) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ z, bsize z < bsize Z → StagesAgree2 c e X D z ∧ TailsAgree2 c e X D z

theorem readOp2 (a : Ends e D) (ih : Smaller2 c e X D (V ·ₗ U)) (d : D N)
    (l : View c k X V) (r : View e k N V) : Found X D (V ·ₗ U) := by
  generalize eq : V = v at r
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have a1 := (app.inj (app.inj eq).2).2
      have a2 := congrArg (sub (plug X)) a1
      unfold wA at a2
      rw [cancel,cancel] at a2
      cases a2
      exact ⟨_,_,d,p,q,by simp only [bsize,wA,bsizeRen]; omega⟩
    | pending => cases eq
  | @pending b p =>
    cases r with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      have lt : bsize (ren closeName b) < bsize (lam b ·ₗ U) := by
        simp only [bsizeRen,bsize]; omega
      exact larger ((ih _ lt).1 (.inr .first) (a _).1
        (.cons d .nil .name) p q) lt

theorem stages2 (a : Ends e D) (ih : Smaller2 c e X D Z) : StagesAgree2 c e X D Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,e',d,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e'
  obtain ⟨n,w⟩ := onRight a b g t
  rcases onLeft f h with rfl | z
  · exact readOp2 a ih n l d
  · have lt : bsize u < bsize (v ·ₗ u) := by rw [bsize]; omega
    exact larger ((ih _ lt).2 z w a1 a2) lt

theorem rightItem2 (a : Ends e D)
    (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (d : Tail e D k S) (r : Red S Z) :
    ∃ N V W, D N ∧ Tail e D (k+1) V ∧ Tail e D k W ∧
      Red (stage e (k+1) N V ·ₗ W) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := parts l
  cases d with
  | name =>
    have er : Rigid (free : T (Option A)) := by intro _ g; cases g; rfl
    cases er.eq r
  | cons n t u => exact ⟨_,_,_,n,t,u,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,eq',f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj eq'
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,_,(a _).2,.nil,.nil,later⟩

theorem items2 (a : Ends e D) (ih : Smaller2 c e X D Z)
    (h : (M = X ∨ Has c X (k+1) U) ∨ Has c X k R)
    (d : Tail e D k S) (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (r : Red S Z) : Found X D Z := by
  obtain ⟨_,_,_,g,t,u,b⟩ := rightItem2 a l d r
  obtain ⟨v,w,rfl,p,q⟩ := parts l
  obtain ⟨_,_,eq',f,j⟩ := parts b
  obtain ⟨rfl,rfl⟩ := app.inj eq'
  rcases h with i | i
  · have lt : bsize v < bsize (v ·ₗ w) := by rw [bsize]; omega
    exact larger ((ih _ lt).1 i g t p f) lt
  · have lt : bsize w < bsize (v ·ₗ w) := by rw [bsize]; omega
    exact larger ((ih _ lt).2 i u q j) lt

theorem tails2 (a : Ends e D) (ih : Smaller2 c e X D Z) :
    TailsAgree2 c e X D Z := by
  intro k R S h d l r
  cases h with
  | first => exact items2 a ih (.inl (.inl rfl)) d l r
  | deep t => exact items2 a ih (.inl (.inr t)) d l r
  | later t => exact items2 a ih (.inr t) d l r

theorem compare2 (a : Ends e D) (X : T A) (Z : T (Option A)) :
    StagesAgree2 c e X D Z ∧ TailsAgree2 c e X D Z := by
  have ih : Smaller2 c e X D Z := by
    intro z lt
    exact compare2 a X z
  exact ⟨stages2 a ih,tails2 a ih⟩
termination_by bsize Z

inductive Mark2 (c : Stages.Data) (x : T A) (k : Nat) : T (Option A) → Prop where
  | atHead {R : T (Option A)} : Mark2 c x k (stage c k x R)
  | inside {M : T A} {R : T (Option A)} : Has c x k R → Mark2 c x k (stage c k M R)

inductive All2 (e : Stages.Data) (D : T A → Prop) (k : Nat) : T (Option A) → Prop where
  | step {M : T A} {R : T (Option A)} : D M → Tail e D k R → All2 e D k (stage e k M R)

theorem look2 (d : Ends e D) (a : Mark2 c x k u) (b : All2 e D k v)
    (l : Red (lam u) r) (h : Red (lam v) r) :
    ∃ y z, D y ∧ Red x z ∧ Red y z ∧ bsize z < bsize r := by
  obtain ⟨w,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,eq',q⟩ := Shorten.binder h
  cases lam.inj eq'
  have f : Found x D w := by
    cases b with
    | step g t =>
      cases a with
      | atHead => exact compare2 d x w |>.1 (.inl rfl) g t p q
      | inside m => exact compare2 d x w |>.1 (.inr m) g t p q
  obtain ⟨_,_,o,i,j,bound⟩ := f
  exact ⟨_,_,o,i,j,by rw [bsize]; omega⟩

theorem twoListLook (c e : Stages.Data) (x y : T A) (r : T A)
    (l : Red (L c x) r) (h : Red (L e y) r) :
    ∃ t v, (t = y ∨ Literal e t) ∧ Red x v ∧ Red t v ∧ bsize v < bsize r := by
  obtain ⟨t,z,dt,rx,rt,sz⟩ :=
    look2 (D := fun z : T A => z = y ∨ Literal e z)
      (fun k => ⟨.inr ((ends e k).1),.inr ((ends e k).2)⟩)
      (.atHead) (.step (.inl rfl) .nil) l h
  exact ⟨t,z,dt,rx,rt,by simpa using sz⟩

theorem closedTwoListLook (c e : Stages.Data) (x y r : Closed)
    (l : Red (L c x) r) (h : Red (L e y) r) :
    ∃ t v, (t = y ∨ Literal e t) ∧ Red x v ∧ Red t v ∧ bsize v < bsize r :=
  twoListLook c e x y r l h

theorem sameListLook (c : Stages.Data) (x y r : Closed)
    (l : Red (L c x) r) (h : Red (L c y) r) :
    ∃ t v, (t = y ∨ Literal c t) ∧ Red x v ∧ Red t v ∧ bsize v < bsize r :=
  closedTwoListLook c c x y r l h

#print axioms twoListLook
#print axioms closedTwoListLook
#print axioms sameListLook

end FrontierResearch.FreshLink
namespace FrontierResearch.FreshLink
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {x y t r : Closed}

def d : T A := lam (var none ·ₗ var none)
def o : T A := d ·ₗ d
theorem rigO : Rigid (o : T A) := by
  intro t p
  have a : Rigid (d : T A) := normalRigid rfl
  cases p with
  | app l r => rw [a l,a r]; rfl
  | root l r =>
    cases a r
    cases rigidSpine none 1 l
    rfl
theorem headOnly (b y : Closed) (r : Red (o ·ₗ b ·ₗ y) t) :
    ∃ b' y', t = o ·ₗ b' ·ₗ y' ∧ Red b b' ∧ Red y y' := by
  generalize he : o ·ₗ b ·ₗ y = v at r
  induction r generalizing b y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step a _ ih =>
    cases he
    cases a with
    | app g h =>
      cases g with
      | app r s =>
        cases rigO r
        obtain ⟨_,_,h1,h2,h3⟩ := ih _ _ rfl
        exact ⟨_,_,h1,.step s h2,.step h h3⟩
theorem peelLast {a b x y : Closed} (e : Beta (o ·ₗ a ·ₗ x) (o ·ₗ b ·ₗ y)) :
    Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,u,_,m⟩ := headOnly _ _ l
  obtain ⟨_,_,v,_,n⟩ := headOnly _ _ r
  rw [(app.inj (u.symm.trans v)).2] at m
  exact m.sound.trans n.sound.symm

namespace Loom
open Stages (auxA auxB a3 b2 fixF fixG pathF pathG pathA pathB)
variable {E B1 D T0 m n : T A}

def front (E s : T A) := auxA (var none) (Stages.w E) (Stages.w s)
def back (E s d : T A) := auxB (var none) (Stages.w E) (Stages.w s) (Stages.w d)
def halfG (E s d : T A) := fixG (front E s) (back E s d)
def halfF (E s d : T A) := fixF (front E s) (halfG E s d)
def tail (E s d t : T A) := halfG E s d ·ₗ Stages.w t
def slot (E s d t u : T A) := halfF E s d ·ₗ Stages.w t ·ₗ (var none ·ₗ Stages.w u)
def item (E s d t u : T A) := slot E s d t u ·ₗ tail E s d t
def row (E s d t u : T A) := lam (item E s d t u)

theorem subRow (E s d t u : T A) (f : A → T B) :
    sub f (row E s d t u) = row (sub f E) (sub f s) (sub f d) (sub f t) (sub f u) := by
  simp only [row,item,slot,tail,halfF,halfG,front,back,auxA,auxB,Shell.fixFSub,Shell.fixGSub,
    Stages.a3Sub,Stages.b2Sub,Stages.w,sub,BohmSeed.shift,up,ren]

theorem closedRow (c : Stages.Data) (y : Closed) :
    row c.e c.s c.d c.t y = Shell.L c y := by
  unfold Shell.L Stage.item Stage.stage Stage.op Stage.fAt Stage.gAt Stage.F
    Stage.G Stage.fstAux Stage.sndAux Stage.index
  have t (x : Closed) : (Stage.liftClosed x : Closed) = x := closedSelf x
  simp only [t]
  rfl

theorem frontStep (E s d t u : T A) :
    Beta (item E s d t u) (slot E s d t (E ·ₗ t) ·ₗ (item E s d (s ·ₗ t) u ·ₗ tail E s d t)) := by
  have a := (Beta.app (pathF (front E s) (halfG E s d)).red.sound (Beta.refl (m := Stages.w t))).trans
    (pathA (var none) (Stages.w E) (Stages.w s) (halfF E s d) (halfG E s d) (Stages.w t)).red.sound
  apply (Beta.app (Beta.app a .refl) .refl).trans
  apply (Beta.app Beta.root .refl).trans
  simp only [Stages.w,sub,up,plug,BohmSeed.shift,cancel]
  apply Beta.trans Beta.root
  simp only [sub,plug,cancel]
  exact .refl

theorem backStep (E s d t : T A) :
    Beta (tail E s d t) (item E s d (s ·ₗ t) (E ·ₗ (d ·ₗ t)) ·ₗ tail E s d t) := by
  have a := (pathG (front E s) (back E s d)).red.sound.trans
    (pathB (var none) (Stages.w E) (Stages.w s) (Stages.w d) (halfF E s d) (halfG E s d)).red.sound
  apply (Beta.app a .refl).trans
  apply Beta.trans Beta.root
  simp only [Stages.w,sub,plug,cancel]
  exact .refl

def count (s t : T A) : Nat → T A
  | 0 => t
  | k+1 => s ·ₗ count s t k

theorem trace (E s d t : T A) (k : Nat)
    (u : Beta (item E s d (count s t k) m) (item E s d (count s t k) n)) :
    Beta (item E s d t m) (item E s d t n) := by
  induction k with
  | zero => exact u
  | succ k ih =>
    apply ih
    exact (frontStep _ _ _ _ _).trans
      ((Beta.app .refl (.app u .refl)).trans (frontStep _ _ _ _ _).symm)

theorem pairPrint (E s d t : T A) (k : Nat) :
    Beta (row E s d t (E ·ₗ count s t k)) (row E s d t (E ·ₗ (d ·ₗ count s t k))) :=
  .lam (trace E s d t k
    ((Beta.app .refl (backStep _ _ _ _)).trans (frontStep _ _ _ _ _).symm))

theorem rowCongr (E s d t : T A) (u : Beta m n) :
    Beta (row E s d t m) (row E s d t n) :=
  .lam (.app (.app .refl (.app .refl (weaken u some))) .refl)

#print axioms pairPrint
end Loom
def echoAt (r x : T A) : T A :=
  lam (ren some r ·ₗ ren some r ·ₗ var none ·ₗ ren some x)
theorem echoSub (r x : T A) (v : A → T B) :
    sub v (echoAt r x) = echoAt (sub v r) (sub v x) := by
  simp only [echoAt,sub,BohmSeed.shift,up]


theorem headStack {p g : Closed} (u : WeakHead.Path p g) (v : Red (p ·ₗ x) r) :
    (∃ h t, r = h ·ₗ t ∧ Beta h p ∧ Red x t) ∨ Red (g ·ₗ x) r := by
  induction u with
  | refl => exact .inr v
  | step a _ ih =>
    rcases Shorten.expose (.left a) v with w|w
    · cases w with
      | app h t => exact .inl ⟨_,_,rfl,h.red.sound.symm,t⟩
    rcases ih w with ⟨_,_,rfl,k,j⟩|b
    · exact .inl ⟨_,_,rfl,k.trans a.par.sound.symm,j⟩
    exact .inr b

theorem beforeRoot {p g u : Closed} (l : WeakHead.Path p g)
    (step : Head (g ·ₗ x) u)
    (v : Red (p ·ₗ x) r) :
    (∃ h t, r = h ·ₗ t ∧ Beta h p ∧ Red x t) ∨ Red u r := by
  rcases headStack l v with k|k
  · exact .inl k
  rcases Shorten.expose step k with w|w
  · cases w with
    | app h t => exact .inl ⟨_,_,rfl,(l.red.trans h.red).sound.symm,t⟩
  exact .inr w

def Signal (p a : Closed) := ∃ b : T (Option Empty), Beta (p ·ₗ o) (o ·ₗ a ·ₗ lam b)

theorem signalMap {p h a : Closed} (b : Beta h p) (e : Signal p a) :
    Signal h a := by
  obtain ⟨_,v⟩ := e
  exact ⟨_,(Beta.app b .refl).trans v⟩

theorem noPending {p a : Closed} (u : Signal p a) (b : Closed) : p ≠ o ·ₗ b := by
  rintro rfl
  obtain ⟨_,k⟩ := u
  obtain ⟨_,l,h⟩ := churchRosser.mp (peelLast k)
  obtain ⟨_,e,_⟩ := Shorten.binder h
  cases (Rigid.eq rigO l).symm.trans e


def hold (z : T A) := lam (ren some z)
def ring (z a u : T A) := Loom.row I I (hold z) a u
def layer (z a u : T A) := o ·ₗ a ·ₗ ring z a u
def wrap (z u : T A) := lam (layer (ren some z) (var none) (ren some u))
def fresh (z : T A) := lam (layer (ren some z) (var none) (var none))
def starter : T A := lam (fresh (var none ·ₗ var none))
def anchor : T A := starter ·ₗ starter
def operate : T A := lam (wrap anchor (var none))
def paper (z a : Closed) : Stages.Data := ⟨I,I,hold z,a⟩

theorem holdSub (z : T A) (f : A → T B) :
    sub f (hold z) = hold (sub f z) := by
  simp only [hold,sub,BohmSeed.shift]

theorem layerSub (z a u : T A) (f : A → T B) :
    sub f (layer z a u) = layer (sub f z) (sub f a) (sub f u) := by
  simp only [layer,o,d,I,ring,sub,up,Loom.subRow,holdSub]

theorem wrapSub (z u : T A) (f : A → T B) :
    sub f (wrap z u) = wrap (sub f z) (sub f u) := by
  simp only [wrap,sub,layerSub,BohmSeed.shift,up]

theorem freshSub (z : T A) (f : A → T B) :
    sub f (fresh z) = fresh (sub f z) := by
  simp only [fresh,sub,layerSub,BohmSeed.shift,up]

theorem anchorSub (f : A → T B) : sub f anchor = anchor := by
  simp only [anchor,starter,sub,freshSub,up]

theorem anchorRen (f : A → B) : ren f anchor = anchor := by
  simpa only [BohmSeed.renAsSub] using anchorSub (fun a => var (f a))

theorem ringClosed (z a u : Closed) : ring z a u = Shell.L (paper z a) u :=
  Loom.closedRow (paper z a) u

theorem link (z a : T A) : Beta (ring z a a) (ring z a z) := by
  have p := Loom.pairPrint I I (hold z) a 0
  have d : Beta (I ·ₗ a) a := .root
  have k : Beta (I ·ₗ (hold z ·ₗ a)) z := by
    refine Beta.trans Beta.root ?_
    change Beta (hold z ·ₗ a) z
    apply Beta.trans Beta.root
    rw [cancel]
    exact .refl
  exact (Loom.rowCongr _ _ _ _ d.symm).trans (p.trans (Loom.rowCongr _ _ _ _ k))

theorem anchorStep : Head (anchor : T A) (fresh anchor) := by
  have h : Head (anchor : T A)
      (sub (plug starter) (fresh (var none ·ₗ var none))) := .root
  rw [freshSub] at h
  exact h

theorem opens (u : T A) : Beta (operate ·ₗ u) (wrap anchor u) := by
  apply Beta.trans Beta.root
  rw [wrapSub,anchorSub]
  exact .refl

theorem first : Fixed operate anchor := by
  apply (opens _).trans
  apply Beta.trans _ anchorStep.par.sound.symm
  exact .lam (.app .refl (link _ _).symm)

#print axioms first

theorem wrapAt (z u a : T A) : Beta (wrap z u ·ₗ a) (layer z a u) := by
  apply Beta.trans Beta.root
  rw [layerSub,cancel,cancel]
  exact .refl

theorem identAt (v : T A) : Beta (I ·ₗ v) v := .root

theorem listed (z a : Closed) (v : Closed) (h : Select.Literal (paper z a) v) :
    Beta v a ∨ Beta v z := by
  obtain ⟨w,⟨k,q⟩,rfl⟩ := Select.liftEnd h
  rw [closedSelf]
  rcases q with q | q
  · left
    apply q.trans
    apply (identAt (Stages.index (paper z a) k)).trans
    clear q
    induction k with
    | zero => exact .refl
    | succ k ih => exact (identAt _).trans ih
  · right
    apply q.trans
    apply (identAt _).trans
    change Beta (hold z ·ₗ Stages.index (paper z a) k) z
    apply Beta.trans Beta.root
    rw [cancel]
    exact .refl

theorem oneSide {z : Closed} (e : Beta (wrap z x) (wrap z y)) :
    Beta x y ∨ Beta x z := by
  have p := peelLast (((wrapAt _ _ z).symm.trans (Beta.app e .refl)).trans (wrapAt _ _ _))
  rw [ringClosed,ringClosed] at p
  obtain ⟨w,l,m⟩ := churchRosser.mp p
  obtain ⟨v,u,d,g,h,_⟩ := closedTwoListLook _ _ _ _ _ l m
  have i := g.sound.trans h.sound.symm
  rcases d with rfl|q
  · exact .inl i
  · exact .inr (i.trans ((listed z z v q).elim id id))

theorem wrapKernel (z x y : Closed) :
    Beta (wrap z x) (wrap z y) ↔ Beta x y := by
  constructor
  · intro e
    rcases oneSide e with h|h
    · exact h
    rcases oneSide e.symm with k|k
    · exact k.symm
    · exact h.trans k.symm
  · intro h
    exact .lam (.app .refl (Loom.rowCongr _ _ _ _ (weaken h some)))

theorem kernel (x y : Closed) : Beta (operate ·ₗ x) (operate ·ₗ y) ↔ Beta x y := by
  constructor
  · intro h
    exact (wrapKernel _ _ _).mp (((opens _).symm.trans h).trans (opens _))
  · exact Beta.app .refl

#print axioms wrapKernel
#print axioms kernel


def frame (z p a u : T A) := layer z a (echoAt p u)
def wait (z p a : T A) := lam (frame (ren some z) (ren some p) (ren some a) (var none))
def pointAt (z p : T A) := lam (wait (ren some z) (ren some p) (var none))
def engine (z : T A) := lam (pointAt (ren some z) (var none))
def path (z a u : T A) := engine z ·ₗ engine z ·ₗ a ·ₗ u
def loop (z u : T A) := echoAt (engine z) u

theorem frameSub (z p a u : T A) (v : A → T B) :
    sub v (frame z p a u) = frame (sub v z) (sub v p) (sub v a) (sub v u) := by
  simp only [frame,layerSub,echoSub]

theorem waitSub (z p a : T A) (v : A → T B) :
    sub v (wait z p a) = wait (sub v z) (sub v p) (sub v a) := by
  simp only [wait,sub,frameSub,BohmSeed.shift,up]

theorem pointSub (z p : T A) (v : A → T B) :
    sub v (pointAt z p) = pointAt (sub v z) (sub v p) := by
  simp only [pointAt,sub,waitSub,BohmSeed.shift,up]

theorem engineSub (z : T A) (v : A → T B) :
    sub v (engine z) = engine (sub v z) := by
  simp only [engine,sub,pointSub,BohmSeed.shift,up]

theorem loopSub (z u : T A) (v : A → T B) :
    sub v (loop z u) = loop (sub v z) (sub v u) := by
  rw [loop,echoSub,engineSub]; rfl

theorem engineRen (z : T A) (v : A → B) :
    ren v (engine z) = engine (ren v z) := by
  simpa only [BohmSeed.renAsSub] using engineSub z (fun a => var (v a))

theorem loopRen (z u : T A) (v : A → B) :
    ren v (loop z u) = loop (ren v z) (ren v u) := by
  simpa only [BohmSeed.renAsSub] using loopSub z u (fun a => var (v a))

theorem engineStep (z : T A) : Head (engine z ·ₗ engine z) (pointAt z (engine z)) := by
  have t : Head (engine z ·ₗ engine z)
    (sub (plug (engine z)) (pointAt (ren some z) (var none))) := .root
  rw [pointSub,cancel] at t
  exact t

theorem waitStep (z a : T A) :
    Head (pointAt z (engine z) ·ₗ a) (wait z (engine z) a) := by
  have t : Head (pointAt z (engine z) ·ₗ a)
    (sub (plug a) (wait (ren some z) (ren some (engine z)) (var none))) := .root
  rw [waitSub,cancel,cancel] at t
  exact t

theorem frameStep (z a x : T A) :
    Head (wait z (engine z) a ·ₗ x) (layer z a (loop z x)) := by
  have t : Head (wait z (engine z) a ·ₗ x)
    (sub (plug x) (frame (ren some z) (ren some (engine z)) (ren some a) (var none))) := .root
  rw [frameSub,cancel,cancel,cancel] at t
  exact t

theorem leadPath (z a : T A) :
    WeakHead.Path (engine z ·ₗ engine z ·ₗ a) (wait z (engine z) a) :=
  .step (.left (engineStep _)) (.step (waitStep _ _) .refl)

theorem run (z a x : T A) : Beta (path z a x) (layer z a (loop z x)) :=
  (Beta.app (leadPath _ _).red.sound .refl).trans (frameStep _ _ _).par.sound

theorem loopAt (z u a : T A) : Beta (loop z u ·ₗ a) (path z a u) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug,path]
  exact .refl

theorem loopWrap (z x : T A) : Beta (loop z x) (wrap z (loop z x)) := by
  rw [wrap,loopRen]
  apply Beta.lam
  simp only [engineRen]
  exact run (ren some z) (var none) (ren some x)

theorem more (x : Closed) : Fixed operate (loop anchor x) :=
  (opens _).trans (loopWrap _ _).symm

def supplier : Closed := lam (loop anchor (var none))
theorem give (x : Closed) : Beta (supplier ·ₗ x) (loop anchor x) := by
  apply Beta.trans Beta.root
  rw [loopSub,anchorSub]
  exact .refl

#print axioms loopWrap
#print axioms more
#print axioms give


variable {z a v : Closed}
def atI : Closed → Closed
  | lam b => sub (plug I) b
  | t => t

theorem atISize (w : Closed) : bsize (atI w) = bsize w := by
  cases w with
  | lam b =>
    apply bsizeSub b (plug I)
    rintro (_|a)
    · rfl
    · cases a
  | _ => rfl

theorem readLoop (l : Red (loop z x) r) : Red (path z I x) (atI r) := by
  obtain ⟨b,rfl,h⟩ := binder l
  have k := Probes.subRed (plug (I : Closed)) h
  simp only [sub,cancel,plug] at k
  exact k

theorem readFresh (l : Red (fresh z) r) : Red (layer z I I) (atI r) := by
  obtain ⟨b,rfl,h⟩ := binder l
  have k := Probes.subRed (plug (I : Closed)) h
  rw [layerSub,cancel] at k
  exact k

theorem lambdaNext {m n : Closed} {b : T (Option Empty)}
    (p : Head m n) (u : ∃ f g, m = f ·ₗ g)
    (l : Red m (lam b)) : Red n (lam b) := by
  rcases Shorten.expose p l with h|h
  · rcases u with ⟨_,_,rfl⟩
    cases h
  · exact h

theorem readAnchor (l : Red (loop z x) r) (m : Red anchor r) :
    Red (layer anchor I I) (atI r) := by
  obtain ⟨b,rfl,_⟩ := binder l
  exact readFresh (lambdaNext anchorStep ⟨_,_,rfl⟩ m)

theorem mismatch (z x : Closed) : ¬ Beta (loop z x) I := by
  intro e
  have f : Beta (o ·ₗ I ·ₗ ring z I (loop z x)) I :=
    ((run _ _ _).symm.trans (loopAt _ _ _).symm).trans
      ((Beta.app e .refl).trans (identAt _))
  obtain ⟨_,l,h⟩ := churchRosser.mp f
  obtain ⟨_,_,d,_,_⟩ := headOnly _ _ l
  obtain ⟨_,g,_⟩ := binder h
  cases d.symm.trans g

def WaitAt (x r : Closed) :=
  ∃ h t, r = h ·ₗ t ∧ Signal h I ∧ Red x t

def Visible (z u r : Closed) :=
  ∃ b p, r = o ·ₗ b ·ₗ p ∧ Red (Shell.L (paper z I) u) p

theorem showLayer (e : Red (layer z I v) r) : Visible z v r := by
  obtain ⟨_,_,a,_,h⟩ := headOnly _ _ e
  rw [ringClosed] at h
  exact ⟨_,_,a,h⟩

theorem cut (e : Red (path z I x) r) : WaitAt x r ∨ Visible z (loop z x) r := by
  rcases beforeRoot (leadPath z I) (frameStep z I x) e with ⟨p,t,rfl,h,u⟩|u
  · exact .inl ⟨p,t,rfl,signalMap h ⟨_,run z I o⟩,u⟩
  exact .inr (showLayer u)

theorem mixed (u : WaitAt x r) (w : Visible z v r) : False := by
  obtain ⟨p,t,rfl,h,_⟩ := u
  obtain ⟨b,_,e,_⟩ := w
  exact noPending h b (app.inj e).1

theorem early (u : WaitAt x r) (w : WaitAt y r) : Beta x y := by
  obtain ⟨_,_,rfl,_,a⟩ := u
  obtain ⟨_,_,e,_,b⟩ := w
  cases (app.inj e).2
  exact a.sound.trans b.sound.symm

#print axioms atISize
#print axioms readAnchor
#print axioms mismatch
#print axioms cut


theorem rightLiteral (h : Select.Literal (paper z a) v) :
    Beta v a ∨ ∀ {b : T (Option Empty)}, Red v (lam b) → Red z (lam b) := by
  obtain ⟨i,rfl|rfl⟩ := h
  · left
    rw [Stage.entry,Select.indexLift]
    change Beta (closedIn I ·ₗ closedIn (Stages.index (paper z a) i)) a
    rw [closedSelf,closedSelf]
    apply (identAt _).trans
    induction i with
    | zero => exact .refl
    | succ i ih => exact (identAt _).trans ih
  · right
    rw [Stage.twice,Select.indexLift]
    change ∀ {b : T (Option Empty)}, Red
      (closedIn I ·ₗ (closedIn (hold z) ·ₗ closedIn (Stages.index (paper z a) i))) (lam b) →
        Red z (lam b)
    rw [closedSelf,closedSelf,closedSelf]
    intro b d
    let j := Stages.index (paper z a) i
    have q : Head (I ·ₗ (hold z ·ₗ j)) (hold z ·ₗ j) := .root
    have u : Head (hold z ·ₗ j) (sub (plug j) (ren some z)) := .root
    rw [cancel] at u
    exact lambdaNext u ⟨_,_,rfl⟩ (lambdaNext q ⟨_,_,rfl⟩ d)

def Drop (x y r : Closed) := ∃ v, Red x v ∧ Red y v ∧ bsize v < bsize r

theorem descend {p : Closed} (e : Visible z (loop z x) p) (h : Visible z y p) :
    Drop (loop z x) y p ∨ Drop (loop z x) z p := by
  obtain ⟨b,k,rfl,l⟩ := e
  obtain ⟨_,_,d,g⟩ := h
  cases (app.inj d).2
  obtain ⟨v,w,t,u,m,lt⟩ := closedTwoListLook _ _ _ _ _ l g
  have sm : bsize w < bsize (o ·ₗ b ·ₗ k) := by rw [bsize]; omega
  rcases t with rfl|a
  · exact .inl ⟨_,u,m,sm⟩
  rcases rightLiteral a with s|s
  · exact (mismatch _ _ ((u.sound.trans m.sound.symm).trans s)).elim
  obtain ⟨b,rfl,_⟩ := binder u
  exact .inr ⟨_,u,s m,sm⟩

theorem noAnchor {r : Closed} (l : Red (loop anchor x) r) (m : Red anchor r) : False := by
  have a := showLayer (readAnchor l m)
  rcases cut (readLoop l) with q|q
  · exact mixed q a
  rcases descend q a with ⟨_,u,v,_⟩ | ⟨w,u,v,lt⟩
  · exact mismatch _ _ (u.sound.trans v.sound.symm)
  exact noAnchor u v
termination_by bsize r
decreasing_by rw [atISize] at lt; exact lt

theorem noFirst (x : Closed) : ¬ Beta (loop anchor x) anchor := by
  intro b
  obtain ⟨_,l,m⟩ := churchRosser.mp b
  exact noAnchor l m

theorem off {r : Closed} (e : ¬ Beta (loop z x) z)
    (l : Red (loop z x) r) (m : Red (loop z y) r) : Beta x y := by
  rcases cut (readLoop l) with q|q <;> rcases cut (readLoop m) with a|a
  · exact early q a
  · exact (mixed q a).elim
  · exact (mixed a q).elim
  rcases descend q a with ⟨w,u,v,lt⟩ | ⟨_,u,v,_⟩
  · exact off e u v
  · exact (e (u.sound.trans v.sound.symm)).elim
termination_by bsize r
decreasing_by rw [atISize] at lt; exact lt

theorem reflect (e : ¬ Beta (loop z x) z) (u : Beta (loop z x) (loop z y)) :
    Beta x y := by
  obtain ⟨_,l,m⟩ := churchRosser.mp u
  exact off e l m

theorem witnesses (x y : Closed) :
    Fixed operate (supplier ·ₗ x) ∧ ¬ Beta (supplier ·ₗ x) anchor ∧
      (Beta (supplier ·ₗ x) (supplier ·ₗ y) ↔ Beta x y) := by
  constructor
  · exact (Beta.app .refl (give x)).trans ((more x).trans (give x).symm)
  constructor
  · exact fun h => noFirst x ((give x).symm.trans h)
  constructor
  · intro h
    exact reflect (noFirst x) (((give x).symm.trans h).trans (give y))
  · exact Beta.app .refl

#print axioms rightLiteral
#print axioms descend
#print axioms noFirst
#print axioms reflect
#print axioms witnesses


theorem infinitely : Infinite operate :=
  ⟨fun i => supplier ·ₗ witness i,
    fun i => (witnesses (witness i) I).1,
    fun i j h => witnessDistinct i j ((witnesses _ _).2.2.mp h)⟩

/- Any closed program j can be placed inside the fresh link. -/
def builder (j : T A) := lam (fresh (ren some j ·ₗ var none))
def seed (j : Closed) := point (builder j)
def withInner (j : Closed) : Closed :=
  lam (wrap (ren some (j ·ₗ seed j)) (ren some j ·ₗ var none))

theorem openInner (j x : Closed) :
    Beta (withInner j ·ₗ x) (wrap (j ·ₗ seed j) (j ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,cancel,sub,cancel]
  exact .refl

theorem seedFresh (j : Closed) : Beta (seed j) (fresh (j ·ₗ seed j)) := by
  apply (pointFixed (builder j)).symm.trans
  apply Beta.trans Beta.root
  rw [freshSub,sub,cancel]
  exact .refl

theorem fixedSeed (j : Closed) : Fixed (withInner j) (seed j) := by
  apply (openInner _ _).trans
  apply Beta.trans _ (seedFresh _).symm
  exact .lam (.app .refl (link _ _).symm)

theorem exactInner (j x y : Closed) :
    Beta (withInner j ·ₗ x) (withInner j ·ₗ y) ↔ Beta (j ·ₗ x) (j ·ₗ y) := by
  constructor
  · intro h
    exact (wrapKernel _ _ _).mp (((openInner _ _).symm.trans h).trans (openInner _ _))
  · intro h
    exact (openInner _ _).trans (((wrapKernel _ _ _).mpr h).trans (openInner _ _).symm)

theorem fixedInner {j x y : Closed} (f : Fixed (withInner j) x) (g : Fixed (withInner j) y) :
    Beta x y ↔ Beta (j ·ₗ x) (j ·ₗ y) := by
  constructor
  · exact Beta.app .refl
  · intro h
    exact f.symm.trans (((exactInner _ _ _).mpr h).trans g)

theorem innerList (c : Stages.Data) (x y : Closed) :
    Beta (withInner (Stages.classifier c) ·ₗ x) (withInner (Stages.classifier c) ·ₗ y) ↔
      ∃ b, Links.Chain c x y b x y :=
  (exactInner _ _ _).trans (Links.kernel _ _ _)

#print axioms infinitely
#print axioms fixedSeed
#print axioms exactInner
#print axioms fixedInner
#print axioms innerList

end FrontierResearch.FreshLink
```
