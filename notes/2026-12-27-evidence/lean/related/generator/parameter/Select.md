# Select.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Flexible
/- Literal list syntax and one-sided reading reused from Protected.lean.
   Does the parameter either expose the variable exactly or leave
   a tagged implementation outside its generated terms? -/
import FrontierResearch.Payload
namespace FrontierResearch.Select
open T WeakHead Recurrence
open Stages (Trace count cut stop left pathA pathB pathF pathG fire w
  auxA auxB a3 b2 fixF fixG)
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {m n p q : T A} {i : Nat}

structure Data (A : Type) where
  e : T A
  s : T A
  d : T A
  t : T A
def inst (r : A → T B) (c : Data A) : Data B :=
  ⟨sub r c.e, sub r c.s, sub r c.d, sub r c.t⟩
def lift (c : Data A) : Data (Option A) := ⟨w c.e, w c.s, w c.d, w c.t⟩
theorem instLift (r : A → T B) (c : Data A) :
    inst (up r) (lift c) = lift (inst r c) := by
  simp only [lift,inst,w,BohmSeed.shift]

def index (c : Data A) : Nat → T A
  | 0 => c.t
  | k+1 => c.s ·ₗ index c k
def entry (c : Data A) (k : Nat) := c.e ·ₗ index c k
def twice (c : Data A) (k : Nat) := c.e ·ₗ (c.d ·ₗ index c k)
def fstAux (c : Data A) (a : T A) := auxA a c.e c.s
def sndAux (c : Data A) (a : T A) := auxB a c.e c.s c.d
def G (c : Data A) (a : T A) := fixG (fstAux c a) (sndAux c a)
def F (c : Data A) (a : T A) := fixF (fstAux c a) (G c a)
def gAt (c : Data A) (a : T A) (k : Nat) := G c a ·ₗ index c k
def fAt (c : Data A) (a : T A) (k : Nat) := F c a ·ₗ index c k
def op (c : Data A) (a : T A) (k : Nat) (M : T A) := fAt c a k ·ₗ M
def stage (c : Data A) (a : T A) (k : Nat) (M R : T A) := op c a k M ·ₗ R
def item (c : Data A) (a : T A) (k : Nat) (M : T A) :=
  stage c a k M (gAt c a k)
def row (c : Data A) (a : T A) (k : Nat) (M : T A) :=
  w (op c a k (a ·ₗ entry c k)) ·ₗ (w (item c a (k+1) M) ·ₗ var none)
def list (c : Data A) (M : T A) :=
  lam (item (lift c) (var none) 0 (var none ·ₗ w M))

theorem indSub (r : A → T B) (c : Data A) (k : Nat) :
    sub r (index c k) = index (inst r c) k := by
  induction k with
  | zero => rfl
  | succ k h => rw [index,sub,h]; rfl

theorem fSub (r : A → T B) (c : Data A) (a : T A) (k : Nat) :
    sub r (fAt c a k) = fAt (inst r c) (sub r a) k := by
  simp only [fAt,F,G,fixF,fixG,Stages.Y,Stages.D,fstAux,sndAux,auxA,auxB,
    Stages.a3Sub,Stages.b2Sub,w,sub,BohmSeed.shift,up,inst,indSub]
  rfl
theorem gSub (r : A → T B) (c : Data A) (a : T A) (k : Nat) :
    sub r (gAt c a k) = gAt (inst r c) (sub r a) k := by
  simp only [gAt,G,fixF,fixG,Stages.Y,Stages.D,fstAux,sndAux,auxA,auxB,
    Stages.a3Sub,Stages.b2Sub,w,sub,BohmSeed.shift,up,inst,indSub]
  rfl

theorem listSub (r : A → T B) (c : Data A) (M : T A) :
    sub r (list c M) = list (inst r c) (sub r M) := by
  simp only [list,item,stage,op,sub,gSub,fSub,instLift,w,BohmSeed.shift,up]

theorem instSome (c : Data A) :
    inst (fun i => var (some i)) c = lift c := by
  simp only [inst,lift,w,BohmSeed.renAsSub]
theorem wInd (c : Data A) (k : Nat) : w (index c k) = index (lift c) k := by
  induction k with
  | zero => rfl
  | succ k h => rw [index,show w (c.s ·ₗ _) = w c.s ·ₗ w (index c k) from rfl,h]; rfl
theorem wF (c : Data A) (a : T A) (k : Nat) :
    w (fAt c a k) = fAt (lift c) (w a) k := by
  rw [w,BohmSeed.renAsSub,fSub,instSome]
  congr 1
  exact (BohmSeed.renAsSub some a).symm
theorem wG (c : Data A) (a : T A) (k : Nat) :
    w (gAt c a k) = gAt (lift c) (w a) k := by
  rw [w,BohmSeed.renAsSub,gSub,instSome]
  congr 1
  exact (BohmSeed.renAsSub some a).symm
theorem wApp (m n : T A) : w (m ·ₗ n) = w m ·ₗ w n := rfl
theorem wEntry (c : Data A) (k : Nat) :
    w (entry c k) = entry (lift c) k := by rw [entry,wApp,wInd]; rfl
theorem wItem (c : Data A) (a : T A) (k : Nat) (M : T A) :
    w (item c a k M) = item (lift c) (w a) k (w M) := by
  simp only [item,stage,op,wApp,wF,wG]
theorem openRow (c : Data A) (a : T A) (k : Nat) (M : T A) :
    row c a k M =
      stage (lift c) (w a) k (w a ·ₗ entry (lift c) k)
        (item (lift c) (w a) (k+1) (w M) ·ₗ var none) := by
  simp only [row,stage,op,wApp,wF,wEntry,wItem]
theorem fill (c : Data A) (a : T A) (k : Nat) (M R : T A) :
    sub (plug R) (row c a k M) =
      stage c a k (a ·ₗ entry c k) (item c a (k+1) M ·ₗ R) := by
  simp only [row,stage,w,sub,plug,cancel]

theorem reachF (c : Data A) (a : T A) (k : Nat) :
    Path (fAt c a k) (a3 a c.e c.s (F c a) (G c a) (index c k)) :=
  (left (pathF (fstAux c a) (G c a)) (index c k)).trans
    (pathA a c.e c.s (F c a) (G c a) (index c k))
theorem reachRow (c : Data A) (a : T A) (k : Nat) (M : T A) :
    Path (op c a k M) (lam (row c a k M)) := by
  refine (left (reachF c a k) M).trans (.step (fire ?_) .refl)
  simp only [w,sub,BohmSeed.shift,plug,up,cancel]
  rfl

def beforeG (c : Data A) (a : T A) := b2 a c.e c.s c.d (F c a) (G c a)

theorem reachG (c : Data A) (a : T A) : Path (G c a) (beforeG c a) :=
  (pathG (fstAux c a) (sndAux c a)).trans
    (pathB a c.e c.s c.d (F c a) (G c a))

theorem finalG (c : Data A) (a : T A) (k : Nat) :
    WeakHead.Head (beforeG c a ·ₗ index c k)
      (item c a (k+1) (a ·ₗ twice c k) ·ₗ gAt c a k) := by
  unfold beforeG b2
  apply fire
  simp only [w,sub,cancel,plug]
  rfl

variable {c : Data A} {k : Nat} {a M N R U V Z : T A}

theorem already {b : T (Option A)} (h : Path (lam b) p) : lam b = p := by
  cases h with
  | refl => rfl
  | step a => cases a

theorem trRed (tr : Trace i m n) : Red m n := by
  induction tr with
  | refl => exact .refl
  | step a _ ih => exact .step a.par ih

theorem block (r : Trace i (stage c a k M R) Z) :
    (∃ v, Z = v ·ₗ M ·ₗ R ∧ Red (fAt c a k) v) ∨ Z = lam (row c a k M) ·ₗ R ∨
    ∃ j, j < i ∧ Trace j (stage c a k (a ·ₗ entry c k) (item c a (k+1) M ·ₗ R)) Z := by
  rcases cut (reachRow c a k M) r with ⟨u,rfl,h,t⟩ | ⟨j,l,f⟩
  · rcases cut (reachF c a k) h with ⟨v,rfl,g,_⟩ | ⟨_,_,u⟩
    · exact .inl ⟨_,rfl,trRed g⟩
    · have g := stop u
      rw [g] at t
      exact .inr (.inl (congrArg (fun f => f ·ₗ R) (g.trans (already t))))
  · rw [fill] at f
    exact .inr (.inr ⟨j,l,f⟩)

inductive Travel (c : Data A) (a : T A) (k : Nat) : T A → T A → T A → T A → Prop where
  | refl {M R : T A} : Travel c a k M R M R
  | more {M N R U : T A} :
      Travel c a k (a ·ₗ entry c k) (item c a (k+1) M ·ₗ R) N U → Travel c a k M R N U

theorem stopped {i : Nat} {M R : T A} (r : Trace i (stage c a k M R) Z) :
    ∃ N U, Travel c a k M R N U ∧
      ((∃ v, Z = v ·ₗ N ·ₗ U ∧ Red (fAt c a k) v) ∨ Z = lam (row c a k N) ·ₗ U) := by
  rcases block r with h | h | ⟨j,l,e⟩
  · exact ⟨_,_,.refl,.inl h⟩
  · exact ⟨_,_,.refl,.inr h⟩
  · obtain ⟨_,_,t,p⟩ := stopped e
    exact ⟨_,_,.more t,p⟩
termination_by i

inductive View (c : Data A) (a : T A) (k : Nat) (M : T A) : T A → Prop where
  | visible {v N : T A} :
      Red (fAt c a k) v → Red M N → View c a k M (v ·ₗ N)
  | pending {b : T (Option A)} :
      Red (row c a k M) b → View c a k M (lam b)

theorem stageCases (h : Red (stage c a k M R) Z) :
    ∃ N U v t, Travel c a k M R N U ∧ Z = v ·ₗ t ∧ View c a k N v ∧ Red U t := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  obtain ⟨_,_,t,u⟩ := stopped d
  rcases u with ⟨v,rfl,f⟩ | rfl
  · cases r with
    | app l g =>
      cases l with
      | app j l2 => exact ⟨_,_,_,_,t,rfl,.visible (f.trans j.red) l2,g⟩
  · cases r with
    | app l g =>
      cases l with
      | lam z => exact ⟨_,_,_,_,t,rfl,.pending z,g⟩

theorem noLam {b : T (Option A)} (h : Red (stage c a k M R) (lam b)) :
    False := by
  obtain ⟨_,_,_,_,_,e,_⟩ := stageCases h
  cases e

theorem nonempty (h : Red (item c a (k+1) M ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Red (item c a (k+1) M) v ∧ Red R t := by
  generalize e : item c a (k+1) M = u at h
  have inert : ∀ b, ¬ Red u (lam b) := by
    rw [←e]
    exact fun _ g => noLam g
  clear e
  generalize eq : u ·ₗ R = x at h
  induction h generalizing u R with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step g _ ih =>
    cases eq
    cases g with
    | root => exact (inert _ .refl).elim
    | app l r =>
      obtain ⟨_,_,w,j,k⟩ := ih _ (fun _ t => inert _ (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step r k⟩

theorem gCases (h : Red (gAt c a k) Z) :
    (∃ v t b, Z = v ·ₗ t ∧ Red v (lam b)) ∨
    Red (item c a (k+1) (a ·ₗ twice c k) ·ₗ gAt c a k) Z := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  rcases cut (reachG c a) d with ⟨u,rfl,_,l⟩ | ⟨_,_,t⟩
  · cases r with
    | app j _ =>
      obtain ⟨_,x,y⟩ := j.red.confluent l.red
      obtain ⟨_,rfl,_⟩ := Shorten.binder y
      exact .inl ⟨_,_,_,rfl,x⟩
  · right
    have eq := (WeakHead.Head.root (x := index c k)).det (finalG c a k)
    rw [eq] at t
    exact (trRed t).trans r.red


theorem viewRed (v : View c a k M V) : Red (op c a k M) V := by
  cases v with
  | visible e f => exact e.app f
  | pending e => exact (reachRow _ _ _ _).red.trans (.lam e)
theorem wOp (c : Data A) (a : T A) (k : Nat) (M : T A) :
    w (op c a k M) = op (lift c) (w a) k (w M) := by
  simp only [op,wApp,wF]
theorem dropW (m n : T A) (r : Red (w m) (w n)) : Red m n := by
  have t := r.map (fun h => h.subst (fun x => Par.refl (plug (lam (var none)) x)))
  simp only [w,cancel] at t
  exact t

/- One-sided reading. The same descent controls the binder-use test
   and the test for an unprotected variable inside an old entry. -/
inductive Has (c : Data A) (a X : T A) (k : Nat) : T A → Prop where
  | first {R : T A} : Has c a X k (item c a (k+1) X ·ₗ R)
  | later {R M : T A} :
      Has c a X k R → Has c a X k (item c a (k+1) M ·ₗ R)

variable {X Y S : T A} {z : A}
theorem onLeft (t : Travel c a k M R N S) (h : M = X ∨ Has c a X k R) :
    N = X ∨ Has c a X k S := by
  induction t with
  | refl => exact h
  | more _ ih =>
    apply ih
    right
    rcases h with rfl | d
    · exact .first
    · exact .later d

abbrev Test := {A : Type} → A → T A → Prop
structure Reads (P : Test) : Prop where
  down : ∀ {A : Type} {z : A} {b : T (Option A)}, P z (lam b) → P (some z) b
  weak : ∀ {A : Type} {z : A} {m : T A}, P (some z) (w m) → P z m
  lft : ∀ {A : Type} {z : A} {m n : T A}, P z (m ·ₗ n) → P z m
  front : ∀ {A : Type} {z : A} {c : Data A} {a v m : T A} {k},
      Red (fAt c a k) v → P z (v ·ₗ m) → P z m
  one : ∀ {A : Type} {z : A} {c : Data A} {a v m n : T A} {k},
      Red (op c a k n) v → P z (v ·ₗ m) → P z m
  zero : ∀ {A : Type} {z : A} {c : Data A} {a v m n r : T A} {k},
      Red (stage c a k n r) v → P z (v ·ₗ m) → P z m

def Find (P : Test) (z : A) (X Z : T A) : Prop :=
  ∃ N, Red X N ∧ P z N ∧ nodes N ≤ nodes Z
def ReadStage (P : Test) (z : A) (Z : T A) : Prop :=
  ∀ {c a k M R X}, (M = X ∨ Has c a X k R) →
    Red (stage c a k M R) Z → P z Z → Find @P z X Z
def ReadTail (P : Test) (z : A) (Z : T A) : Prop :=
  ∀ {c a k R X}, Has c a X k R → Red R Z → P z Z → Find @P z X Z
def BelowSize (P : Test) (d : Nat) : Prop :=
  ∀ {B : Type} {y : B} {U : T B}, nodes U < d → ReadStage @P y U ∧ ReadTail @P y U

variable {P : Test}
theorem grow (h : Find @P z X U) (l : nodes U < nodes Z) : Find @P z X Z := by
  obtain ⟨_,r,t,f⟩ := h
  exact ⟨_,r,t,Nat.le_trans f (Nat.le_of_lt l)⟩

theorem readAtOp (r : Reads @P) (ih : BelowSize @P (nodes (V ·ₗ U))) (v : View c a k X V)
    (t : P z V) : Find @P z X (V ·ₗ U) := by
  cases v with
  | visible f e => exact ⟨_,e,r.front f t,by simp only [nodes]; omega⟩
  | @pending b d =>
    rw [openRow] at d
    have l : nodes b < nodes (lam b ·ₗ U) := by simp only [nodes]; omega
    obtain ⟨_,e,h,g⟩ := (ih l).1 (.inr .first) d (r.down t)
    obtain ⟨_,u,rfl⟩ := unrename _ e
    rw [nodesRen] at g
    exact ⟨_,u,r.weak h,by omega⟩

theorem readStages (r : Reads @P) (ih : BelowSize @P (nodes Z)) : ReadStage @P z Z := by
  intro c a k M R X d e t
  obtain ⟨_,_,v,u,h,rfl,g,s⟩ := stageCases e
  rcases onLeft h d with rfl | b
  · exact readAtOp r ih g (r.lft t)
  · have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih l).2 b s (r.one (viewRed g) t)) l

theorem readTails (r : Reads @P) (ih : BelowSize @P (nodes Z)) : ReadTail @P z Z := by
  intro c a k R X d e t
  cases d with
  | first =>
    obtain ⟨v,u,rfl,h,_⟩ := nonempty e
    have l : nodes v < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih l).1 (.inl rfl) h (r.lft t)) l
  | later b =>
    obtain ⟨v,u,rfl,h,g⟩ := nonempty e
    have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih l).2 b g (r.zero h t)) l

theorem reading (r : Reads @P) {A : Type} (Z : T A) (z : A) :
    ReadStage @P z Z ∧ ReadTail @P z Z := by
  have ih : BelowSize @P (nodes Z) := by
    intro B y U h
    exact reading r U y
  exact ⟨readStages r ih,readTails r ih⟩
termination_by nodes Z

theorem varArg {x : A} (h : Red (var x ·ₗ m) Z) :
    ∃ n, Z = var x ·ₗ n ∧ Red m n := by
  obtain ⟨_,p,r⟩ := factor h
  cases p with
  | step j => cases j with | left j => cases j
  | refl =>
    cases r with
    | app e t => cases e; exact ⟨_,rfl,t⟩

/- The old pack and the trapping operator. -/
def zero : T A := lam (lam (var none))
def packet (m : T A) := lam (var none ·ₗ zero ·ₗ w m)
def J (c : Data A) (m : T A) := list c (packet m)
def diag (c : Data A) :=
  lam (lam (J (lift (lift c)) (var (some none) ·ₗ var (some none) ·ₗ var none)))
def trap (c : Data A) := diag c ·ₗ diag c
def tagged (c : Data A) (m : T A) := trap c ·ₗ m
def body (c : Data A) := J (lift c) (tagged (lift c) (var none))

theorem jSub (r : A → T B) (c : Data A) (m : T A) :
    sub r (J c m) = J (inst r c) (sub r m) := by
  simp only [J,listSub,packet,zero,sub,up,w,BohmSeed.shift]
theorem diagSub (r : A → T B) (c : Data A) :
    sub r (diag c) = diag (inst r c) := by
  simp only [diag,sub,jSub,instLift,up]
  rfl
theorem trapSub (r : A → T B) (c : Data A) :
    sub r (trap c) = trap (inst r c) := by rw [trap,sub,diagSub]; rfl
theorem wDiag (c : Data A) : w (diag c) = diag (lift c) := by
  rw [w,BohmSeed.renAsSub,diagSub,instSome]
theorem wTrap (c : Data A) : w (trap c) = trap (lift c) := by
  rw [w,BohmSeed.renAsSub,trapSub,instSome]
theorem wJ (c : Data A) (m : T A) : w (J c m) = J (lift c) (w m) := by
  rw [w,BohmSeed.renAsSub,jSub,instSome,←BohmSeed.renAsSub]; rfl
theorem unLift (c : Data A) (m : T A) : inst (plug m) (lift c) = c := by
  simp only [lift,inst,w,cancel]
theorem trapHead (c : Data A) : WeakHead.Head (trap c) (lam (body c)) := by
  unfold trap diag
  apply fire
  simp only [body,tagged,trap,sub,jSub,instLift,unLift,up,plug]
  rw [←wDiag]
  rfl
theorem tagHead (c : Data A) (m : T A) :
    WeakHead.Head (lam (body c) ·ₗ m) (J c (tagged c m)) := by
  apply fire
  simp only [body,tagged,sub,jSub,unLift,plug,trapSub]
theorem tagPath (c : Data A) (m : T A) :
    Path (tagged c m) (J c (tagged c m)) :=
  .step (.left (trapHead c)) (.step (tagHead c m) .refl)

def Zero (m : T A) := ∀ b, ¬ Red m (lam b)
theorem zeroBeta {m n : T A} (h : Zero m) (g : Beta m n) : Zero n := by
  intro b r
  obtain ⟨_,x,y⟩ := churchRosser.mp (g.trans r.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder y
  exact h _ x
theorem zeroVar (x : A) : Zero (var x) := by
  intro b r
  have t : Rigid (var x) := by intro _ f; cases f; rfl
  cases t.eq r
theorem zeroApp (g : Zero m) (n : T A) : Zero (m ·ₗ n) := by
  intro b r
  generalize e : m ·ₗ n = v at r
  generalize d : lam b = y at r
  induction r generalizing m n with
  | refl => cases e; cases d
  | step t _ ih =>
    cases e
    cases t with
    | root => exact g _ .refl
    | app j _ => exact ih (fun _ f => g _ (.step j f)) _ rfl d
theorem zeroRigid : Rigid (zero : T A) := by
  apply rigidLam
  apply rigidLam
  intro _ e; cases e; rfl

theorem zeroAppRed (v : Zero m) (h : Red (m ·ₗ n) Z) :
    ∃ p q, Z = p ·ₗ q ∧ Red m p ∧ Red n q := by
  generalize eq : m ·ₗ n = x at h
  induction h generalizing m n with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step g _ ih =>
    cases eq
    cases g with
    | root => exact (v _ .refl).elim
    | app l r =>
      obtain ⟨_,_,w,j,k⟩ := ih (fun _ t => v _ (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step r k⟩

theorem packetRed (h : Red (packet m) Z) :
    ∃ n, Z = packet n ∧ Red m n := by
  obtain ⟨_,rfl,u⟩ := Shorten.binder h
  obtain ⟨_,_,rfl,p,q⟩ := zeroAppRed (zeroApp (zeroVar _) _) u
  obtain ⟨_,rfl,f⟩ := varArg p
  cases zeroRigid.eq f
  obtain ⟨_,g,rfl⟩ := unrename _ q
  exact ⟨_,rfl,g⟩
abbrev Slot := T (Option Empty)
abbrev Template := Data (Option Empty)
def use (c : Template) (m : T A) := inst (fun _ => m) c
theorem instTwice (r : A → T B) (s : B → T C) (c : Data A) :
    inst s (inst r c) = inst (fun i => sub s (r i)) c := by
  simp only [inst,subSub]
theorem instId (c : Data A) : inst var c = c := by
  simp only [inst,subId]
theorem useSub (s : A → T B) (c : Template) (m : T A) :
    inst s (use c m) = use c (sub s m) := instTwice _ _ _
theorem liftUse (c : Template) (m : T A) :
    lift (use c m) = use c (w m) := by
  rw [←instSome,useSub,w,BohmSeed.renAsSub]
theorem useVar (c : Template) : use c (var (A := Option Empty) none) = c := by
  have t : (fun _ : Option Empty => var (A := Option Empty) none) = var := by
    funext i; cases i with | none => rfl | some a => nomatch a
  rw [use,t,instId]
def operator (c : Template) : Closed :=
  lam (lam (J (use c (var none)) (var (some none) ·ₗ var none)))
theorem betaW (h : Beta m n) : Beta (w m) (w n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  exact churchRosser.mpr ⟨_,u.map (fun p => p.rename some),v.map (fun p => p.rename some)⟩
theorem betaJ (c : Data A) (h : Beta m n) : Beta (J c m) (J c n) :=
  .lam (.app (.app .refl (.app .refl (betaW (.lam (.app .refl (betaW h)))))) .refl)
theorem betaLam {a b : T (Option A)} (h : Beta (lam a) (lam b)) : Beta a b := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  obtain ⟨_,rfl,i⟩ := Shorten.binder u
  obtain ⟨_,e,j⟩ := Shorten.binder v
  cases lam.inj e
  exact i.sound.trans j.sound.symm
theorem atFresh (m : Slot) : Beta (w (lam m) ·ₗ var none) m := by
  unfold w
  rw [ren]
  apply Beta.trans .root
  rw [subRen]
  have e : (fun i : Option Empty => plug (var (A := Option Empty) none) (Option.map some i)) = var := by
    funext i; cases i with | none => rfl | some a => nomatch a
  rw [e,subId]; exact .refl

theorem opStep (c : Template) (x : Closed) :
    Beta (operator c ·ₗ x) (lam (J c (w x ·ₗ var none))) := by
  apply Beta.trans .root
  simp only [sub,jSub,useSub,up,plug,useVar]
  exact .refl

/- A free variable guarding its own supplies. -/
inductive Headed (z : A) : T A → Prop where
  | here : Headed z (var z)
  | next {m n : T A} : Headed z m → Headed z (m ·ₗ n)
inductive Mask : {A : Type} → A → T A → Prop where
  | name {A : Type} {z i : A} : i ≠ z → Mask z (var i)
  | lam {A : Type} {z : A} {b : T (Option A)} : Mask (some z) b → Mask z (.lam b)
  | pair {A : Type} {z : A} {m n : T A} : Mask z m → Mask z n → Mask z (m ·ₗ n)
  | hide {A : Type} {z : A} {m n : T A} : Headed z m → Mask z (m ·ₗ n)

theorem never : ¬ Mask z (var z) := by
  intro u
  cases u with | name h => exact h rfl
theorem Headed.zero (h : Headed z m) : Zero m := by
  induction h with
  | here => exact zeroVar _
  | next _ h => exact zeroApp h _
theorem Headed.put {y : B} (h : Headed z m) {r : A → T B} (q : r z = var y) :
    Headed y (sub r m) := by
  induction h with
  | here => rw [sub,q]; exact .here
  | next _ h => exact .next h
theorem Headed.forward (h : Headed z m) (t : Par m n) : Headed z n := by
  induction h generalizing n with
  | here => cases t; exact .here
  | next h ih =>
    cases t with
    | app k _ => exact .next (ih k)
    | root _ _ => exact (h.zero _ .refl).elim
theorem maskRen (g : Mask z m) {r : A → B} {y : B} (b : r z = y)
    (u : ∀ i, r i = y → i = z) : Mask y (ren r m) := by
  induction g generalizing B with
  | name t => exact .name (fun e => t (u _ e))
  | lam _ ih =>
    apply Mask.lam
    apply ih (r:=Option.map r) (congrArg some b)
    intro i e
    cases i with
    | none => cases e
    | some i => exact congrArg some (u i (Option.some.inj e))
  | pair _ _ i j => exact .pair (i b u) (j b u)
  | @hide _ _ m n t =>
    apply Mask.hide
    rw [BohmSeed.renAsSub]
    exact t.put (congrArg var b)
theorem maskW (g : Mask z m) : Mask (some z) (w m) :=
  maskRen g rfl (fun _ e => Option.some.inj e)

theorem maskSub (g : Mask z m) {r : A → T B} {y : B}
    (b : r z = var y) (u : ∀ i, i ≠ z → Mask y (r i)) : Mask y (sub r m) := by
  induction g generalizing B with
  | name h => exact u _ h
  | lam _ ih =>
    apply Mask.lam
    apply ih (r:=up r) (by rw [up,b]; rfl)
    intro i e
    cases i with
    | none => exact .name (fun p => by cases p)
    | some i => exact maskW (u i (fun q => e (congrArg some q)))
  | pair _ _ i j => exact .pair (i b u) (j b u)
  | hide h => exact .hide (h.put b)
theorem maskAll (m : T A) {r : A → T B} {y : B} (u : ∀ i, Mask y (r i)) :
    Mask y (sub r m) := by
  induction m generalizing B with
  | var i => exact u i
  | app _ _ i j => exact .pair (i u) (j u)
  | lam _ i =>
    apply Mask.lam
    apply i
    intro x
    cases x with
    | none => exact .name (by intro e; cases e)
    | some j => exact maskW (u j)

def eye : T A := lam (var none)
theorem eyeMask : Mask z eye := .lam (.name (by intro e; cases e))
theorem plugOther {x : T A} {b : T (Option A)} (t : Mask (some z) b)
    (q : Mask z x) : Mask z (sub (plug x) b) := by
  apply maskSub (r:=plug x) (y:=z) t rfl
  intro i e
  cases i with
  | none => exact q
  | some i => exact .name (fun k => e (congrArg some k))
theorem maskDrop (h : Mask (some z) (w m)) : Mask z m := by
  have t := plugOther h eyeMask
  rw [w,cancel] at t; exact t
theorem maskPar (t : Par m n) (g : Mask z m) : Mask z n := by
  induction t with
  | var => exact g
  | lam _ ih => cases g with | lam u => exact .lam (ih u)
  | app u _ i j =>
    cases g with
    | pair a b => exact .pair (i a) (j b)
    | hide h => exact .hide (h.forward u)
  | root _ _ i j =>
    cases g with
    | pair a b =>
      cases a with | lam a => exact plugOther (i a) (j b)
    | hide h => cases h
theorem maskRed (t : Red m n) (g : Mask z m) : Mask z n := by
  induction t with
  | refl => exact g
  | step t _ i => exact i (maskPar t g)
#print axioms maskRed


def Cover {A : Type} (z : A) (m : T A) := Mask z m ∨ m = var z
theorem coDown {b : T (Option A)} (h : Cover z (lam b)) : Mask (some z) b := by
  rcases h with g|e
  · cases g with | lam t => exact t
  · cases e
theorem coLeft (h : Cover z (m ·ₗ n)) : Cover z m := by
  rcases h with g|e
  · cases g with
    | pair a _ => exact .inl a
    | hide t =>
      cases t with
      | here => exact .inr rfl
      | next x => exact .inl (.hide x)
  · cases e
theorem coRight (h : Cover z (m ·ₗ n)) (e : ¬ Headed z m) : Mask z n := by
  rcases h with g|d
  · cases g with
    | pair _ b => exact b
    | hide k => exact (e k).elim
  · cases d
theorem coDrop (h : Cover (some z) (w m)) : Cover z m := by
  rcases h with t|e
  · exact .inl (maskDrop t)
  · apply Or.inr
    have d := congrArg (sub (plug eye)) e
    simpa only [w,cancel,sub,plug] using d

theorem opZ {v : T A} (g : Red (op c a k m) v) : ¬ Headed z v := by
  intro t
  exact zeroBeta t.zero (g.sound.symm.trans (reachRow _ _ _ _).red.sound) _ .refl
theorem readMask : Reads @Cover where
  down := fun t => .inl (coDown t)
  weak := fun h => coDrop h
  lft := fun h => coLeft h
  front := by
    intro A z c a v m k t g
    apply Or.inl
    apply coRight g
    intro h
    exact zeroBeta h.zero (t.sound.symm.trans (reachF _ _ _).red.sound) _ .refl
  one := fun t g => .inl (coRight g (opZ t))
  zero := by
    intro A z c a v m n r k t g
    apply Or.inl
    apply coRight g
    obtain ⟨_,_,_,_,_,rfl,u,_⟩ := stageCases t
    intro x
    cases x with
    | next h => exact opZ (viewRed u) h
theorem ofPacket (h : Mask z (packet m)) : Mask z m := by
  apply maskDrop
  apply coRight (.inl (coDown (.inl h)))
  intro d
  cases d with | next e => cases e
theorem inside (h : Red (J c m) Z) (t : Mask z Z) :
    ∃ n, Red m n ∧ Mask z n ∧ nodes n < nodes Z := by
  obtain ⟨b,rfl,u⟩ := Shorten.binder h
  obtain ⟨_,e,g,l⟩ := (reading readMask b (some z)).1 (.inl rfl) u (.inl (coDown (.inl t)))
  obtain ⟨_,rfl,r⟩ := varArg e
  obtain ⟨_,d,rfl⟩ := unrename _ r
  obtain ⟨n,rfl,a⟩ := packetRed d
  refine ⟨_,a,ofPacket (maskDrop (coRight g (by intro j; cases j))),?_⟩
  simp only [nodes,nodesRen,packet,w] at l ⊢
  omega

theorem eitherTag (t : Red (tagged c m) Z) :
    (∃ x y, Z = x ·ₗ y ∧ Red m y ∧ ¬ Headed z x) ∨ Red (J c (tagged c m)) Z := by
  obtain ⟨_,p,r⟩ := factor t
  obtain ⟨_,q⟩ := count p
  rcases cut (.step (trapHead c) .refl) q with ⟨_,rfl,_,a⟩|⟨_,_,w⟩
  · cases r with
    | app e g =>
      refine .inl ⟨_,_,rfl,g,?_⟩
      intro h
      exact zeroBeta h.zero (e.red.sound.symm.trans a.red.sound) _ .refl
  · right
    have eq := (WeakHead.Head.root (x := m)).det (tagHead c m)
    rw [eq] at w
    exact (trRed w).trans r.red
theorem fromTag {Z : T A} (t : Red (tagged c m) Z) (h : Mask z Z) :
    ∃ n, Red m n ∧ Mask z n := by
  rcases eitherTag (z:=z) t with ⟨_,_,rfl,v,d⟩ | j
  · exact ⟨_,v,coRight (.inl h) d⟩
  · obtain ⟨_,a,b,u⟩ := inside j h
    exact fromTag a b
termination_by nodes Z
theorem fromBeta (t : Beta (tagged c m) n) (h : Mask z n) :
    ∃ r, Red m r ∧ Mask z r := by
  obtain ⟨_,a,b⟩ := churchRosser.mp t
  exact fromTag a (maskRed b h)
#print axioms inside
#print axioms fromBeta


def Get (m n : Slot) : Prop := ∃ g : Slot, Beta (sub (fun _ => m) g) n
theorem takePrint {a r : Slot} (b : Beta a r) (g : Mask none r)
    {m : Slot} (v : Get a m) : ∃ t, Beta m t ∧ Mask none t := by
  obtain ⟨d,h⟩ := v
  obtain ⟨q,u,y⟩ := churchRosser.mp b
  have t := maskRed y g
  have e : ∀ {s w : Slot}, Red s w → Red (sub (fun _ => s) d) (sub (fun _ => w) d) := by
    intro s w h
    induction h with
    | refl => exact .refl
    | step p _ k => exact .step ((Par.refl d).subst (fun _ => p)) k
  exact ⟨_,h.symm.trans (e u).sound,maskAll d (fun _ => t)⟩
theorem cannotGet {a r : Slot} (b : Beta a r) (g : Mask none r) :
    ¬ Get a (var none) := by
  intro v
  obtain ⟨_,h,e⟩ := takePrint b g v
  obtain ⟨_,t,u⟩ := churchRosser.mp h
  have l : Rigid (var (A:=Option Empty) none) := by intro _ p; cases p; rfl
  cases l.eq t
  exact never (maskRed u e)

def family (c : Template) : Closed :=
  lam (lam (tagged (inst (fun i => var (Option.map some i)) c) (var (some none) ·ₗ var none)))
def answer (c : Template) (u : Slot) := lam (tagged c u)
theorem familyStep (c : Template) (q : Closed) :
    Beta (family c ·ₗ q) (answer c (w q ·ₗ var none)) := by
  apply Beta.trans .root
  simp only [sub,answer,tagged,trapSub,instTwice]
  have k : (fun i : Option Empty => up (plug q) (Option.map some i)) = var := by
    funext i; cases i with | none => rfl | some a => nomatch a
  rw [k,instId]; exact .refl
theorem fixedAnswer (c : Template) (u : Slot) : Fixed (operator c) (answer c u) :=
  (opStep _ _).trans (.lam ((betaJ _ (atFresh _)).trans (tagPath _ _).red.sound.symm))
theorem familyFixed (c : Template) (q : Closed) : Fixed (operator c) (family c ·ₗ q) := by
  have t := familyStep c q
  exact (.trans (.app .refl t) ((fixedAnswer c _).trans t.symm) : Beta _ _)
theorem nonconstant {a r : Slot} (c : Template) (b : Beta a r) (h : Mask none r) :
    ¬ Beta (family (use c a) ·ₗ ident) (family (use c a) ·ₗ const ident) := by
  intro g
  have p := betaLam ((familyStep _ _).symm.trans (g.trans (familyStep _ _)))
  have j : Beta (tagged (use c a) (var none)) (tagged (use c a) eye) :=
    .trans (.app .refl (.symm (show Beta (w ident ·ₗ var none) (var none) from .root)))
      (p.trans (.app .refl (show Beta (w (const ident) ·ₗ var none) eye from .root)))
  have made : Get a (tagged (use c a) eye) := by
    refine ⟨tagged c eye,?_⟩
    rw [tagged,sub,trapSub]; exact .refl
  obtain ⟨_,t,y⟩ := takePrint b h made
  obtain ⟨_,k,l⟩ := fromBeta (j.trans t) y
  have d : Rigid (var (A:=Option Empty) none) := by intro _ p; cases p; rfl
  cases d.eq k
  exact never l
theorem many (c : Template) {a r : Slot} (b : Beta a r) (g : Mask none r) :
    Infinite (operator (use c a)) := by
  apply Classical.byContradiction
  intro k
  obtain ⟨v,p⟩ := Flexible.finite k
  have t (q : Closed) : Beta (family (use c a) ·ₗ v) (family (use c a) ·ₗ q) :=
    p _ q (familyFixed _ v) (familyFixed _ q)
  exact nonconstant c b g ((t _).symm.trans (t _))
#print axioms cannotGet
#print axioms many


/- A common definition for every repeated bound head. -/
variable {s t u v : Slot}
theorem replaceBeta {x y : Slot} (e : Beta x y) (d : Slot) :
    Beta (sub (fun _ => x) d) (sub (fun _ => y) d) := by
  obtain ⟨_,u,w⟩ := churchRosser.mp e
  have f : ∀ {p q : Slot}, Red p q → Red (sub (fun _ => p) d) (sub (fun _ => q) d) := by
    intro p q h
    induction h with
    | refl => exact .refl
    | step j _ k => exact .step ((Par.refl d).subst (fun _ => j)) k
  exact (f u).sound.trans (f w).sound.symm

theorem Get.thenGet (f : Get s t) (g : Get t u) : Get s u := by
  obtain ⟨a,x⟩ := f
  obtain ⟨b,y⟩ := g
  refine ⟨sub (fun _ => a) b,?_⟩
  rw [subSub]
  exact (replaceBeta x b).trans y
theorem via (h : Beta s t) : Get s t := ⟨var none,h⟩
theorem Get.paired (f : Get s t) (g : Get s u) : Get s (t ·ₗ u) := by
  obtain ⟨a,x⟩ := f
  obtain ⟨b,y⟩ := g
  exact ⟨a ·ₗ b,.app x y⟩

def duo (x y : T A) := lam (var none ·ₗ w x ·ₗ w y)
def fst : T A := lam (lam (var (some none)))
def snd : T A := lam (lam (var none))
def gather {A : Type} : Nat → T A → T A
  | 0,x => x
  | n+1,x => lam (gather n (duo (w x) (var none)))
def cmd (n : Nat) : T A := gather n eye

theorem duoSub (r : A → T B) (x y : T A) :
    sub r (duo x y) = duo (sub r x) (sub r y) := by
  simp only [duo,sub,up,w,BohmSeed.shift]
theorem gatherSub (r : A → T B) (n : Nat) (x : T A) :
    sub r (gather n x) = gather n (sub r x) := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    rw [gather,sub,ih,duoSub,show sub (up r) (w x) = w (sub r x) from BohmSeed.shift _ _]
    rfl
theorem getCmd (n : Nat) : Get s (cmd n) := by
  refine ⟨cmd n,?_⟩
  rw [cmd,gatherSub]; exact .refl
theorem duoStep (x y u : T A) :
    Beta (duo x y ·ₗ u) (u ·ₗ x ·ₗ y) := by
  apply Beta.trans .root
  simp only [sub,plug,w,cancel]
  exact .refl
theorem takeLeft : Get (duo s t) s := by
  refine ⟨var none ·ₗ fst,(duoStep s t fst).trans ?_⟩
  exact (Beta.app .root .refl).trans (constApply s t)
theorem takeRight : Get (duo s t) t := by
  refine ⟨var none ·ₗ snd,(duoStep s t snd).trans ?_⟩
  exact (Beta.app .root .refl).trans .root
theorem moreStep (i : Nat) (x y : T A) :
    Beta (gather (i+1) x ·ₗ y) (gather i (duo x y)) := by
  rw [gather]
  apply Beta.trans .root
  rw [gatherSub,duoSub,w,cancel]
  exact .refl
theorem back (i : Nat) (x : Slot) : Get (gather i x) x := by
  induction i generalizing x with
  | zero => exact via .refl
  | succ i ih =>
    have h : Get (gather (i+1) x) (gather i (duo x eye)) :=
      ⟨var none ·ₗ eye,moreStep i _ _⟩
    exact h.thenGet ((ih _).thenGet takeLeft)
theorem restore (i : Nat) (x : Slot) : Get x (gather i x) := by
  refine ⟨gather i (var none),?_⟩
  rw [gatherSub]; exact .refl
theorem branches {i : Nat} {x : Slot} (b : Beta s (gather (i+1) x)) :
    Get (s ·ₗ t) s ∧ Get (s ·ₗ t) t := by
  have h := (via ((b.app (Beta.refl (m:=t))).trans (moreStep i x t))).thenGet
    (back _ _)
  exact ⟨h.thenGet (takeLeft.thenGet ((restore _ _).thenGet (via b.symm))),
    h.thenGet takeRight⟩
#print axioms branches


def extent {A : Type} : T A → Nat
  | var _ => 0
  | app m n => extent m + extent n + 1
  | lam k => extent k
def SetUp (z : A) (N : Nat) (r : A → Slot) :=
  r z = var none ∧ ∀ x, x ≠ z → r x = cmd N
def readUnder (r : A → Slot) (N : Nat) := fun x => sub (plug (cmd N)) (up r x)
theorem SetUp.under {N : Nat} {r : A → Slot} (a : SetUp z N r) :
    SetUp (some z) N (readUnder r N) := by
  constructor
  · rw [readUnder,up,cancel,a.1]
  · intro x g
    cases x with
    | none => rfl
    | some x =>
      rw [readUnder,up,cancel]
      exact a.2 x (fun e => g (congrArg some e))
theorem getBody (r : A → Slot) (N : Nat) (b : T (Option A)) :
    Get (sub r (lam b)) (sub (readUnder r N) b) := by
  apply Get.thenGet (u := sub (readUnder r N) b)
    ((via (Beta.refl (m:=sub r (lam b)))).paired (getCmd N))
  apply via
  rw [sub]
  apply Beta.trans .root
  rw [subSub]
  exact .refl
theorem collected {N : Nat} {r : A → Slot} {x : A}
    (b : SetUp z N r) (d : x ≠ z) (m1 : Headed x m) (k : extent m ≤ N) :
    ∃ i v, N ≤ i + extent m ∧ Beta (sub r m) (gather i v) := by
  induction m1 with
  | here =>
    refine ⟨N,eye,Nat.le_refl _,?_⟩
    rw [sub,b.2 _ d]; exact .refl
  | @next m n _ ih =>
    rw [extent] at k ⊢
    obtain ⟨i,v,u,g⟩ := ih (by omega)
    cases i with
    | zero => omega
    | succ i =>
      exact ⟨i,_,by omega,(g.app .refl).trans (moreStep i _ (sub r n))⟩

/- Only the path in question needs a finite inspection.
   No normalization is required of protected side terms. -/
inductive Tree : {A : Type} → A → T A → Prop where
  | under {A : Type} {z : A} {b : T (Option A)} :
      Tree (some z) b → Tree z (lam b)
  | leaf {A : Type} {z : A} : Tree z (var z)
  | masked {A : Type} {z : A} {m : T A} : Mask z m → Tree z m
  | branch {A : Type} {x z : A} {m n : T A} :
      x ≠ z → Headed x m → Tree z m → Tree z n → Tree z (m ·ₗ n)

theorem path {N : Nat} {r : A → Slot} (f : Tree z m)
    (b : SetUp z N r) (g : extent m ≤ N) :
    Mask z m ∨ Get (sub r m) (var none) := by
  induction f with
  | under _ ih =>
    rcases ih b.under g with h|k
    · exact .inl (.lam h)
    · exact .inr ((getBody _ N _).thenGet k)
  | leaf =>
    rw [sub,b.1]
    exact .inr (via .refl)
  | masked t => exact .inl t
  | @branch A x z m n d e _ _ left1 right1 =>
    rw [extent] at g
    obtain ⟨i,v,a,c⟩ := collected b d e (by omega)
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨p,q⟩ := branches (t:=sub r n) c
      rcases left1 b (by omega) with u|u
      · rcases right1 b (by omega) with w|w
        · exact .inl (.pair u w)
        · exact .inr (q.thenGet w)
      · exact .inr (p.thenGet u)
theorem visible (h : Tree none s) :
    Mask none s ∨ Get s (var none) := by
  have t := path (N:=extent s) (r:=var) h ⟨rfl,by
    intro x e
    cases x with
    | none => exact (e rfl).elim
    | some a => nomatch a⟩ (Nat.le_refl _)
  rw [subId] at t
  exact t

inductive Normal : {A : Type} → T A → Prop where
  | name {A : Type} (x : A) : Normal (var x)
  | bind {A : Type} {b : T (Option A)} : Normal b → Normal (lam b)
  | use {A : Type} {x : A} {m n : T A} :
      Headed x m → Normal m → Normal n → Normal (m ·ₗ n)
theorem normalTree (h : Normal m) : Tree z m := by
  induction h with
  | name x =>
    by_cases e : x = z
    · subst x; exact .leaf
    · exact .masked (.name e)
  | bind _ ih => exact .under ih
  | @use A x m n t _ _ i j =>
    by_cases e : x = z
    · subst x; exact .masked (.hide t)
    · exact .branch e t i j
#print axioms collected
#print axioms visible
#print axioms normalTree


/- Converse from a finite exposed path, with no side restrictions
   on other branches, and with arbitrary changes of representation. -/
inductive OpenPath : {A : Type} → A → T A → Prop where
  | hit {A : Type} {z : A} : OpenPath z (var z)
  | view {A : Type} {z : A} {m n : T A} : Beta m n → OpenPath z n → OpenPath z m
  | lam {A : Type} {z : A} {b : T (Option A)} :
      OpenPath (some z) b → OpenPath z (.lam b)
  | arg {A : Type} {x z : A} {m n : T A} : x ≠ z → Headed x m →
      OpenPath z m → OpenPath z (m ·ₗ n)
  | right {A : Type} {x z : A} {m n : T A} : x ≠ z → Headed x m →
      OpenPath z n → OpenPath z (m ·ₗ n)

theorem subEq {r : A → T B} (b : Beta m n) : Beta (sub r m) (sub r n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp b
  exact churchRosser.mpr ⟨_,u.map (fun p => p.subst (fun x => Par.refl (r x))),
    v.map (fun p => p.subst (fun x => Par.refl (r x)))⟩
theorem capacity (p : OpenPath z m) :
    ∃ b : Nat, ∀ {N : Nat}, b ≤ N → ∀ {r : A → Slot}, SetUp z N r →
      Get (sub r m) (var none) := by
  induction p with
  | hit =>
    refine ⟨0,?_⟩
    intro N _ r h
    rw [sub,h.1]; exact via .refl
  | view d _ i =>
    obtain ⟨b,h⟩ := i
    exact ⟨b,fun {_} e {_} t => (via (subEq d)).thenGet (h e t)⟩
  | lam _ i =>
    obtain ⟨b,h⟩ := i
    exact ⟨b,fun {n} e {_} t => (getBody _ n _).thenGet (h e t.under)⟩
  | @arg A x z m n d e j i =>
    obtain ⟨b,h⟩ := i
    · refine ⟨extent m + b + 1,?_⟩
      intro N g r t
      obtain ⟨k,v,q,l⟩ := collected t d e (by omega)
      cases k with
      | zero => omega
      | succ k => exact (branches (t:=sub r n) l).1.thenGet (h (by omega) t)
  | @right A x z m n d e j i =>
    obtain ⟨b,h⟩ := i
    · refine ⟨extent m + b + 1,?_⟩
      intro N g r t
      obtain ⟨k,v,q,l⟩ := collected t d e (by omega)
      cases k with
      | zero => omega
      | succ k => exact (branches (t:=sub r n) l).2.thenGet (h (by omega) t)
theorem recover (p : OpenPath none s) : Get s (var none) := by
  obtain ⟨b,u⟩ := capacity p
  have t := u (Nat.le_refl _) (r:=var) ⟨rfl,by
    intro x e
    cases x with
    | none => exact (e rfl).elim
    | some a => nomatch a⟩
  rw [subId] at t
  exact t
#print axioms recover


def Agrees (d : Template) (a : Slot) :=
  ∀ (u v : Slot), Get a u → Get a v →
    Beta u (J (use d a) u) → Beta v (J (use d a) v) → Beta u v
def showAt (x : Closed) := w x ·ₗ var none
theorem displayFixed {d : Template} {x : Closed} (f : Fixed (operator d) x) :
    Beta x (lam (showAt x)) ∧ Beta (showAt x) (J d (showAt x)) := by
  have a := f.symm.trans (opStep _ _)
  have b : Beta (showAt x) (J d (showAt x)) :=
    ((betaW a).app .refl).trans (atFresh _)
  exact ⟨a.trans (.lam b.symm),b⟩
theorem allGet (f : Get s (var none)) (u : Slot) : Get s u := by
  apply f.thenGet
  refine ⟨u,?_⟩
  have e : (fun _ : Option Empty => var (A:=Option Empty) none) = var := by
    funext i; cases i with | none => rfl | some a => nomatch a
  rw [e,subId]; exact .refl
theorem only {c : Template} (a : Agrees c s) (f : Get s (var none)) :
    Unique (operator (use c s)) := by
  have g := pointFixed (operator (use c s))
  obtain ⟨b,t⟩ := displayFixed g
  refine ⟨_,g,?_⟩
  intro y h
  obtain ⟨p,q⟩ := displayFixed h
  exact p.trans ((Beta.lam (a _ _ (allGet f _) (allGet f _) q t)).trans b.symm)
theorem classify (c : Template) (b : Beta s t) (h : Tree none t) :
    (¬ Get s (var none) ∧ Infinite (operator (use c s))) ∨
    (Get s (var none) ∧ (Agrees c s → Unique (operator (use c s)))) := by
  rcases visible h with m|g
  · exact .inl ⟨cannotGet b m,many c b m⟩
  · have j := (via b).thenGet g
    exact .inr ⟨j,fun a => only a j⟩
theorem normal (c : Template) (b : Beta s t) (h : Normal t) (a : Agrees c s) :
    Unique (operator (use c s)) ∨ Infinite (operator (use c s)) := by
  rcases classify c b (normalTree h) with f|g
  · exact .inr f.2
  · exact .inl (g.2 a)

def eta : Slot := lam (var (some none) ·ₗ var none)
theorem testEta (c : Template) :
    (¬ Get eta (var none)) ∧ Infinite (operator (use c eta)) := by
  have h : Mask none eta := .lam (.hide .here)
  exact ⟨cannotGet .refl h,many c .refl h⟩
def testBox : Slot :=
  lam (var none ·ₗ (var none ·ₗ eye ·ₗ var (some none)) ·ₗ eye)
theorem testConflict : Get testBox (var none) := by
  apply recover
  exact .lam (.arg (by intro h; cases h) (.next .here)
    (.right (by intro h; cases h) .here
      (.right (by intro h; cases h) (.next .here) .hit)))
#print axioms only
#print axioms classify
#print axioms normal
#print axioms testEta
#print axioms testConflict
end FrontierResearch.Select


namespace FrontierResearch.Select
open T WeakHead Recurrence
open Stages (Trace count w)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {z : A} {s t u v : Slot}

/- Is an exact decoder ever possible without the exposed bare leaf?
   Run weak head evaluation before each delayed substitution. -/
inductive Store : Slot → Prop where
  | make {A : Type} {m : T A} {z : A} {r : A → Slot} :
      (¬ OpenPath z m) → r z = var none →
      (∀ i, i ≠ z → Store (r i)) → Store (sub r m)
inductive Stake (s : Slot) : Slot → Prop where
  | start : Stake s s
  | push {m n : Slot} : Stake s m → Store n → Stake s (m ·ₗ n)
theorem save (h : ¬ OpenPath none s) : Store s := by
  rw [←subId s]
  apply Store.make h rfl
  intro i e
  cases i with | none => exact (e rfl).elim | some b => nomatch b
theorem Stake.attach (u : Stake s t) (d : Stake t v) : Stake s v := by
  induction d with
  | start => exact u
  | push _ w k => exact .push k w
theorem Stake.split (h : Stake s v) :
    v = s ∨ ∃ u, Store u ∧ Stake (s ·ₗ u) v := by
  induction h with
  | start => exact .inl rfl
  | push _ t i =>
    right
    rcases i with rfl|⟨u,d,e⟩
    · exact ⟨_,t,.start⟩
    · exact ⟨u,d,.push e t⟩
theorem Stake.step (h : Stake s v) (d : WeakHead.Head s u) :
    ∃ n, WeakHead.Head v n ∧ Stake u n := by
  induction h with
  | start => exact ⟨_,d,.start⟩
  | push _ t i =>
    obtain ⟨_,q,e⟩ := i
    exact ⟨_,.left q,.push e t⟩

theorem neutral {A : Type} (a : T A) :
    (∃ n, WeakHead.Head a n) ∨ (∃ b, a = lam b) ∨ (∃ z, Headed z a) := by
  induction a with
  | var z => exact .inr (.inr ⟨_,.here⟩)
  | lam b _ => exact .inr (.inl ⟨_,rfl⟩)
  | app m n i _ =>
    rcases i with ⟨_,t⟩|⟨_,rfl⟩|⟨_,t⟩
    · exact .inl ⟨_,.left t⟩
    · exact .inl ⟨_,.root⟩
    · exact .inr (.inr ⟨_,.next t⟩)
theorem stepSub (r : A → Slot) (h : WeakHead.Head m n) :
    WeakHead.Head (sub r m) (sub r n) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ d => exact .left d
theorem opened {x : A} {r : A → Slot} (a : x ≠ z)
    (b : r z = var none) (d : ∀ i, i ≠ z → Store (r i)) (h : Headed x m)
    (q : ¬ OpenPath z m) : Stake (r x) (sub r m) := by
  induction h with
  | here => exact .start
  | next e i =>
    exact .push (i (fun g => q (.arg a e g)))
      (.make (fun g => q (.right a e g)) b d)

theorem noHead {A : Type} {z : A} {m n : T A}
    (h : Headed z m) (s : WeakHead.Head m n) : False := by
  induction h generalizing n with
  | here => cases s
  | next t i => cases s with
    | root => cases t
    | left q => exact i q
theorem sightless {z : A} {r : A → Slot} (b : r z = var none)
    (h : Headed z m) (q : ¬ OpenPath z m) {i : Nat}
    (k : Stake (sub r m) v) (p : Trace i v (var none)) : False := by
  have t : Headed none v ∧ v ≠ var none := by
    clear p
    have d := h.put b
    have e : sub r m ≠ var none := by
      cases h with
      | here => exact (q .hit).elim
      | next _ => intro j; cases j
    induction k with
    | start => exact ⟨d,e⟩
    | push _ _ l => exact ⟨.next l.1,by intro j; cases j⟩
  cases p with
  | refl => exact t.2 rfl
  | step a _ => exact noHead t.1 a


theorem bodyStore {r : A → Slot} {d : T (Option A)}
    (b : r z = var none) (g : ∀ i, i ≠ z → Store (r i)) (q : ¬ OpenPath z (.lam d))
    (h : Store t) : Store (sub (plug t) (sub (up r) d)) := by
  rw [subSub]
  apply Store.make (z:=some z) (fun u => q (.lam u))
  · rw [up,cancel,b]
  · intro j f
    cases j with
    | none => exact h
    | some j =>
      rw [up,cancel]
      exact g j (fun e => f (congrArg some e))

theorem lessStep {N : Nat}
    (i : ∀ n < N, ∀ {s v}, Store s → Stake s v → Trace n v (var none) → False)
    (k : Stake s v) (p : Trace N v (var none)) (e : WeakHead.Head s t) (d : Store t) :
    False := by
  obtain ⟨_,j,h⟩ := k.step e
  cases p with
  | refl => cases j
  | step a u =>
    cases a.det j
    exact i _ (Nat.lt_succ_self _) d h u
theorem noTake (N : Nat) (h : Store s) (k : Stake s v) (p : Trace N v (var none)) :
    False := by
  induction N using Nat.strongRecOn generalizing s v with
  | ind N ih =>
    induction h generalizing v with
    | @make A m z r notSeen same holds calls =>
      rcases neutral m with ⟨n,d⟩|⟨b,rfl⟩|⟨x,e⟩
      · exact lessStep ih k p (stepSub r d)
          (.make (fun g => notSeen (.view d.par.sound g)) same holds)
      · rcases k.split with rfl|⟨x,xt,sup⟩
        · rw [sub] at p
          cases p with | step a _ => cases a
        · rw [sub] at sup
          exact lessStep ih sup p .root (bodyStore same holds notSeen xt)
      · by_cases eq : x = z
        · subst x
          exact sightless same e notSeen k p
        · exact calls x eq ((opened eq same holds e notSeen).attach k) p
theorem noValue (h : Store s) (k : Stake s v) (r : Beta v (var none)) : False := by
  obtain ⟨_,a,b⟩ := churchRosser.mp r
  have x : Rigid (var (A:=Option Empty) none) := by intro _ f; cases f; rfl
  cases x.eq b
  obtain ⟨_,f,g⟩ := factor a
  obtain ⟨_,u⟩ := count f
  cases g
  exact noTake _ h k u
theorem bareIff : Get s (var none) ↔ OpenPath none s := by
  refine ⟨?_,recover⟩
  rintro ⟨g,f⟩
  apply Classical.byContradiction
  intro b
  have h : Mask none (w (lam g)) := by
    rw [w,BohmSeed.renAsSub]
    apply maskAll
    intro x; nomatch x
  have n : ¬ OpenPath none (w (lam g)) := fun e => cannotGet .refl h (recover e)
  apply noValue (save n) (.push .start (save b))
  rw [w,ren]
  apply Beta.trans .root
  rw [subRen]
  have e : (fun i : Option Empty => plug s (Option.map some i)) = fun _ => s := by
    funext x; cases x with | none => rfl | some a => nomatch a
  rw [e]; exact f
#print axioms noTake
#print axioms bareIff


inductive Visit : {A : Type} → A → T A → Prop where
  | hit {A : Type} {z : A} : Visit z (var z)
  | lam {A : Type} {z : A} {b : T (Option A)} : Visit (some z) b → Visit z (.lam b)
  | arg {A : Type} {x z : A} {m n : T A} : x ≠ z → Headed x m →
      Visit z m → Visit z (m ·ₗ n)
  | right {A : Type} {x z : A} {m n : T A} : x ≠ z → Headed x m →
      Visit z n → Visit z (m ·ₗ n)

theorem Visit.par (v : Visit z m) (p : Par m n) : Visit z n := by
  induction v with
  | hit => cases p; exact .hit
  | lam _ i => cases p with | lam d => exact .lam (i d)
  | arg t f _ i =>
    cases p with
    | app a _ => exact .arg t (f.forward a) (i a)
    | root _ _ => cases f
  | right t f _ i =>
    cases p with
    | app a b => exact .right t (f.forward a) (i b)
    | root _ _ => cases f
theorem Visit.red (v : Visit z m) (p : Red m n) : Visit z n := by
  induction p with
  | refl => exact v
  | step t _ i => exact i (v.par t)
theorem Headed.red {x : A} (h : Headed x m) (p : Red m n) : Headed x n := by
  induction p with
  | refl => exact h
  | step t _ i => exact i (h.forward t)
theorem ofVisit (t : Visit z m) : OpenPath z m := by
  induction t with
  | hit => exact .hit
  | lam _ i => exact .lam i
  | arg b e _ i => exact .arg b e i
  | right b e _ i => exact .right b e i
theorem visitIff : OpenPath z m ↔ ∃ n, Red m n ∧ Visit z n := by
  constructor
  · intro p
    induction p with
    | hit => exact ⟨_,.refl,.hit⟩
    | view r _ i =>
      obtain ⟨_,u,v⟩ := i
      obtain ⟨_,t,h⟩ := churchRosser.mp (r.trans u.sound)
      exact ⟨_,t,v.red h⟩
    | lam _ i =>
      obtain ⟨_,h,t⟩ := i
      exact ⟨_,.lam h,.lam t⟩
    | arg b e _ i =>
      obtain ⟨_,f,g⟩ := i
      exact ⟨_,.app f .refl,.arg b (e.red f) g⟩
    | right b e _ i =>
      obtain ⟨_,f,g⟩ := i
      exact ⟨_,.app .refl f,.right b e g⟩
  · rintro ⟨_,g,t⟩
    apply OpenPath.view g.sound
    exact ofVisit t

theorem decoder : Get s (var none) ↔ ∃ n, Red s n ∧ Visit none n := bareIff.trans visitIff
#print axioms decoder
end FrontierResearch.Select


```
