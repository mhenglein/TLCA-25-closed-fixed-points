# Diagonal.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Payload
import FrontierResearch.Directed.Delay
import FrontierResearch.Flexible

/- Can identifying a rigid key with the argument of a stream
   collapse a call rebuilding its key from that argument?
   Reuse Stream.lean and the last-tail test of Terminal.lean. -/
namespace FrontierResearch.Diagonal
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

def Quiet {A : Type} (z : A) : T A → Prop
  | var _ => True
  | lam b => Quiet (some z) b
  | m ·ₗ n => m ≠ var z ∧ Quiet z m ∧ Quiet z n

theorem quietRen {f : A → B} {y : B} (m : T A) (a : f z = y)
    (t : Quiet y (ren f m)) : Quiet z m := by
  induction m generalizing B with
  | var => trivial
  | app m n u v =>
    rw [ren,Quiet] at t
    refine ⟨?_,u a t.2.1,v a t.2.2⟩
    intro e
    rw [e,ren,a] at t
    exact t.1 rfl
  | lam b h =>
    rw [ren,Quiet] at t
    exact h (congrArg some a : Option.map f (some z) = some y) t
theorem quietReads : Reads @Quiet where
  down := fun h => h
  weak := fun h => quietRen _ rfl h
  lft := fun h => (show _ ∧ _ ∧ _ from h).2.1
  front := fun _ h => (show _ ∧ _ ∧ _ from h).2.2
  one := fun _ h => (show _ ∧ _ ∧ _ from h).2.2
  zero := fun _ h => (show _ ∧ _ ∧ _ from h).2.2

theorem notQuietList (h : Red (item c (var z) k (var z ·ₗ M)) Z) :
    ¬ Quiet z Z := by
  intro q
  obtain ⟨_,e,t,_⟩ := (reading quietReads Z z).1 (.inl rfl) h q
  obtain ⟨_,rfl,_⟩ := varArg e
  exact (show _ ∧ _ ∧ _ from t).1 rfl


theorem freshQuiet (m : T A) {f : A → B} {y : B} (h : ∀ i, f i ≠ y) :
    Quiet y (ren f m) := by
  induction m generalizing B with
  | var => trivial
  | app m n u v =>
    rw [ren,Quiet]
    refine ⟨?_,u h,v h⟩
    cases m with
    | var i => exact fun g => h i (var.inj g)
    | app => intro e; cases e
    | lam => intro e; cases e
  | lam b t =>
    rw [ren,Quiet]
    apply t
    intro i
    cases i with
    | none => intro e; cases e
    | some i => exact fun e => h i (Option.some.inj e)

def Old (m : T (Option A)) : Prop := ∃ n, m = w n
def EndQuiet (m : T (Option A)) : Prop := ∀ {n}, Red m n → Quiet none n

theorem oldRed {m n : T (Option A)} (h : Old m) (g : Red m n) : Old n := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,_,p⟩ := unrename _ g
  exact ⟨_,p⟩
theorem oldQuiet {m : T (Option A)} (h : Old m) : Quiet none m := by
  obtain ⟨_,rfl⟩ := h
  exact freshQuiet _ (fun i e => by cases e)
theorem oldOther {m : T (Option A)} (h : Old m) : m ≠ var none := by
  obtain ⟨n,rfl⟩ := h
  cases n <;> intro e <;> cases e
theorem oldFirst {m u : T (Option A)} (h : Old m) (g : EndQuiet u)
    (c : Data A) (a : T A) (k : Nat) :
    EndQuiet (item (lift c) (w a) (k+1) m ·ₗ u) := by
  intro n d
  obtain ⟨v,t,rfl,e,l⟩ := nonempty d
  obtain ⟨_,rfl⟩ := h
  rw [←wItem] at e
  have p := oldRed ⟨_,rfl⟩ e
  exact ⟨oldOther p,oldQuiet p,g l⟩

theorem travelQuiet {m n r s : T (Option A)}
    (t : Travel (lift c) (w a) k m r n s) (h : Old m) (g : EndQuiet r) :
    Old n ∧ EndQuiet s := by
  induction t with
  | refl => exact ⟨h,g⟩
  | more _ ih =>
    refine ih ⟨a ·ₗ entry c k,?_⟩ (oldFirst h g _ _ _)
    rw [wApp,wEntry]

theorem rowQuiet (c : Data A) (a : T A) (k : Nat) (M : T A) :
    EndQuiet (row c a k M) := by
  intro n d
  rw [openRow] at d
  obtain ⟨_,_,v,t,u,rfl,e,g⟩ := stageCases d
  have base : EndQuiet (var (A := Option A) none) := by
    intro w h
    have r : Rigid (var (A := Option A) none) := by intro _ f; cases f; rfl
    rw [r.eq h]; trivial
  have init : Old (w a ·ₗ entry (lift c) k) := by
    refine ⟨a ·ₗ entry c k,?_⟩
    rw [wApp,wEntry]
  obtain ⟨⟨_,rfl⟩,j⟩ := travelQuiet u init (oldFirst ⟨_,rfl⟩ base _ _ _)
  have f := viewRed e
  rw [←wOp] at f
  have b := oldRed ⟨_,rfl⟩ f
  exact ⟨oldOther b,oldQuiet b,j g⟩



/- The old pack and the trapping operator. -/
def zero : T A := lam (lam (var none))
def packet (m : T A) := lam (var none ·ₗ zero ·ₗ w m)
def J (c : Data A) (m : T A) := list c (packet m)
theorem jSub (r : A → T B) (c : Data A) (m : T A) :
    sub r (J c m) = J (inst r c) (sub r m) := by
  simp only [J,listSub,packet,zero,sub,up,w,BohmSeed.shift]
theorem wJ (c : Data A) (m : T A) : w (J c m) = J (lift c) (w m) := by
  rw [w,BohmSeed.renAsSub,jSub,instSome,←BohmSeed.renAsSub]; rfl
theorem unLift (c : Data A) (m : T A) : inst (plug m) (lift c) = c := by
  simp only [lift,inst,w,cancel]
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

/- Atoms plus actual generated programs. The predicate S may consist
   of arbitrary open terms in z. Made describes literal substitution
   of those sources in z-free syntax with optional extra locals. -/
abbrev Sources := Slot → Prop
def embed (z : A) (s : Slot) := sub (fun _ => var z) s
theorem embedZ (s : Slot) : embed none s = s := by
  have t : (fun _ : Option Empty => var (A := Option Empty) none) = var := by
    funext i; cases i with | none => rfl | some a => nomatch a
  rw [embed,t,subId]
theorem embedSub (s : Slot) {y : B} {r : A → T B} (h : r z = var y) :
    sub r (embed z s) = embed y s := by
  simp only [embed,subSub,sub,h]
theorem embedRen (s : Slot) (r : A → B) : ren r (embed z s) = embed (r z) s := by
  rw [BohmSeed.renAsSub]
  exact embedSub _ rfl

inductive Made (s : Sources) : {A : Type} → A → T A → Prop where
  | name {A : Type} {z i : A} : i ≠ z → Made s z (var i)
  | base {A : Type} {z : A} {r : Slot} : s r → Made s z (embed z r)
  | pair {A : Type} {z : A} {m n : T A} :
      Made s z m → Made s z n → Made s z (m ·ₗ n)
  | bind {A : Type} {z : A} {m : T (Option A)} :
      Made s (some z) m → Made s z (lam m)

variable {s : Sources}
theorem madeRen (d : Made s z m) {y : B} (r : A → B) (a : r z = y)
    (b : ∀ i, r i = y → i = z) : Made s y (ren r m) := by
  induction d generalizing B with
  | name e => exact .name (fun h => e (b _ h))
  | base h => rw [embedRen,a]; exact .base h
  | pair _ _ l g => exact .pair (l _ a b) (g _ a b)
  | bind _ t =>
    apply Made.bind
    apply t (Option.map r) (congrArg some a)
    intro i e
    cases i with
    | none => cases e
    | some i => exact congrArg some (b _ (Option.some.inj e))
theorem madeW (t : Made s z m) : Made s (some z) (w m) :=
  madeRen t some rfl (fun _ e => Option.some.inj e)

theorem madeSub (d : Made s z m) {y : B} (r : A → T B) (a : r z = var y)
    (b : ∀ i, i ≠ z → Made s y (r i)) : Made s y (sub r m) := by
  induction d generalizing B with
  | name e => exact b _ e
  | base h => rw [embedSub _ a]; exact .base h
  | pair _ _ l g => exact .pair (l _ a b) (g _ a b)
  | bind _ t =>
    apply Made.bind
    apply t (up r) (by rw [up,a]; rfl)
    intro i e
    cases i with
    | none => exact .name (by intro j; cases j)
    | some i => exact madeW (b _ (fun j => e (congrArg some j)))
theorem madeApply {b : T (Option A)} (t : Made s (some z) b) (g : Made s z n) :
    Made s z (sub (plug n) b) := by
  apply madeSub t (plug n) rfl
  intro i e
  cases i with
  | none => exact g
  | some i => exact .name (fun j => e (congrArg some j))
theorem madeClean (m : T A) {y : B} {r : A → B} (h : ∀ i, r i ≠ y) :
    Made s y (ren r m) := by
  induction m generalizing B with
  | var i => exact .name (h i)
  | app _ _ l k => exact .pair (l h) (k h)
  | lam _ t =>
    apply Made.bind
    apply t
    intro i
    cases i with
    | none => intro e; cases e
    | some i => exact fun e => h _ (Option.some.inj e)
theorem madeData (t : Made s z m) (e : Slot) : Made s z (sub (fun _ : Option Empty => m) e) := by
  generalize eq : (fun _ : Option Empty => m) = r
  have g : ∀ i, Made s z (r i) := by rw [←eq]; intro _; exact t
  clear eq t
  suffices v : ∀ {A B : Type} {y : B} (e : T A) (r : A → T B),
      (∀ i, Made s y (r i)) → Made s y (sub r e) by exact v _ _ g
  intro A B y e
  induction e generalizing B with
  | var => intro r a; exact a _
  | app _ _ l k => intro r a; exact .pair (l _ a) (k _ a)
  | lam _ f =>
    intro r a
    apply Made.bind
    apply f
    intro i
    cases i with
    | none => exact .name (by intro e; cases e)
    | some i => exact madeW (a _)

def Mark (s : Sources) (z : A) (m : T A) := ∃ p, Made s z p ∧ Red p m
theorem mark (t : Made s z m) : Mark s z m := ⟨_,t,.refl⟩
theorem markRed (t : Mark s z m) (h : Red m n) : Mark s z n := by
  obtain ⟨_,a,b⟩ := t
  exact ⟨_,a,b.trans h⟩
theorem markW (t : Mark s z m) : Mark s (some z) (w m) := by
  obtain ⟨_,a,b⟩ := t
  exact ⟨_,madeW a,b.map (fun h => h.rename some)⟩
theorem markDrop {m : T (Option A)} (t : Mark s (some z) m) (u : Made s z n) :
    Mark s z (sub (plug n) m) := by
  obtain ⟨_,a,b⟩ := t
  exact ⟨_,madeApply a u,b.map (fun h => h.subst (fun x => Par.refl (plug n x)))⟩
def I0 : T A := lam (var none)
theorem madeI : Made s z I0 := .bind (.name (by intro e; cases e))
theorem undo (t : Mark s (some z) (w m)) : Mark s z m := by
  have e := markDrop t madeI
  rw [w,cancel] at e
  exact e

def Live (m : T A) := ∃ b, Red m (lam b)
open Directed.Budget (Rounds Compare rectangle erase append pad binder inertApp
  innerApp innerLam compareIff)
variable {Bnd j : Nat}

def Funded (s : Sources) (z : A) (c : Data A) :=
  Made s z c.e ∧ Made s z c.s ∧ Made s z c.d ∧ Made s z c.t
theorem fundedW (g : Funded s z c) : Funded s (some z) (lift c) :=
  ⟨madeW g.1,madeW g.2.1,madeW g.2.2.1,madeW g.2.2.2⟩
theorem fundedInd (g : Funded s z c) (k : Nat) : Made s z (index c k) := by
  induction k with
  | zero => exact g.2.2.2
  | succ _ t => exact .pair g.2.1 t
theorem fundedEntry (g : Funded s z c) (m : Made s z a) (k : Nat) :
    Made s z (a ·ₗ entry c k) := .pair m (.pair g.1 (fundedInd g k))
theorem fundedTwice (g : Funded s z c) (m : Made s z a) (k : Nat) :
    Made s z (a ·ₗ twice c k) :=
  .pair m (.pair g.1 (.pair g.2.2.1 (fundedInd g k)))
theorem fundedUse (c : Template) (m : Made s z a) : Funded s z (use c a) :=
  ⟨madeData m _,madeData m _,madeData m _,madeData m _⟩
theorem madePacket (t : Made s z m) : Made s z (packet m) :=
  .bind (.pair (.pair (.name (by intro e; cases e))
    (.bind (.bind (.name (by intro e; cases e))))) (madeW t))

theorem listFire (c : Data A) (X n : T A) :
    WeakHead.Head (list c X ·ₗ n) (item c n 0 (n ·ₗ X)) := by
  apply fire
  simp only [item,stage,op,sub,fSub,gSub,unLift,plug,w,cancel]

def Prior (m : T A) := ∀ n, Live (m ·ₗ n)
theorem liveBeta (l : Live m) (t : Beta m n) : Live n := by
  obtain ⟨_,d⟩ := l
  obtain ⟨_,u,v⟩ := churchRosser.mp (t.symm.trans d.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder v
  exact ⟨_,u⟩
theorem noLiveZero (l : Live m) (g : Zero m) : False := by
  obtain ⟨_,e⟩ := l
  exact g _ e
theorem stageZero (c : Data A) (a : T A) (k : Nat) (M R : T A) :
    Zero (stage c a k M R) := fun _ h => noLam h

/- No common price. A cell exposing two binders is treated structurally
   at its very first head stop. -/
def Carrier (s : Sources) (z : A) (m : T A) :=
  ∃ (c : Data A), ∃ X, Funded s z c ∧ Made s z X ∧ Beta m (list c X)
def Bill (s : Sources) (z : A) (m : T A) :=
  ∃ (c : Data A), ∃ a k M, Funded s z c ∧ Made s z a ∧ Made s z M ∧
    Beta m (item c a k M)
def Dock (s : Sources) (z : A) (m : T A) :=
  Prior m ∧ ∀ {i b}, Trace i m (lam b) → Made s (some z) b
def Book (s : Sources) :=
  ∀ {A : Type} {z : A} {r : Slot}, s r → Carrier s z (embed z r) ∨ Dock s z (embed z r)
def Atom (s : Sources) (z : A) (m : T A) := Prior m ∨ Carrier s z m ∨ Bill s z m
theorem billZero (d : Bill s z m) : Zero m := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := d
  exact zeroBeta (stageZero _ _ _ _ _) g.symm
theorem advance (h : Prior m) (g : Red m n) : Prior n :=
  fun _ => liveBeta (h _) (g.sound.app .refl)
theorem atomRed (t : Atom s z m) (h : Red m n) : Atom s z n := by
  rcases t with p | ⟨_,_,a,b,u⟩ | ⟨_,_,_,_,a,b,d,f⟩
  · exact .inl (advance p h)
  · exact .inr (.inl ⟨_,_,a,b,h.sound.symm.trans u⟩)
  · exact .inr (.inr ⟨_,_,_,_,a,b,d,h.sound.symm.trans f⟩)
theorem zeroBill (t : Atom s z m) (g : Zero m) : Bill s z m := by
  rcases t with p | ⟨_,_,_,_,u⟩ | b
  · exact (noLiveZero (p I0) (zeroApp g _)).elim
  · exact (zeroBeta g u _ .refl).elim
  · exact b
theorem oneBill (t : Atom s z m) (l : Live m) (v : Zero (m ·ₗ n)) : Carrier s z m := by
  rcases t with p | a | b
  · exact (noLiveZero (p n) v).elim
  · exact a
  · exact (noLiveZero l (billZero b)).elim

inductive Surface (s : Sources) (z : A) : T A → Prop where
  | letter {i : A} : i ≠ z → Surface s z (var i)
  | funTerm {b : T (Option A)} : Made s (some z) b → Surface s z (lam b)
  | product {m n : T A} : Mark s z m → Mark s z n → Surface s z (m ·ₗ n)
  | ready {m : T A} : Carrier s z m → Surface s z m
  | sold {m : T A} : Bill s z m → Surface s z m
  | parked {m : T A} : Prior m → (∀ {b}, m = lam b → Made s (some z) b) → Surface s z m
theorem splitApp {m n Z : T A} {i : Nat} (t : Trace i (m ·ₗ n) Z) :
    (∃ u, Z = u ·ₗ n ∧ Red m u) ∨ ∃ b j k, j < i ∧ k < i ∧
      Trace j m (lam b) ∧ Trace k (sub (plug n) b) Z := by
  generalize e : m ·ₗ n = v at t
  induction t generalizing m with
  | refl => exact .inl ⟨_,e.symm,.refl⟩
  | step a h ih =>
    cases e
    cases a with
    | root => exact .inr ⟨_,0,_,by omega,by omega,.refl,h⟩
    | left d =>
      rcases ih rfl with ⟨_,rfl,u⟩ | ⟨b,j,k,f,g,l,r⟩
      · exact .inl ⟨_,rfl,.step d.par u⟩
      · exact .inr ⟨_,j+1,_,by omega,by omega,.step d l,r⟩


theorem surface (e : Book s) {m Z : T A} {i : Nat} (t : Made s z m)
    (r : Trace i m Z) : Surface s z Z := by
  cases t with
  | name h =>
    cases r with
    | refl => exact .letter h
    | step d => cases d
  | @base A z a h =>
    rcases e (z := z) h with ⟨_,_,p,u,v⟩ | ⟨w,f⟩
    · exact .ready ⟨_,_,p,u,(trRed r).sound.symm.trans v⟩
    · apply Surface.parked (advance w (trRed r))
      intro b g; subst Z; exact f r
  | bind d =>
    cases r with
    | refl => exact .funTerm d
    | step f => cases f
  | pair a b =>
    rcases splitApp r with ⟨_,rfl,d⟩ | ⟨w,j,k,f,g,l,h⟩
    · exact .product ⟨_,a,d⟩ (mark b)
    · have u := surface e a l
      cases u with
      | funTerm v => exact surface e (madeApply v b) h
      | parked _ u => exact surface e (madeApply (u rfl) b) h
      | sold d => exact (billZero d _ .refl).elim
      | ready d =>
        obtain ⟨c,X,v,y,p⟩ := d
        apply Surface.sold
        refine ⟨c,_,0,_,v,b,.pair b y,?_⟩
        exact (trRed h).sound.symm.trans ((Beta.root.symm.trans (p.app .refl)).trans
          (listFire _ _ _).par.sound)
termination_by i

inductive StructureAt (s : Sources) (z : A) : T A → Prop where
  | letter {i : A} : i ≠ z → StructureAt s z (var i)
  | funTerm {b : T (Option A)} : Mark s (some z) b → StructureAt s z (lam b)
  | product {m n : T A} : Mark s z m → Mark s z n → StructureAt s z (m ·ₗ n)

theorem inspect (e : Book s) (t : Mark s z m) : StructureAt s z m ∨ Atom s z m := by
  obtain ⟨_,g,h⟩ := t
  obtain ⟨_,p,r⟩ := WeakHead.factor h
  obtain ⟨_,u⟩ := count p
  cases surface e g u with
  | letter a => cases r; exact .inl (.letter a)
  | funTerm d => cases r with | lam e => exact .inl (.funTerm ⟨_,d,e⟩)
  | product a b =>
    cases r with | app f g => exact .inl (.product (markRed a f.red) (markRed b g))
  | ready t => exact .inr (atomRed (.inr (.inl t)) r.red)
  | sold t => exact .inr (atomRed (.inr (.inr t)) r.red)
  | parked t _ => exact .inr (atomRed (.inl t) r.red)
#print axioms inspect
def Thin (m : T A) :=
  Zero m ∧ ∀ ⦃u v⦄, Red m (u ·ₗ v) → Zero u
theorem thinVar (x : A) : Thin (var x) := by
  refine ⟨zeroVar x,?_⟩
  intro u v d
  have t : Rigid (var x) := by intro _ f; cases f; rfl
  cases t.eq d
theorem thinApp (l : Zero m) (n : T A) : Thin (m ·ₗ n) := by
  refine ⟨zeroApp l n,?_⟩
  intro u v d
  obtain ⟨_,h⟩ := Directed.Budget.count d
  obtain ⟨_,_,e,b,_⟩ := inertApp h (fun p => l _ p)
  cases (app.inj e).1
  exact zeroBeta l (erase b).sound
theorem thinRed (g : Thin m) (d : Red m n) : Thin n :=
  ⟨zeroBeta g.1 d.sound,fun ⦃_ _⦄ h => g.2 (d.trans h)⟩
theorem thinStage (l : Thin Z) (d : Red (stage c a k M R) Z) : False := by
  obtain ⟨_,_,_,_,_,rfl,v,_⟩ := stageCases d
  exact noLiveZero (liveBeta ⟨_,(reachRow _ _ _ _).red⟩ (viewRed v).sound) (l.2 .refl)

theorem thinAtom (l : Thin m) (t : Atom s z m) : False := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := zeroBill t l.1
  obtain ⟨_,u,v⟩ := churchRosser.mp g
  exact thinStage (thinRed l u) v
theorem thinStructure (e : Book s) (g : Thin m) (d : Mark s z m) :
    StructureAt s z m := (inspect e d).resolve_right (thinAtom g)
theorem pairThin (e : Book s) (g : Zero m) (d : Mark s z (m ·ₗ n)) :
    Mark s z m ∧ Mark s z n := by
  cases thinStructure e (thinApp g _) d with
  | product u v => exact ⟨u,v⟩
theorem noMark (e : Book s) (t : Mark s z (var z)) : False := by
  cases thinStructure e (thinVar z) t with
  | letter a => exact a rfl
def openAt (z : A) : Option A → A
  | none => z
  | some i => i
theorem zeroLam {b : T (Option A)} (g : Zero b) (z : A) :
    Zero (lam b ·ₗ var z) := by
  have t : Beta (lam b ·ₗ var z) (ren (openAt z) b) := by
    apply Beta.trans .root
    rw [BohmSeed.renAsSub]
    have h : plug (var z) = fun i => var (openAt z i) := by
      funext i; cases i <;> rfl
    rw [h]; exact .refl
  refine zeroBeta ?_ t.symm
  intro u d
  obtain ⟨p,h,a⟩ := unrename _ d
  cases p with
  | var | app => cases a
  | lam => exact g _ h

theorem thinLam {b : T (Option A)} (l : Thin b) (t : Atom s z (lam b)) : False := by
  obtain ⟨_,_,_,_,g⟩ := oneBill t ⟨_,.refl⟩ (zeroLam l.1 z)
  obtain ⟨_,u,v⟩ := churchRosser.mp g
  obtain ⟨_,rfl,i⟩ := Shorten.binder u
  obtain ⟨_,a,j⟩ := Shorten.binder v
  cases lam.inj a
  exact thinStage (thinRed l i) j
theorem peelLam {b : T (Option A)} (e : Book s) (l : Thin b)
    (t : Mark s z (lam b)) : Mark s (some z) b := by
  cases (inspect e t).resolve_right (thinLam l) with
  | funTerm u => exact u
theorem noOp (r : Red (op c a k M) m) (t : Atom s z m) : False := by
  have l := liveBeta ⟨_,(reachRow c a k M).red⟩ r.sound
  have g : Zero (m ·ₗ I0) := zeroBeta (stageZero c a k M I0) (r.sound.app .refl)
  obtain ⟨d,X,_,_,b⟩ := oneBill t l g
  have q := (reachRow c a k M).red.sound.symm.trans (r.sound.trans b)
  obtain ⟨_,p,u⟩ := churchRosser.mp q
  obtain ⟨_,rfl,v⟩ := Shorten.binder p
  obtain ⟨_,eq,i⟩ := Shorten.binder u
  cases lam.inj eq
  exact notQuietList i (rowQuiet _ _ _ _ v)
/- Cost within a stage and comparison to a second, possibly different
   stage. No restrictions on arity or solvability of any stored wrapper. -/
inductive ViewI (c : Data A) (a : T A) (k i : Nat) (M : T A) : T A → Prop where
  | visible {v N : T A} :
      Red (fAt c a k) v → Rounds i M N → ViewI c a k i M (v ·ₗ N)
  | pending {b : T (Option A)} :
      Rounds i (row c a k M) b → ViewI c a k i M (lam b)

theorem innerRed (h : Directed.Budget.Inner i m n) : Red m n := by
  induction h with
  | done => exact .refl
  | more d _ ih => exact .step d.par ih

theorem pricedStage (h : Rounds i (stage c a k M R) Z) :
    ∃ N U v t, Travel c a k M R N U ∧ Z = v ·ₗ t ∧ ViewI c a k i N v ∧ Rounds i U t := by
  obtain ⟨_,p,r⟩ := Directed.Budget.factor h
  obtain ⟨_,d⟩ := count p
  obtain ⟨_,_,t,u⟩ := stopped d
  rcases u with ⟨v,rfl,f⟩ | rfl
  · obtain ⟨_,_,rfl,l,g⟩ := innerApp r
    obtain ⟨_,_,rfl,j,a⟩ := innerApp l
    exact ⟨_,_,_,_,t,rfl,.visible (f.trans (innerRed j)) a,g⟩
  · obtain ⟨_,_,rfl,l,g⟩ := innerApp r
    obtain ⟨_,rfl,j⟩ := innerLam l
    exact ⟨_,_,_,_,t,rfl,.pending j,g⟩
theorem viewIRed (h : ViewI c a k i N V) : Red (op c a k N) V := by
  cases h with
  | visible f d => exact f.app (erase d)
  | pending t => exact (reachRow _ _ _ _).red.trans (.lam (erase t))
theorem priceItem (h : Rounds i (item c a (k+1) M ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Rounds i (item c a (k+1) M) v ∧ Rounds i R t :=
  inertApp h noLam
def Reach (s : Sources) (z : A) (i : Nat) (X : T A) :=
  ∃ t, Rounds i X t ∧ Mark s z t
theorem reachDrop (t : Reach s (some z) i (w X)) : Reach s z i X := by
  obtain ⟨_,h,u⟩ := t
  have e := Directed.Budget.map (sub (plug I0))
    (fun p => p.subst (fun x => Par.refl (plug I0 x))) h
  rw [w,cancel] at e
  exact ⟨_,e,markDrop u madeI⟩
theorem reachPad (t : Reach s z i X) (h : i ≤ j) : Reach s z j X := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,pad u h,v⟩


inductive Tail (s : Sources) (z : A) (c : Data A) (a : T A) (k : Nat) : T A → Prop where
  | nil : Tail s z c a k (gAt c a k)
  | name (x : A) : Tail s z c a k (var x)
  | cons {M R : T A} :
      Made s z M → Tail s z c a k R → Tail s z c a k (item c a (k+1) M ·ₗ R)

variable {e : Data A} {b : T A}
theorem moved (p : Funded s z c) (u : Made s z a) (t : Travel c a k M R N S)
    (h : Made s z M) (d : Tail s z c a k R) :
    Made s z N ∧ Tail s z c a k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (fundedEntry p u _) (.cons h d)

def JointStages (s : Sources) (i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k M R e b j N S X},
    Funded s z e → Made s z b → (M = X ∨ Has c a X k R) →
    Made s z N → Tail s z e b j S → Rounds i (stage c a k M R) Z →
    Red (stage e b j N S) Z → Reach s z i X
def JointTails (s : Sources) (i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k R e b j S X},
    Funded s z e → Made s z b → Has c a X k R → Tail s z e b j S →
    Rounds i R Z → Red S Z → Reach s z i X
def LessJoint (s : Sources) (i d : Nat) : Prop :=
  ∀ {B : Type} {y : B} {U : T B}, nodes U < d → JointStages s i y U ∧ JointTails s i y U

theorem opMatch (ih : LessJoint s i (nodes (V ·ₗ U))) (t : Funded s z e)
    (g : Made s z b) (d : Made s z N)
    (l : ViewI c a k i X V) (r : View e b j N V) : Reach s z i X := by
  generalize eq : V = v at r
  cases l with
  | @visible f m _ p =>
    cases r with
    | @visible _ _ _ q =>
      cases (app.inj eq).2
      exact ⟨_,p,_,d,q⟩
    | pending => cases eq
  | @pending h p =>
    cases r with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      rw [openRow] at p q
      have l : nodes h < nodes (lam h ·ₗ U) := by simp only [nodes]; omega
      exact reachDrop ((ih l).1 (fundedW t) (madeW g) (.inr .first)
        (fundedEntry (fundedW t) (madeW g) _) (.cons (madeW d) (.name _)) p q)

theorem jointStages (ih : LessJoint s i (nodes Z)) : JointStages s i z Z := by
  intro c a k M R e b j N S X t g h d q l r
  obtain ⟨_,_,v,u,f,rfl,j1,a1⟩ := pricedStage l
  obtain ⟨_,_,_,_,w,eq,j2,a2⟩ := stageCases r
  obtain ⟨rfl,rfl⟩ := app.inj eq
  obtain ⟨n,m⟩ := moved t g w d q
  rcases onLeft f h with rfl | y
  · exact opMatch ih t g n j1 j2
  · have l1 : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih l1).2 t g y m a1 a2

theorem rightItem (p : Funded s z e) (g : Made s z b)
    (l : Rounds i (item c a (k+1) M ·ₗ R) Z)
    (d : Tail s z e b j S) (r : Red S Z) :
    ∃ N U, Made s z N ∧ Tail s z e b j U ∧ Red (item e b (j+1) N ·ₗ U) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := priceItem l
  cases d with
  | name x =>
    have f : Rigid (var x) := by intro _ g; cases g; rfl
    cases f.eq r
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam ((erase h).trans f)).elim
    · exact ⟨_,_,fundedTwice p g _,.nil,later⟩

theorem matchItems (ih : LessJoint s i (nodes Z)) (t : Funded s z e) (p : Made s z b)
    (a1 : M = X ∨ Has c a X k R) (a2 : Tail s z e b j S)
    (l : Rounds i (item c a (k+1) M ·ₗ R) Z) (r : Red S Z) : Reach s z i X := by
  obtain ⟨_,_,g,q,u⟩ := rightItem t p l a2 r
  obtain ⟨v,w,rfl,d,h⟩ := priceItem l
  obtain ⟨_,_,e,f,b⟩ := nonempty u
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases a1 with rfl | y
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact (ih lt).1 t p (.inl rfl) g .nil d f
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact (ih lt).2 t p y q h b

theorem jointTails (ih : LessJoint s i (nodes Z)) : JointTails s i z Z := by
  intro c a k R e b j S X t p h d l r
  cases h with
  | first => exact matchItems ih t p (.inl rfl) d l r
  | later y => exact matchItems ih t p (.inr y) d l r

theorem joint (s : Sources) (i : Nat) {A : Type} (Z : T A) (z : A) :
    JointStages s i z Z ∧ JointTails s i z Z := by
  have ih : LessJoint s i (nodes Z) := by
    intro B y U h
    exact joint s i U y
  exact ⟨jointStages ih,jointTails ih⟩
termination_by nodes Z
#print axioms joint

def Get (s : Sources) (z : A) (m : T A) := ∃ i, Reach s z i m
theorem dropGet (g : Get s (some z) (w m)) : Get s z m := by
  obtain ⟨_,u⟩ := g
  exact ⟨_,reachDrop u⟩
theorem whole (d : M = X ∨ Has c a X k R) (h : Rounds i (stage c a k M R) Z)
    (t : Bill s z Z) : Get s z X := by
  obtain ⟨_,_,_,_,p,q,u,m⟩ := t
  obtain ⟨_,_,f,g⟩ := compareIff.mp m
  exact ⟨_,(joint s _ _ z).1 p q d u .nil (append h f) g⟩

def ReadOne (s : Sources) (i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k M R X}, (M = X ∨ Has c a X k R) →
    Rounds i (stage c a k M R) Z → Mark s z Z → Get s z X
def ReadMany (s : Sources) (i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k R X}, Has c a X k R → Rounds i R Z → Mark s z Z → Get s z X
def LessOne (s : Sources) (i d : Nat) : Prop :=
  ∀ {B : Type} {y : B} {U : T B}, nodes U < d → ReadOne s i y U ∧ ReadMany s i y U

theorem priceAtOp (r : Book s) (ih : LessOne s i (nodes (V ·ₗ U)))
    (v : ViewI c a k i X V) (t : Mark s z V) : Get s z X := by
  have g := (inspect r t).resolve_right (noOp (viewIRed v))
  cases v with
  | visible _ a =>
    cases g with
    | product _ q => exact ⟨_,_,a,q⟩
  | @pending b d =>
    rw [openRow] at d
    have l : nodes b < nodes (lam b ·ₗ U) := by simp only [nodes]; omega
    cases g with
    | funTerm q => exact dropGet ((ih l).1 (.inr .first) d q)

theorem oneStage (r : Book s) (ih : LessOne s i (nodes Z)) :
    ReadOne s i z Z := by
  intro c a k M R X d e t
  rcases inspect r t with g | h
  · obtain ⟨_,_,v,u,h,rfl,k1,w⟩ := pricedStage e
    cases g with
    | product a1 a2 =>
      rcases onLeft h d with rfl | b
      · exact priceAtOp r ih k1 a1
      · have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
        exact (ih l).2 b w a2
  · exact whole d e (zeroBill h (zeroBeta (stageZero _ _ _ _ _) (erase e).sound))

theorem oneTail (r : Book s) (ih : LessOne s i (nodes Z)) :
    ReadMany s i z Z := by
  intro c a k R X d e t
  cases d with
  | first =>
    obtain ⟨v,u,rfl,h,_⟩ := priceItem e
    have l : nodes v < nodes (v ·ₗ u) := by rw [nodes]; omega
    have g := pairThin r (zeroBeta (stageZero _ _ _ _ _) (erase h).sound) t
    exact (ih l).1 (.inl rfl) h g.1
  | later b =>
    obtain ⟨v,u,rfl,h,g⟩ := priceItem e
    have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    have w := pairThin r (zeroBeta (stageZero _ _ _ _ _) (erase h).sound) t
    exact (ih l).2 b g w.2

theorem singleCharge (r : Book s) (i : Nat) {A : Type} (Z : T A) (z : A) :
    ReadOne s i z Z ∧ ReadMany s i z Z := by
  have ih : LessOne s i (nodes Z) := by
    intro B y U h
    exact singleCharge r i U y
  exact ⟨oneStage r ih,oneTail r ih⟩
termination_by nodes Z

def display (c : Data A) (P : T (Option A)) :=
  lam (item (lift c) (var none) 0 P)
theorem charge {P : T (Option A)} (r : Book s)
    (h : Reach s z i (display c P)) : Get s (some z) P := by
  obtain ⟨_,u,t⟩ := h
  rcases inspect r t with g | a
  · obtain ⟨_,rfl,h⟩ := binder u
    cases g with | funTerm f => exact (singleCharge r i _ _).1 (.inl rfl) h f
  · have l := liveBeta ⟨_,(Red.refl : Red (display c P) _)⟩ (erase u).sound
    have w : Zero (display c P ·ₗ var z) := zeroLam (stageZero _ _ _ _ _) _
    obtain ⟨_,_,p,m,b⟩ := oneBill a l (zeroBeta w ((erase u).sound.app .refl))
    obtain ⟨_,_,f,g⟩ := compareIff.mp b
    obtain ⟨_,rfl,k⟩ := binder (append u f)
    obtain ⟨_,eq,j⟩ := Shorten.binder g
    cases lam.inj eq
    have d : Made s (some z) (var none) := .name (by intro e; cases e)
    exact ⟨_,(joint s _ _ _).1 (fundedW p) d (.inl rfl)
      (.pair d (madeW m)) .nil k j⟩
#print axioms charge
theorem reachApp (r : Book s) (g : Zero m)
    (d : Reach s z i (m ·ₗ n)) : Reach s z i n := by
  obtain ⟨_,p,t⟩ := d
  obtain ⟨_,_,rfl,l,u⟩ := inertApp p (fun e => g _ e)
  exact ⟨_,u,(pairThin r (zeroBeta g (erase l).sound) t).2⟩
theorem reachPack (r : Book s) (d : Reach s z i (packet m)) : Reach s z i m := by
  obtain ⟨_,p,t⟩ := d
  obtain ⟨_,rfl,u⟩ := binder p
  have g := zeroApp (zeroVar none) (zero : T (Option A))
  have b := peelLam r (thinRed (thinApp g _) (erase u)) t
  exact reachDrop (reachApp r g ⟨_,u,b⟩)
def Built (s : Sources) (z : A) (m : T A) := ∃ p, Made s z p ∧ Beta m p
theorem builtIff : Built s z m ↔ Get s z m := by
  constructor
  · rintro ⟨_,t,h⟩
    obtain ⟨_,u,b⟩ := churchRosser.mp h
    obtain ⟨_,p⟩ := Directed.Budget.count u
    exact ⟨_,_,p,_,t,b⟩
  · rintro ⟨_,_,p,_,t,b⟩
    exact ⟨_,t,(erase p).sound.trans b.sound.symm⟩
theorem reflectList (r : Book s) (h : Built s z (list c m)) : Built s z m := by
  obtain ⟨_,t⟩ := builtIff.mp h
  obtain ⟨_,g⟩ := charge (c := c) (P := var none ·ₗ w m) r t
  exact builtIff.mpr ⟨_,reachDrop (reachApp r (zeroVar _) g)⟩
theorem reflectJ (r : Book s) (h : Built s z (J c m)) : Built s z m := by
  obtain ⟨_,t⟩ := builtIff.mp (reflectList r h)
  exact builtIff.mpr ⟨_,reachPack r t⟩
theorem forbidden (r : Book s) (t : Built s z (var z)) : False := by
  obtain ⟨_,_,p,u⟩ := builtIff.mp t
  have v : Rigid (var z) := by intro _ f; cases f; rfl
  cases v.eq (erase p)
  exact noMark r u
def power (c : Data A) (m : T A) : Nat → T A
  | 0 => m
  | k+1 => J c (power c m k)
theorem noPower (r : Book s) (k : Nat) : ¬ Built s z (power c (var z) k) := by
  induction k with
  | zero => exact forbidden r
  | succ k h => exact fun m => h (reflectJ r m)
#print axioms reflectList
#print axioms reflectJ
theorem atG (h : Red (gAt c a k) Z) :
    (∃ v t, Z = v ·ₗ t ∧ Live v ∧ Red (G c a) v ∧ Red (index c k) t) ∨
    Red (item c a (k+1) (a ·ₗ twice c k) ·ₗ gAt c a k) Z := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  rcases cut (reachG c a) d with ⟨u,rfl,g,l⟩ | ⟨_,_,t⟩
  · cases r with
    | app j o =>
      exact .inl ⟨_,_,rfl,liveBeta ⟨_,l.red⟩ j.red.sound,(trRed g).trans j.red,o⟩
  · right
    have eq := (WeakHead.Head.root (x := index c k)).det (finalG c a k)
    rw [eq] at t
    exact (trRed t).trans r.red

inductive Ends (c : Data A) (a : T A) (k : Nat) (o : Option A) : T A → Prop where
  | start : (o = none) → Ends c a k o (gAt c a k)
  | name {x : A} : (o = some x) → Ends c a k o (var x)
  | step {M R : T A} : Ends c a k o R → Ends c a k o (item c a (k+1) M ·ₗ R)
variable {o : Option A}
theorem movedEnd (t : Travel c a k M R N S) (d : Ends c a k o R) : Ends c a k o S := by
  induction t with
  | refl => exact d
  | more _ ih => exact ih (.step d)

inductive StopAt (c : Data A) (a : T A) (k : Nat) (o : Option A) : T A → Prop where
  | bare {x : A} : o = some x → StopAt c a k o (var x)
  | program {v t : T A} : o = none → Live v → Red (G c a) v → Red (index c k) t →
      StopAt c a k o (v ·ₗ t)
  | cons {v t R : T A} :
      Zero v → Ends c a k o R → Red R t → StopAt c a k o (v ·ₗ t)
theorem suffix (d : Ends c a k o R) (h : Red R Z) : StopAt c a k o Z := by
  cases d with
  | start g =>
    rcases atG h with ⟨_,_,rfl,l,p,q⟩ | t
    · exact .program g l p q
    · obtain ⟨_,_,rfl,u,v⟩ := nonempty t
      exact .cons (zeroBeta (stageZero _ _ _ _ _) u.sound) (.start g) v
  | @name x g =>
    have f : Rigid (var x) := by intro _ f; cases f; rfl
    rw [f.eq h]
    exact .bare g
  | step g =>
    obtain ⟨_,_,rfl,u,v⟩ := nonempty h
    exact .cons (zeroBeta (stageZero _ _ _ _ _) u.sound) g v

def Aligned (c : Data A) (a : T A) (k : Nat) (e : Data A) (b : T A) (j : Nat) :=
  Beta (G c a) (G e b) ∧ Beta (index c k) (index e j)

theorem tailRead {Z R S : T A} (d : Ends c a k o R) (g : Ends e b j none S)
    (l : Red R Z) (r : Red S Z) : o = none ∧ Aligned c a k e b j := by
  have p := suffix d l
  have q := suffix g r
  cases p with
  | bare _ => cases q with | bare h => cases h
  | program f u p t =>
    cases q with
    | program _ _ m n => exact ⟨f,p.sound.trans m.sound.symm,t.sound.trans n.sound.symm⟩
    | cons h => exact (noLiveZero u h).elim
  | cons h d u =>
    cases q with
    | program _ f => exact (noLiveZero f h).elim
    | cons _ e v => exact tailRead d e u v
termination_by nodes Z
decreasing_by subst Z; rw [nodes]; omega

theorem stageRead (d : Ends c a k o R) (g : Ends e b j none S)
    (w1 : Beta (stage c a k M R) (stage e b j N S)) : o = none ∧ Aligned c a k e b j := by
  obtain ⟨_,u,v⟩ := churchRosser.mp w1
  obtain ⟨_,_,_,_,p,rfl,_,l⟩ := stageCases u
  obtain ⟨_,_,_,_,q,eq,_,r⟩ := stageCases v
  cases (app.inj eq).2
  exact tailRead (movedEnd p d) (movedEnd q g) l r

theorem itemRead (h : Beta (item c a k M) (item e b j N)) :
    Aligned c a k e b j := (stageRead (.start rfl) (.start rfl) h).2
#print axioms itemRead
#print axioms stageRead

/- An algebraic inverse test for the *state* and the old entry
   separately. The left printer need satisfy no generation test. -/
theorem moveBuilt (g : Beta m n) (t : Built s z n) : Built s z m := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,u,g.trans v⟩
theorem builtMark (g : Mark s z m) : Built s z m :=
  builtIff.mpr ⟨0,_,.done,g⟩
theorem markBuilt (g : Built s z m) : ∃ t, Red m t ∧ Mark s z t := by
  obtain ⟨_,_,p,u⟩ := builtIff.mp g
  exact ⟨_,erase p,u⟩
theorem builtWeak (g : Built s (some z) (w m)) : Built s z m := by
  obtain ⟨_,_,p,u⟩ := builtIff.mp g
  exact builtIff.mpr ⟨_,reachDrop ⟨_,p,u⟩⟩
theorem builtBind {a : T (Option A)} (g : Built s z (lam a)) : Built s (some z) a := by
  obtain ⟨_,p,t⟩ := g
  have r : Beta (w (lam a) ·ₗ var none) a := by
    unfold w
    rw [ren]
    apply Beta.trans .root
    rw [subRen]
    have e : (fun i : Option A => plug (var (A := Option A) none) (Option.map some i)) = var := by
      funext i; cases i <;> rfl
    rw [e,subId]; exact .refl
  exact ⟨_,.pair (madeW p) (.name (by intro h; cases h)),r.symm.trans ((betaW t).app .refl)⟩
theorem builtArg (r : Book s) (g : Zero m) (t : Built s z (m ·ₗ n)) : Built s z n := by
  obtain ⟨_,p⟩ := builtIff.mp t
  exact builtIff.mpr ⟨_,reachApp r g p⟩
theorem builtPack (r : Book s) (t : Built s z (packet m)) : Built s z m := by
  obtain ⟨_,p⟩ := builtIff.mp t
  exact builtIff.mpr ⟨_,reachPack r p⟩
theorem tailGet {Z R : T A} (r : Book s) (d : Ends c a k none R) (h : Red R Z) (t : Mark s z Z) :
    Built s z (index c k) := by
  cases suffix d h with
  | bare u => cases u
  | cons g p u => exact tailGet r p u (pairThin r g t).2
  | @program v x _ _ f u =>
    have step : Red (gAt c a k)
        (item c a (k+1) (a ·ₗ twice c k) ·ₗ gAt c a k) :=
      ((reachG _ _).red.app .refl).trans (.step (finalG _ _ _).par .refl)
    have l := zeroBeta (zeroApp (stageZero _ _ _ _ _) _) (step.sound.symm.trans (f.app u).sound)
    rcases inspect r t with g | a1
    · cases g with | product _ q => exact moveBuilt u.sound (builtMark q)
    · obtain ⟨_,_,_,_,_,_,_,w⟩ := zeroBill a1 l
      obtain ⟨_,i,j⟩ := churchRosser.mp ((step.sound.symm.trans (f.app u).sound).trans w)
      exact (thinStage (thinRed (thinApp (stageZero _ _ _ _ _) _) i) j).elim
termination_by nodes Z
decreasing_by subst Z; rw [nodes]; omega
theorem itemGet (r : Book s) (t : Built s z (item c a k M)) : Built s z (index c k) := by
  obtain ⟨_,u,v⟩ := markBuilt t
  rcases inspect r v with p | h
  · obtain ⟨_,_,_,_,f,rfl,_,j⟩ := stageCases u
    cases p with | product _ q => exact tailGet r (movedEnd f (.start rfl)) j q
  · obtain ⟨_,_,_,_,b,_,_,w⟩ := zeroBill h (zeroBeta (stageZero _ _ _ _ _) u.sound)
    exact moveBuilt (itemRead (u.sound.trans w)).2 (builtMark (mark (fundedInd b _)))
theorem reflectState (r : Book s) (t : Built s z (list c m)) : Built s z c.t :=
  builtWeak (itemGet r (builtBind t))
#print axioms reflectState


/- A rigid key. Its head and the head of its operator are both zeros.
   This prevents a key from spanning an item or a split. -/
def half : T A := lam (var none ·ₗ var none)
def loop : T A := half ·ₗ half
def guard : T A := loop ·ₗ I0
def key (x : T A) := guard ·ₗ x
theorem rigid0 (z : A) : Rigid (var z) := by intro n t; cases t; rfl
theorem rigidI : Rigid (I0 : T A) := rigidLam (rigid0 _)
theorem rigidHalf : Rigid (half : T A) := rigidLam (rigidSpine _ 1)
theorem rigidLoop : Rigid (loop : T A) := by
  intro n t
  cases t with
  | app a b => cases rigidHalf a; cases rigidHalf b; rfl
  | root a b => cases rigidHalf b; cases rigidSpine _ 1 a; rfl
theorem rigidGuard : Rigid (guard : T A) := by
  intro n t; cases t with
  | app a b => cases rigidLoop a; cases rigidI b; rfl
theorem rigidKey (t : Rigid m) : Rigid (key m) := by
  intro n g; cases g with
  | app a b => cases rigidGuard a; cases t b; rfl
theorem zeroLoop : Zero (loop : T A) := by
  intro b g; cases rigidLoop.eq g
theorem zeroGuard : Zero (guard : T A) := zeroApp zeroLoop _
theorem zeroKey (m : T A) : Zero (key m) := zeroApp zeroGuard _
theorem noKey (r : Book s) : ¬ Built s z (key (var z)) :=
  fun h => forbidden r (builtArg r zeroGuard h)
theorem keySub (r : A → T B) (m : T A) : sub r (key m) = key (sub r m) := rfl
theorem keyRen (r : A → B) (m : T A) : ren r (key m) = key (ren r m) := rfl
theorem packRen (r : A → B) (m : T A) : ren r (packet m) = packet (ren r m) := by
  simp only [packet,zero,ren,w,renRen]
  rfl
theorem packSub (r : A → T B) (m : T A) : sub r (packet m) = packet (sub r m) := by
  simp only [packet,zero,sub,up,w,BohmSeed.shift]
theorem packRed {m n : T A} (t : Red (packet m) n) :
    ∃ r, n = packet r ∧ Red m r := by
  obtain ⟨_,rfl,u⟩ := Shorten.binder t
  obtain ⟨_,l⟩ := Directed.Budget.count u
  obtain ⟨_,_,rfl,p,q⟩ := inertApp l (fun e => zeroApp (zeroVar _) _ _ e)
  have f : Rigid (var (A := Option A) none ·ₗ zero) := by
    intro _ h
    cases h with
    | app a b => cases a; cases rigidLam (rigidLam (rigid0 _)) b; rfl
  cases f.eq (erase p)
  obtain ⟨_,h,rfl⟩ := unrename _ (erase q)
  exact ⟨_,rfl,h⟩

/- Independent choices when the key is copied. -/
inductive Tint : {A : Type} → A → T A → T A → Prop where
  | name {A : Type} {z i : A} : Tint z (var i) (var i)
  | joins {A : Type} {z : A} {m n p q : T A} :
      Tint z m n → Tint z p q → Tint z (m ·ₗ p) (n ·ₗ q)
  | binds {A : Type} {z : A} {m n : T (Option A)} :
      Tint (some z) m n → Tint z (lam m) (lam n)
  | change {A : Type} {z : A} : Tint z (key (var z)) (key I0)
theorem tintId (z : A) (m : T A) : Tint z m m := by
  induction m with
  | var => exact .name
  | lam _ d => exact .binds (d _)
  | app _ _ a b => exact .joins (a _) (b _)
theorem tintRen (t : Tint z m n) {y : B} (r : A → B) (a : r z = y) :
    Tint y (ren r m) (ren r n) := by
  induction t generalizing B with
  | name => exact .name
  | joins _ _ l g => exact .joins (l _ a) (g _ a)
  | binds _ p => exact .binds (p (Option.map r) (congrArg some a))
  | change => subst y; exact .change
theorem tintW (t : Tint z m n) : Tint (some z) (w m) (w n) :=
  tintRen t some rfl
theorem tintSub (t : Tint z m n) {y : B} {r q : A → T B} (a : r z = var y)
    (b : ∀ j, Tint y (r j) (q j)) : Tint y (sub r m) (sub q n) := by
  induction t generalizing B with
  | name => exact b _
  | joins _ _ l g => exact .joins (l a b) (g a b)
  | binds _ d =>
    apply Tint.binds
    apply d (by rw [up,a]; rfl)
    intro i; cases i with
    | none => exact .name
    | some j => exact tintW (b j)
  | change =>
    rw [keySub,sub,a]
    exact .change
theorem tintSupply {a b : T (Option A)} (h : Tint (some z) a b) (t : Tint z m n) :
    Tint z (sub (plug m) a) (sub (plug n) b) := by
  apply tintSub (r := plug m) h rfl
  intro i; cases i with
  | none => exact t
  | some _ => exact .name
theorem tintPar (t : Tint z m n) (h : Par m p) : ∃ q, Par n q ∧ Tint z p q := by
  induction t with
  | name => cases h; exact ⟨_,.var _,.name⟩
  | binds _ d =>
    cases h with
    | lam a =>
      obtain ⟨_,l,g⟩ := d a
      exact ⟨_,.lam l,.binds g⟩
  | change => cases rigidKey (rigid0 _) h; exact ⟨_,.refl _,.change⟩
  | joins a _ l g =>
    cases h with
    | app i j =>
      obtain ⟨_,r,q⟩ := l i
      obtain ⟨_,u,v⟩ := g j
      exact ⟨_,.app r u,.joins q v⟩
    | root i j =>
      cases a with
      | binds b =>
        obtain ⟨_,r,q⟩ := l (.lam i)
        obtain ⟨_,u,v⟩ := g j
        cases q with | binds q =>
          cases r with | lam r => exact ⟨_,.root r u,tintSupply q v⟩
theorem tintRed (t : Tint z m n) (h : Red m p) : ∃ q, Red n q ∧ Tint z p q := by
  induction h generalizing n with
  | refl => exact ⟨_,.refl,t⟩
  | step a _ d =>
    obtain ⟨_,r,g⟩ := tintPar t a
    obtain ⟨_,b,v⟩ := d g
    exact ⟨_,.step r b,v⟩
#print axioms tintRed


/- The letter x on the left stands for the entire old wrapper on
   the right, with y the original head and the rest of the payload
   containing at most z. All later binders are independent of it. -/
def filled (z y : A) (u : Slot) := var y ·ₗ packet (embed z u)
theorem filledRen (z y : A) (u : Slot) (r : A → B) :
    ren r (filled z y u) = filled (r z) (r y) u := by
  simp only [filled,ren,packRen,embedRen]
theorem filledSub {y : A} (u : Slot) {z' y' : B} {r : A → T B}
    (j : r z = var z') (h : r y = var y') : sub r (filled z y u) = filled z' y' u := by
  simp only [filled,sub,h,packSub,embedSub _ j]
theorem filledRed {y : A} {u : Slot} (h : Red (filled z y u) m) :
    ∃ v, m = filled z y v ∧ Red u v := by
  obtain ⟨_,rfl,i⟩ := varArg h
  obtain ⟨_,rfl,g⟩ := packRed i
  have t (v : Slot) : embed z v = ren (fun _ => z) v := by
    rw [BohmSeed.renAsSub]; rfl
  rw [t] at g
  obtain ⟨v,q,rfl⟩ := unrename _ g
  exact ⟨v,by rw [filled,t],q⟩

inductive Link (p : Sources) (f : Prop) :
    {A : Type} → A → A → A → T A → T A → Prop where
  | name {A : Type} {z y x i : A} :
      i ≠ x → Link p f z y x (var i) (var i)
  | joins {A : Type} {z y x : A} {m n t q : T A} :
      Link p f z y x m n → Link p f z y x t q → Link p f z y x (m ·ₗ t) (n ·ₗ q)
  | binds {A : Type} {z y x : A} {m n : T (Option A)} :
      Link p f (some z) (some y) (some x) m n → Link p f z y x (lam m) (lam n)
  | change {A : Type} {z y x : A} :
      f → Link p f z y x (key (var z)) (key I0)
  | hit {A : Type} {z y x : A} {u : Slot} :
      p u → Link p f z y x (var x) (filled z y u)

variable {D : Sources} {f : Prop} {x y : A}
def Stable (p : Sources) := ∀ ⦃u v⦄, p u → Red u v → p v
theorem linkRen (t : Link D f z y x m n)
    (r : A → B) (a : ∀ j, r j = r x → j = x) :
    Link D f (r z) (r y) (r x) (ren r m) (ren r n) := by
  induction t generalizing B with
  | name h => exact .name (fun e => h (a _ e))
  | joins _ _ l g => exact .joins (l _ a) (g _ a)
  | binds _ p =>
    apply Link.binds
    apply p (Option.map r)
    intro i e; cases i with
    | none => cases e
    | some j => exact congrArg some (a j (Option.some.inj e))
  | change g => exact .change g
  | hit h => rw [filledRen]; exact .hit h
theorem linkW (t : Link D f z y x m n) :
    Link D f (some z) (some y) (some x) (w m) (w n) :=
  linkRen t some (fun _ e => Option.some.inj e)
theorem linkSub (t : Link D f z y x m n) {z' y' x' : B} {r q : A → T B}
    (a : r z = var z') (b : r x = var x') (l : q z = var z') (k : q y = var y')
    (g : ∀ j, j ≠ x → Link D f z' y' x' (r j) (q j)) :
    Link D f z' y' x' (sub r m) (sub q n) := by
  induction t generalizing B with
  | name h => exact g _ h
  | joins _ _ i j => exact .joins (i a b l k g) (j a b l k g)
  | binds _ i =>
    apply Link.binds
    apply i (by rw [up,a]; rfl) (by rw [up,b]; rfl) (by rw [up,l]; rfl) (by rw [up,k]; rfl)
    intro j e
    cases j with
    | none => exact .name (by intro d; cases d)
    | some j => exact linkW (g _ (fun h => e (congrArg some h)))
  | change h =>
    rw [keySub,sub,a]
    exact .change h
  | hit h => rw [sub,b,filledSub _ l k]; exact .hit h
theorem linkSupply {a b : T (Option A)} (h : Link D f (some z) (some y) (some x) a b)
    (t : Link D f z y x m n) :
    Link D f z y x (sub (plug m) a) (sub (plug n) b) := by
  apply linkSub (r := plug m) (q := plug n) h rfl rfl rfl rfl
  intro i e
  cases i with
  | none => exact t
  | some _ => exact .name (fun h => e (congrArg some h))

theorem backPar (d : Stable D) (t : Link D f z y x m n) (h : Par n p) :
    ∃ q, Par m q ∧ Link D f z y x q p := by
  induction t with
  | name u => cases h; exact ⟨_,.var _,.name u⟩
  | binds _ l =>
    cases h with | lam i =>
      obtain ⟨_,r,g⟩ := l i
      exact ⟨_,.lam r,.binds g⟩
  | change u => cases rigidKey rigidI h; exact ⟨_,.refl _,.change u⟩
  | hit u =>
    obtain ⟨_,rfl,l⟩ := filledRed (.step h .refl)
    exact ⟨_,.refl _,.hit (d u l)⟩
  | joins v _ l g =>
    cases h with
    | app i j =>
      obtain ⟨_,a,b⟩ := l i
      obtain ⟨_,r,t⟩ := g j
      exact ⟨_,.app a r,.joins b t⟩
    | root i j =>
      cases v with
      | binds b =>
        obtain ⟨_,u,f⟩ := l (.lam i)
        obtain ⟨_,r,t⟩ := g j
        cases u with | lam p =>
          cases f with | binds h => exact ⟨_,.root p r,linkSupply h t⟩
theorem backRed (d : Stable D) (t : Link D f z y x m n) (h : Red n p) :
    ∃ q, Red m q ∧ Link D f z y x q p := by
  induction h generalizing m with
  | refl => exact ⟨_,.refl,t⟩
  | step a _ b =>
    obtain ⟨_,r,g⟩ := backPar d t a
    obtain ⟨_,u,f⟩ := b g
    exact ⟨_,.step r u,f⟩
theorem forthPar (t : Link D f z y x m n) (h : Par m p) :
    ∃ q, Par n q ∧ Link D f z y x p q := by
  induction t with
  | name u => cases h; exact ⟨_,.var _,.name u⟩
  | binds _ l =>
    cases h with | lam i =>
      obtain ⟨_,r,g⟩ := l i
      exact ⟨_,.lam r,.binds g⟩
  | change u => cases rigidKey (rigid0 _) h; exact ⟨_,.refl _,.change u⟩
  | hit u => cases h; exact ⟨_,.refl _,.hit u⟩
  | joins v _ l g =>
    cases h with
    | app i j =>
      obtain ⟨_,a,b⟩ := l i
      obtain ⟨_,r,t⟩ := g j
      exact ⟨_,.app a r,.joins b t⟩
    | root i j =>
      cases v with
      | binds b =>
        obtain ⟨_,u,f⟩ := l (.lam i)
        obtain ⟨_,r,t⟩ := g j
        cases f with | binds h =>
          cases u with | lam p => exact ⟨_,.root p r,linkSupply h t⟩
theorem forthRed (t : Link D f z y x m n) (h : Red m p) :
    ∃ q, Red n q ∧ Link D f z y x p q := by
  induction h generalizing n with
  | refl => exact ⟨_,.refl,t⟩
  | step a _ b =>
    obtain ⟨_,r,g⟩ := forthPar t a
    obtain ⟨_,u,f⟩ := b g
    exact ⟨_,.step r u,f⟩
#print axioms backRed
#print axioms forthRed


def forbiddenSet (s : Sources) : Sources := fun r => ¬ Built s none r
theorem forbiddenStable (s : Sources) : Stable (forbiddenSet s) :=
  fun _ _ h g t => h (moveBuilt g.sound t)
def Bad (s : Sources) (z y x : A) (m n : T A) := Link (forbiddenSet s) True z y x m n
theorem unEmbed {u : Slot} (g : Built s z (embed z u)) : Built s none u := by
  classical
  let r : A → Slot := fun j => if j = z then var none else I0
  have t : r z = var none := if_pos rfl
  have a : ∀ j, j ≠ z → Made s none (r j) := by
    intro j e
    unfold r
    rw [if_neg e]
    exact madeI
  obtain ⟨_,q,e⟩ := g
  obtain ⟨_,l,d⟩ := churchRosser.mp e
  have f := l.map (fun h => h.subst (fun x => Par.refl (r x)))
  rw [embedSub _ t,embedZ] at f
  exact ⟨_,madeSub q r t a,
    churchRosser.mpr ⟨_,f,d.map (fun h => h.subst (fun x => Par.refl (r x)))⟩⟩
theorem badVar (r : Book s) (g : Bad s z y x (var x) n) (t : Mark s z n) : False := by
  cases g with
  | name h => exact h rfl
  | hit h => exact h (unEmbed (builtPack r (builtArg r (zeroVar _) (builtMark t))))
theorem badLive (g : Bad s z y x m n) (l : Live m) : Live n := by
  obtain ⟨_,r⟩ := l
  obtain ⟨_,t,h⟩ := forthRed g r
  cases h with | binds => exact ⟨_,t⟩
theorem badZero (g : Bad s z y x m n) (l : Zero m) : Zero n := by
  intro b r
  obtain ⟨_,t,h⟩ := backRed (forbiddenStable _) g r
  cases h with | binds => exact l _ t
theorem badQuiet {t : A} (g : Bad s z y x m n) (a : z ≠ t) (b : y ≠ t)
    (h : Quiet t m) : Quiet t n := by
  induction g with
  | name => trivial
  | binds _ l => exact l (fun e => a (Option.some.inj e)) (fun e => b (Option.some.inj e)) h
  | joins g _ l p =>
    rw [Quiet] at h
    refine ⟨?_,l a b h.2.1,p a b h.2.2⟩
    intro e
    subst_vars
    cases g with | name => exact h.1 rfl
  | change =>
    exact freshQuiet (key I0 : Closed) (f := Empty.elim) (fun i => nomatch i)
  | @hit A z y x U _ =>
    refine ⟨fun e => b (var.inj e),trivial,?_⟩
    have d : packet (embed z U) = ren (fun _ => z) (packet U) := by
      rw [packRen,BohmSeed.renAsSub]
      rfl
    rw [d]
    exact freshQuiet _ (fun _ => a)

theorem noLiveGuard (g : Live (guard : T A)) : False := noLiveZero g zeroGuard
theorem linkApp (g : Bad s z y x (m ·ₗ n) p) (e : m ≠ guard) :
    ∃ a b, p = a ·ₗ b ∧ Bad s z y x m a ∧ Bad s z y x n b := by
  cases g with
  | joins l u => exact ⟨_,_,rfl,l,u⟩
  | change => exact (e rfl).elim
theorem liveOther (g : Live m) : m ≠ guard := by
  intro h; subst m; exact noLiveGuard g
theorem opLive (h : Red (op c a k M) m) : Live m :=
  liveBeta ⟨_,(reachRow c a k M).red⟩ h.sound
theorem itemOther (h : Red (item c a k M) m) : m ≠ guard := by
  intro e; subst m
  exact thinStage (thinApp zeroLoop I0) h
theorem fLive (h : Red (fAt c a k) m) : Live m :=
  liveBeta ⟨_,(reachF c a k).red⟩ h.sound

theorem badOp (t : Red (op c a k M) m) (g : Bad s z y x m n) (h : Atom s z n) : False := by
  have u := badLive g (opLive t)
  have f : Bad s z y x (m ·ₗ I0) (n ·ₗ I0) :=
    .joins g (.binds (.name (by intro j; cases j)))
  have l := badZero f (zeroBeta (stageZero c a k M I0) (t.sound.app .refl))
  obtain ⟨d,X,_,_,b⟩ := oneBill h u l
  obtain ⟨_,p,q⟩ := t.confluent (reachRow c a k M).red
  obtain ⟨_,rfl,j⟩ := Shorten.binder q
  obtain ⟨_,v,w⟩ := forthRed g p
  cases w with | binds w =>
    obtain ⟨_,i,k1⟩ := churchRosser.mp (v.sound.symm.trans b)
    obtain ⟨_,rfl,i1⟩ := Shorten.binder i
    obtain ⟨_,e,t⟩ := Shorten.binder k1
    cases lam.inj e
    obtain ⟨_,a1,g1⟩ := backRed (forbiddenStable _) w i1
    exact notQuietList t (badQuiet g1 (by intro e; cases e)
      (by intro e; cases e) (rowQuiet _ _ _ _ (j.trans a1)))
#print axioms badOp


/- A common stage endpoint up to Link still pairs the colored
   wrapper with a generated wrapper. -/
def TwinStage (s : Sources) (z y x : A) (Z : T A) : Prop :=
  ∀ {c a k M R e b j N S T},
    Funded s z e → Made s z b → (M = var x ∨ Has c a (var x) k R) →
    Made s z N → Tail s z e b j S → Red (stage c a k M R) Z →
    Bad s z y x Z T → Red (stage e b j N S) T → False
def TwinTail (s : Sources) (z y x : A) (Z : T A) : Prop :=
  ∀ {c a k R e b j S T},
    Funded s z e → Made s z b → Has c a (var x) k R → Tail s z e b j S →
    Red R Z → Bad s z y x Z T → Red S T → False
def TwinBelow (s : Sources) (d : Nat) : Prop :=
  ∀ {B : Type} {z y x : B} {U : T B}, nodes U < d →
    TwinStage s z y x U ∧ TwinTail s z y x U

theorem twinOp (r : Book s) (ih : TwinBelow s (nodes (V ·ₗ U))) (t : Funded s z e)
    (g : Made s z b) (d : Made s z N) (l : View c a k (var x) V)
    (h : Bad s z y x V Z) (q : View e b j N Z) : False := by
  cases l with
  | visible f n =>
    have eq := Rigid.eq (rigid0 _) n
    subst_vars
    obtain ⟨_,_,rfl,_,a1⟩ := linkApp h (liveOther (fLive f))
    cases q with
    | visible _ v => exact badVar r a1 ⟨_,d,v⟩
  | @pending h1 p =>
    cases h with | binds h =>
      cases q with | pending u =>
        rw [openRow] at p u
        have l : nodes h1 < nodes (lam h1 ·ₗ U) := by simp only [nodes]; omega
        exact (ih l).1 (fundedW t) (madeW g) (.inr .first)
          (fundedEntry (fundedW t) (madeW g) _) (.cons (madeW d) (.name _)) p h u
theorem twinStage (r : Book s) (ih : TwinBelow s (nodes Z)) : TwinStage s z y x Z := by
  intro c a k M R e b j N S T t g d p q l h v
  obtain ⟨_,_,v1,u1,f,rfl,j1,a1⟩ := stageCases l
  obtain ⟨v2,u2,rfl,h1,h2⟩ := linkApp h (liveOther (opLive (viewRed j1)))
  obtain ⟨_,_,_,_,w,eq,j2,a2⟩ := stageCases v
  obtain ⟨rfl,rfl⟩ := app.inj eq
  obtain ⟨n,m⟩ := moved t g w p q
  rcases onLeft f d with rfl | d1
  · exact twinOp r ih t g n j1 h1 j2
  · have l1 : nodes u1 < nodes (v1 ·ₗ u1) := by rw [nodes]; omega
    exact (ih l1).2 t g d1 m a1 h2 a2
theorem twinRight (p1 : Funded s z e) (g : Made s z b) (p : Zero V)
    (d : Tail s z e b j S) (r : Red S (V ·ₗ U)) :
    ∃ N D, Made s z N ∧ Tail s z e b j D ∧ Red (item e b (j+1) N ·ₗ D) (V ·ₗ U) := by
  cases d with
  | name x => cases Rigid.eq (rigid0 x) r
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,q,f⟩ | later
    · cases (app.inj q).1
      exact (p _ f).elim
    · exact ⟨_,_,fundedTwice p1 g _,.nil,later⟩
theorem twinItems (ih : TwinBelow s (nodes Z)) (t : Funded s z e) (p : Made s z b)
    (a1 : M = var x ∨ Has c a (var x) k R) (a2 : Tail s z e b j S)
    (l : Red (item c a (k+1) M ·ₗ R) Z) (h : Bad s z y x Z Y)
    (r : Red S Y) : False := by
  obtain ⟨v,u,rfl,d,i⟩ := nonempty l
  obtain ⟨_,_,rfl,h1,h2⟩ := linkApp h (itemOther d)
  have f := badZero h1 (zeroBeta (stageZero _ _ _ _ _) d.sound)
  obtain ⟨_,_,g,q,e1⟩ := twinRight t p f a2 r
  obtain ⟨_,_,e,f,b⟩ := nonempty e1
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases a1 with rfl | a1
  · have lt : nodes v < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih lt).1 t p (.inl rfl) g .nil d h1 f
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih lt).2 t p a1 q i h2 b
theorem twinTail (ih : TwinBelow s (nodes Z)) : TwinTail s z y x Z := by
  intro c a k R e b j S T g u h d l v r
  cases h with
  | first => exact twinItems ih g u (.inl rfl) d l v r
  | later y => exact twinItems ih g u (.inr y) d l v r
theorem twin (r : Book s) {A : Type} (Z : T A) (z y x : A) :
    TwinStage s z y x Z ∧ TwinTail s z y x Z := by
  have ih : TwinBelow s (nodes Z) := by
    intro B z y x U h
    exact twin r U z y x
  exact ⟨twinStage r ih,twinTail ih⟩
termination_by nodes Z
#print axioms twin


def MarkedStage (s : Sources) (z y x : A) (Z : T A) : Prop :=
  ∀ {c a k M R T}, (M = var x ∨ Has c a (var x) k R) →
    Red (stage c a k M R) Z → Bad s z y x Z T → Mark s z T → False
def MarkedTail (s : Sources) (z y x : A) (Z : T A) : Prop :=
  ∀ {c a k R T}, Has c a (var x) k R → Red R Z → Bad s z y x Z T → Mark s z T → False
def MarkedBelow (s : Sources) (d : Nat) : Prop :=
  ∀ {B : Type} {z y x : B} {U : T B}, nodes U < d →
    MarkedStage s z y x U ∧ MarkedTail s z y x U
theorem markedOp (r : Book s) (ih : MarkedBelow s (nodes (V ·ₗ U)))
    (l : View c a k (var x) V) (h : Bad s z y x V Z) (t : Mark s z Z) : False := by
  have g := (inspect r t).resolve_right (badOp (viewRed l) h)
  cases l with
  | visible f n =>
    have eq := Rigid.eq (rigid0 _) n
    subst_vars
    obtain ⟨_,_,rfl,_,a1⟩ := linkApp h (liveOther (fLive f))
    cases g with | product _ q => exact badVar r a1 q
  | @pending h1 p =>
    cases h with | binds h =>
      cases g with | funTerm u =>
        rw [openRow] at p
        have l : nodes h1 < nodes (lam h1 ·ₗ U) := by simp only [nodes]; omega
        exact (ih l).1 (.inr .first) p h u
theorem markedStage (r : Book s) (ih : MarkedBelow s (nodes Z)) : MarkedStage s z y x Z := by
  intro c a k M R T d e h t
  rcases inspect r t with g | u
  · obtain ⟨_,_,v,q,w,rfl,j,n⟩ := stageCases e
    obtain ⟨_,_,rfl,h1,h2⟩ := linkApp h (liveOther (opLive (viewRed j)))
    cases g with | product a1 a2 =>
      rcases onLeft w d with rfl | d1
      · exact markedOp r ih j h1 a1
      · have l : nodes q < nodes (v ·ₗ q) := by rw [nodes]; omega
        exact (ih l).2 d1 n h2 a2
  · have f := badZero h (zeroBeta (stageZero _ _ _ _ _) e.sound)
    obtain ⟨_,_,_,_,p,q,w,b⟩ := zeroBill u f
    obtain ⟨_,l,j⟩ := churchRosser.mp b
    obtain ⟨_,a,g⟩ := backRed (forbiddenStable _) h l
    exact (twin r _ _ _ _).1 p q d w .nil (e.trans a) g j
theorem markedTail (r : Book s) (ih : MarkedBelow s (nodes Z)) : MarkedTail s z y x Z := by
  intro c a k R T d e h t
  cases d with
  | first =>
    obtain ⟨v,u,rfl,d,_⟩ := nonempty e
    obtain ⟨_,_,rfl,h1,_⟩ := linkApp h (itemOther d)
    have f := badZero h1 (zeroBeta (stageZero _ _ _ _ _) d.sound)
    have lt : nodes v < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih lt).1 (.inl rfl) d h1 (pairThin r f t).1
  | later y =>
    obtain ⟨v,u,rfl,d,i⟩ := nonempty e
    obtain ⟨_,_,rfl,h1,h2⟩ := linkApp h (itemOther d)
    have f := badZero h1 (zeroBeta (stageZero _ _ _ _ _) d.sound)
    have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih lt).2 y i h2 (pairThin r f t).2
theorem marked (r : Book s) {A : Type} (Z : T A) (z y x : A) :
    MarkedStage s z y x Z ∧ MarkedTail s z y x Z := by
  have ih : MarkedBelow s (nodes Z) := by
    intro B z y x U h
    exact marked r U z y x
  exact ⟨markedStage r ih,markedTail r ih⟩
termination_by nodes Z
theorem badItem (r : Book s) (u : Red (item c a k (var x)) m)
    (h : Bad s z y x m n) (p : Built s z n) : False := by
  obtain ⟨_,l,v⟩ := markBuilt p
  obtain ⟨_,t,d⟩ := backRed (forbiddenStable _) h l
  exact (marked r _ _ _ _).1 (.inl rfl) (u.trans t) d v
#print axioms badItem


/- Combining the original old position, tracked with a fresh name,
   with any subsequent changes of key in the actual endpoint. -/
theorem congrArg₂ {A B C : Type 1} (f : A → B → C) {a b : A} {c d : B}
    (l : a = b) (r : c = d) : f a c = f b d := by cases l; cases r; rfl
theorem tintSupport (t : Tint z m n) (r : A → A) (h : ren r m = m) : ren r n = n := by
  induction t with
  | name => exact h
  | joins _ _ l g =>
    rw [ren] at h ⊢
    exact congrArg₂ app (l _ (app.inj h).1) (g _ (app.inj h).2)
  | binds _ p =>
    rw [ren] at h ⊢
    exact congrArg lam (p _ (lam.inj h))
  | change => rfl
theorem tintClosed {r : B → A} (u : T B) (a : ∀ i, r i ≠ z)
    (t : Tint z (ren r u) m) : m = ren r u := by
  induction u generalizing A with
  | var => cases t; rfl
  | lam _ d =>
    cases t with | binds p =>
      apply congrArg lam
      apply d (r := Option.map r) _ p
      intro i; cases i with
      | none => intro e; cases e
      | some j => exact fun g => a _ (Option.some.inj g)
  | app M N l k =>
    rw [ren] at t ⊢
    generalize e : ren r M = m1 at t
    generalize f : ren r N = n1 at t
    cases t with
    | joins p q =>
      subst m1; subst n1
      exact congrArg₂ app (l a p) (k a q)
    | change =>
      cases N with
      | var j => exact (a j (var.inj f)).elim
      | app | lam => cases f
theorem embRen (z : A) (u : Slot) : embed z u = ren (fun _ => z) u := by
  rw [BohmSeed.renAsSub]; rfl
theorem tintEmbed {u : Slot} (t : Tint z (embed z u) m) :
    ∃ v, m = embed z v ∧ Tint none u v := by
  let r : A → Option Empty := fun _ => none
  let l : Option Empty → A := fun _ => z
  have b := tintRen t r rfl
  rw [embedRen,embedZ] at b
  refine ⟨_,?_,b⟩
  rw [embRen,renRen]
  apply Eq.symm
  apply tintSupport t
  exact embedRen u (fun _ => z)
theorem tintPacket {p : T A} (t : Tint z (packet p) n) :
    ∃ v, n = packet v ∧ Tint z p v := by
  cases t with | binds h =>
    cases h with | joins a b =>
      cases a with | joins l g =>
        cases l
        cases g with | binds g =>
          cases g with | binds g =>
            cases g
            let r : Option A → A := openAt z
            have d := tintRen b r rfl
            have eq (m : T A) : ren r (w m) = m := by
              rw [w,renRen,BohmSeed.renAsSub]
              exact subId _
            rw [eq] at d
            refine ⟨_,?_,d⟩
            unfold packet
            congr 3
            apply Eq.symm
            rw [w,renRen]
            apply tintSupport b
            rw [w,renRen]
            rfl
theorem tintFilled {u : Slot} (t : Tint z (filled z y u) m) :
    ∃ v, m = filled z y v ∧ Tint none u v := by
  cases t with | joins h u1 =>
    cases h
    obtain ⟨_,rfl,i⟩ := tintPacket u1
    obtain ⟨_,rfl,t⟩ := tintEmbed i
    exact ⟨_,rfl,t⟩
theorem linkFixed (t : Link D False z y x m n) (g : Quiet y n) : m = n := by
  induction t with
  | name => rfl
  | binds _ p => exact congrArg lam (p g)
  | joins _ _ a b =>
    rw [Quiet] at g
    exact congrArg₂ app (a g.2.1) (b g.2.2)
  | change f => exact f.elim
  | hit =>
    rw [filled,Quiet] at g
    exact (g.1 rfl).elim
theorem quietKey (z y : A) : Quiet y (key (var z)) :=
  ⟨(by intro h; cases h),freshQuiet (guard : Closed) (f := Empty.elim) (fun i => nomatch i),trivial⟩
theorem filledSize (z y : A) (u : Slot) : nodes u < nodes (filled z y u) := by
  unfold filled packet
  simp only [nodes,w,embRen,nodesRen]
  omega

def Evade (s : Sources) (D : Sources) (k : Nat) :=
  ∀ ⦃u v : Slot⦄, D u → nodes u < k → Tint none u v → ¬ Built s none v
theorem combine (t : Link D False z y x m n) (g : Tint z n p)
    (h : Evade s D (nodes n)) : Bad s z y x m p := by
  induction t with
  | name v => cases g; exact .name v
  | binds _ d =>
    cases g with | binds u =>
      apply Link.binds
      refine d u ?_
      intro i j e l a
      exact h e (by rw [nodes]; omega) a
  | joins l r d q =>
    cases g with
    | joins a b =>
      apply Link.joins
      · refine d a ?_
        intro i j e v a
        exact h e (by rw [nodes]; omega) a
      · refine q b ?_
        intro i j e v a
        exact h e (by rw [nodes]; omega) a
    | change =>
      have e := linkFixed (.joins l r) (quietKey _ _)
      rw [e]; exact .change trivial
  | change f => exact f.elim
  | hit b =>
    obtain ⟨_,rfl,a⟩ := tintFilled g
    exact .hit (h b (filledSize _ _ _) a)
#print axioms combine


theorem linkFresh (u : T A) {r : A → B} {z y x : B} (d : ∀ i, r i ≠ x) :
    Link D f z y x (ren r u) (ren r u) := by
  induction u generalizing B with
  | var => exact .name (d _)
  | app _ _ l g => exact .joins (l d) (g d)
  | lam _ b =>
    apply Link.binds
    apply b (r := Option.map r)
    intro i; cases i with
    | none => intro h; cases h
    | some j => exact fun g => d j (Option.some.inj g)
theorem linkOld (u : T A) {z y : Option A} : Link D f z y none (w u) (w u) :=
  linkFresh _ (fun i h => by cases h)
def fromTerm (U : Slot) : Sources := fun r => Red U r
theorem fromStable (U : Slot) : Stable (fromTerm U) := fun _ _ g h => g.trans h
abbrev Loc := Option (Option Empty)
abbrev Ext := Option Loc
def zv : Ext := some (some none)
def yv : Ext := some none
def markedBody (c : Template) :=
  item (lift (lift c)) (var yv) 0 (var none)
def initial (c : Template) (U : Slot) :=
  item (lift c) (var none) 0 (var none ·ₗ w (packet U))
theorem related (c : Template) (U : Slot) :
    Link (fromTerm U) False zv yv none (markedBody c) (w (initial c U)) := by
  have t : w (w (packet U)) = packet (embed zv U) := by
    rw [w,w,packRen,packRen,renRen,embRen]
    have h : (fun i : Option Empty => some (some i)) = fun _ => zv := by
      funext i; cases i with | none => rfl | some a => nomatch a
    rw [h]
  let l := fAt (lift c) (var none) 0
  let g := gAt (lift c) (var none) 0
  have d : Link (fromTerm U) False zv yv none (var none) (w (var none ·ₗ w (packet U))) := by
    rw [wApp,t]; exact .hit (show fromTerm U U from Red.refl)
  have f : Link (fromTerm U) False zv yv none
      (w l ·ₗ var none ·ₗ w g) (w (initial c U)) := .joins (.joins (linkOld l) d) (linkOld g)
  unfold l g at f
  rw [wF,wG] at f
  exact f

theorem coloredList {c : Template} {U L T : Slot} (r : Book s)
    (u : Red (J c U) L) (t : Tint none L T) (g : Built s none T) :
    ∃ V W, Red U V ∧ nodes V < nodes L ∧ Tint none V W ∧ Built s none W := by
  obtain ⟨b,rfl,j⟩ := Shorten.binder u
  cases t with | @binds _ _ _ a t =>
    have p : Built s zv (w a) := by
      obtain ⟨_,l,i⟩ := builtBind g
      exact ⟨_,madeW l,betaW i⟩
    have d : Red (w (initial c U)) (w b) := j.map (fun h => h.rename some)
    obtain ⟨_,o,h⟩ := backRed (fromStable _) (related c U) d
    apply Classical.byContradiction
    intro w1
    have v : Evade s (fromTerm U) (nodes (w b)) := by
      intro i k a l e f
      rw [w,nodesRen] at l
      exact w1 ⟨_,_,a,by rw [nodes]; omega,e,f⟩
    exact badItem r o (combine h (tintW t) v) p
#print axioms coloredList


/- Union of all source systems with the same promise. Only used
   as a mathematical upper bound on what can be represented. -/
namespace Contest
def pool : Sources := fun p => ∃ s : Sources, Book s ∧ s p
theorem liftMade (t : Book s) (h : Made s z m) : Made pool z m := by
  induction h with
  | name u => exact .name u
  | base u => exact .base ⟨_,t,u⟩
  | pair _ _ a b => exact .pair a b
  | bind _ a => exact .bind a
theorem universal : Book pool := by
  intro A z r p
  obtain ⟨s,t,u⟩ := p
  rcases t (z := z) u with ⟨_,_,⟨a,b,c,d⟩,h,g⟩ | ⟨f,l⟩
  · exact .inl ⟨_,_,⟨liftMade t a,liftMade t b,liftMade t c,liftMade t d⟩,liftMade t h,g⟩
  · exact .inr ⟨f,fun u => liftMade t (l u)⟩
def Safe (z : A) (m : T A) := ∃ n p, Beta m n ∧ Tint z n p ∧ Built pool z p
theorem represent (t : Book s) (g : Tint z m n) (p : Made s z n) : Safe z m :=
  ⟨_,_,.refl,g,builtMark (mark (liftMade t p))⟩
theorem safeVar {i : A} (h : i ≠ z) : Safe z (var i) :=
  represent universal .name (.name h)
theorem safeBeta (t : Safe z n) (h : Beta m n) : Safe z m := by
  obtain ⟨_,_,b,v,u⟩ := t
  exact ⟨_,_,h.trans b,v,u⟩
theorem safeRed (t : Safe z m) (h : Red m n) : Safe z n := safeBeta t h.sound.symm
theorem safeJoin (t : Safe z m) : ∃ p q, Red m p ∧ Tint z p q ∧ Built pool z q := by
  obtain ⟨_,_,b,v,u⟩ := t
  obtain ⟨_,i,j⟩ := churchRosser.mp b
  obtain ⟨_,d,g⟩ := tintRed v j
  exact ⟨_,_,i,g,moveBuilt d.sound.symm u⟩
theorem safeW (t : Safe z m) : Safe (some z) (w m) := by
  obtain ⟨_,_,b,v,_,g,h⟩ := t
  exact ⟨_,_,betaW b,tintW v,_,madeW g,betaW h⟩
theorem betaSub (t : Beta p q) (r : A → T B) : Beta (sub r p) (sub r q) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp t
  exact churchRosser.mpr ⟨_,u.map (fun h => h.subst (fun x => Par.refl (r x))),
    v.map (fun h => h.subst (fun x => Par.refl (r x)))⟩
theorem dropSafe (t : Safe (some z) (w m)) : Safe z m := by
  obtain ⟨_,_,b,v,_,g,h⟩ := t
  have p := betaSub b (plug I0)
  rw [w,cancel] at p
  exact ⟨_,_,p,tintSupply v (tintId _ I0),_,madeApply g madeI,betaSub h _⟩
theorem sApp (t : Safe z m) (g : Safe z n) : Safe z (m ·ₗ n) := by
  obtain ⟨_,_,b,v,_,p,h⟩ := t
  obtain ⟨_,_,d,u,_,q,j⟩ := g
  exact ⟨_,_,b.app d,.joins v u,_,.pair p q,h.app j⟩
theorem packetRead (t : Safe z (packet m)) : Safe z m := by
  obtain ⟨_,_,b,v,g⟩ := safeJoin t
  obtain ⟨_,rfl,i⟩ := packRed b
  obtain ⟨_,rfl,d⟩ := tintPacket v
  exact ⟨_,_,i.sound,d,builtPack universal g⟩
theorem wrapRead {a : A} (t : Safe z (var a ·ₗ m)) : Safe z m := by
  obtain ⟨_,_,b,v,g⟩ := safeJoin t
  obtain ⟨_,rfl,i⟩ := varArg b
  cases v with | joins u d =>
    cases u
    exact ⟨_,_,i.sound,d,builtArg universal (zeroVar _) g⟩
theorem packetInj (h : packet m = packet n) : m = n :=
  Generator.renInj some (fun _ _ => Option.some.inj) (app.inj (lam.inj h)).2

/- Compare two literal list endpoints. The opposite prints need
   only be Safe, which now permits color changes and beta expansion. -/

variable {e : Data A} {b : T A} {j : Nat}
def Visible (z : A) (X : T A) := ∀ ⦃Z⦄, Red X Z → Safe z Z → False
def Printed (z : A) (c : Data A) (a : T A) :=
  ∀ k, Safe z (a ·ₗ entry c k) ∧ Safe z (a ·ₗ twice c k)
def Allowed (z : A) (Y M : T A) : Prop := M = Y ∨ Safe z M
inductive Tail (z : A) (c : Data A) (a Y : T A) (k : Nat) : T A → Prop where
  | nil : Tail z c a Y k (gAt c a k)
  | name (x : A) : Tail z c a Y k (var x)
  | cons {M R : T A} :
      Allowed z Y M → Tail z c a Y k R → Tail z c a Y k (item c a (k+1) M ·ₗ R)

theorem visibleW (t : Visible z X) : Visible (some z) (w X) := by
  intro v g h
  obtain ⟨_,u,rfl⟩ := unrename _ g
  exact t u (dropSafe h)
theorem allowedW (t : Allowed z Y M) : Allowed (some z) (w Y) (w M) :=
  t.imp (congrArg w) safeW
theorem printedW (t : Printed z c a) : Printed (some z) (lift c) (w a) := by
  intro k
  have p := safeW (t k).1
  have q := safeW (t k).2
  rw [wApp,wEntry] at p
  simp only [twice,wApp,wInd] at q
  exact ⟨p,q⟩
theorem onRight (p : Printed z c a) (t : Travel c a k M R N S)
    (h : Allowed z Y M) (d : Tail z c a Y k R) :
    Allowed z Y N ∧ Tail z c a Y k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (.inr (p k).1) (.cons h d)

def Match (X Y Z : T A) := ∃ n, Red X n ∧ Red Y n ∧ nodes n ≤ nodes Z
def JointStages (z : A) (Z : T A) : Prop :=
  ∀ {c a k M R e b j N S X Y},
    Visible z X → Printed z e b → (M = X ∨ Has c a X k R) →
    Allowed z Y N → Tail z e b Y j S → Red (stage c a k M R) Z →
    Red (stage e b j N S) Z → Match X Y Z
def JointTails (z : A) (Z : T A) : Prop :=
  ∀ {c a k R e b j S X Y},
    Visible z X → Printed z e b → Has c a X k R → Tail z e b Y j S →
    Red R Z → Red S Z → Match X Y Z
def LessJoint (d : Nat) : Prop :=
  ∀ {B : Type} {y : B} {U : T B}, nodes U < d → JointStages y U ∧ JointTails y U
theorem extendMatch (h : Match X Y U) (l : nodes U < nodes Z) : Match X Y Z := by
  obtain ⟨_,p,q,b⟩ := h
  exact ⟨_,p,q,Nat.le_trans b (Nat.le_of_lt l)⟩

theorem opMatch (ih : LessJoint (nodes (V ·ₗ U))) (t : Visible z X)
    (g : Printed z e b) (d : Allowed z Y N)
    (l : View c a k X V) (r : View e b j N V) : Match X Y (V ·ₗ U) := by
  generalize eq : V = v at r
  cases l with
  | @visible f m _ p =>
    cases r with
    | @visible _ _ _ q =>
      cases (app.inj eq).2
      rcases d with rfl | s
      · exact ⟨_,p,q,by simp only [nodes]; omega⟩
      · exact (t p (safeRed s q)).elim
    | pending => cases eq
  | @pending h p =>
    cases r with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      rw [openRow] at p q
      have l : nodes h < nodes (lam h ·ₗ U) := by simp only [nodes]; omega
      obtain ⟨n,u,f,v⟩ := (ih l).1 (visibleW t) (printedW g) (.inr .first)
        (.inr (printedW g j).1) (.cons (allowedW d) (.name _)) p q
      obtain ⟨_,s,rfl⟩ := unrename _ u
      rw [nodesRen] at v
      exact ⟨_,s,dropW _ _ f,by omega⟩

theorem jointStages (ih : LessJoint (nodes Z)) : JointStages z Z := by
  intro c a k M R e b j N S X Y t g h d q l r
  obtain ⟨_,_,v,u,f,rfl,j1,a1⟩ := stageCases l
  obtain ⟨_,_,_,_,w,eq,j2,a2⟩ := stageCases r
  obtain ⟨rfl,rfl⟩ := app.inj eq
  obtain ⟨n,m⟩ := onRight g w d q
  rcases onLeft f h with rfl | y
  · exact opMatch ih t g n j1 j2
  · have s : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact extendMatch ((ih s).2 t g y m a1 a2) s

theorem rightItem (p : Printed z e b) (l : Red (item c a (k+1) M ·ₗ R) Z)
    (d : Tail z e b Y j S) (r : Red S Z) :
    ∃ N U, Allowed z Y N ∧ Tail z e b Y j U ∧ Red (item e b (j+1) N ·ₗ U) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := nonempty l
  cases d with
  | name x =>
    have f : Rigid (var x) := by intro _ g; cases g; rfl
    cases f.eq r
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,.inr (p j).2,.nil,later⟩

theorem matchItems (ih : LessJoint (nodes Z)) (t : Visible z X) (p : Printed z e b)
    (a1 : M = X ∨ Has c a X k R) (a2 : Tail z e b Y j S)
    (l : Red (item c a (k+1) M ·ₗ R) Z) (r : Red S Z) : Match X Y Z := by
  obtain ⟨_,_,g,q,u⟩ := rightItem p l a2 r
  obtain ⟨v,w,rfl,d,h⟩ := nonempty l
  obtain ⟨_,_,e,f,b⟩ := nonempty u
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases a1 with rfl | y
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact extendMatch ((ih lt).1 t p (.inl rfl) g .nil d f) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact extendMatch ((ih lt).2 t p y q h b) lt

theorem jointTails (ih : LessJoint (nodes Z)) : JointTails z Z := by
  intro c a k R e b j S X Y t p h d l r
  cases h with
  | first => exact matchItems ih t p (.inl rfl) d l r
  | later y => exact matchItems ih t p (.inr y) d l r

theorem joint {A : Type} (Z : T A) (z : A) : JointStages z Z ∧ JointTails z Z := by
  have ih : LessJoint (nodes Z) := by
    intro B y U h
    exact joint U y
  exact ⟨jointStages ih,jointTails ih⟩
termination_by nodes Z
#print axioms joint


def Good (z : A) (c : Data A) := Safe z c.e ∧ Safe z c.s ∧ Safe z c.d ∧ Safe z c.t
theorem goodW (h : Good z c) : Good (some z) (lift c) :=
  ⟨safeW h.1,safeW h.2.1,safeW h.2.2.1,safeW h.2.2.2⟩
theorem goodInd (h : Good z c) (k : Nat) : Safe z (index c k) := by
  induction k with
  | zero => exact h.2.2.2
  | succ _ t => exact sApp h.2.1 t
theorem goodPrints (h : Good z c) (l : Safe z a) : Printed z c a := by
  intro k
  exact ⟨sApp l (sApp h.1 (goodInd h k)),
    sApp l (sApp h.1 (sApp h.2.2.1 (goodInd h k)))⟩
theorem visiblePacket (t : Visible z X) : Visible z (packet X) := by
  intro Z h s
  obtain ⟨_,rfl,u⟩ := packRed h
  exact t u (packetRead s)
theorem visibleWrap (t : Visible z X) (x : A) : Visible z (var x ·ₗ X) := by
  intro Z h s
  obtain ⟨_,rfl,u⟩ := varArg h
  exact t u (wrapRead s)

theorem jMatch (t : Visible z X) (g : Good z e) (l : Red (J c X) Z) (r : Red (J e Y) Z) :
    ∃ n, Red X n ∧ Red Y n ∧ nodes n < nodes Z := by
  obtain ⟨b,rfl,u⟩ := Shorten.binder l
  obtain ⟨_,eq,w1⟩ := Shorten.binder r
  cases lam.inj eq
  have p := goodPrints (goodW g) (show Safe (some z) (var none) from safeVar (by intro e; cases e))
  obtain ⟨_,d,f,h⟩ := (joint b (some z)).1
    (visibleWrap (visibleW (visiblePacket t)) none) p (.inl rfl) (.inl rfl) .nil u w1
  obtain ⟨_,rfl,s⟩ := varArg d
  obtain ⟨_,e,q⟩ := varArg f
  cases (app.inj e).2
  obtain ⟨_,y,rfl⟩ := unrename _ s
  have i := dropW _ _ q
  obtain ⟨_,rfl,dy⟩ := packRed y
  obtain ⟨_,a,di⟩ := packRed i
  cases packetInj a
  refine ⟨_,dy,di,?_⟩
  simp only [nodesRen,nodes,packet,w] at h ⊢
  omega

/- Escape with a state recomputed from a bare variable.
   A second passive field will distinguish the closed solutions. -/
def proj : T A := lam (lam (var (some none)))
def box (x y : T A) := lam (var none ·ₗ w x ·ₗ w y)
def label (u : Closed) := box (var (A := Option Empty) none) (w u)
def read (u : Closed) := label u ·ₗ proj
theorem readRed (u : Closed) : Red (read u) (var (A := Option Empty) none) := by
  apply Red.step (Par.root (.refl _) (.refl _))
  simp only [sub,plug,w,cancel]
  apply Red.step (Par.app (Par.root (.refl _) (.refl _)) (.refl _))
  exact .step (Par.root (.refl _) (.refl _)) .refl
theorem labelRigid {u : Closed} (d : Rigid u) : Rigid (label u) := by
  apply rigidLam
  intro n g
  cases g with | app a b =>
    cases a with | app l k =>
      cases l; cases k
      obtain ⟨_,i,rfl⟩ := unrename _ (Red.step b .refl)
      obtain ⟨_,h,rfl⟩ := unrename _ i
      cases d.eq h; rfl
theorem labelSame {u : Closed} {m : Slot} (t : Tint none (label u) m) : m = label u := by
  cases t with | binds t =>
    cases t with | joins l b =>
      cases l with | joins l g =>
        cases l; cases g
        cases tintClosed u (r := fun i => some (some i)) (fun i => nomatch i)
          (by rw [←renRen]; exact b : Tint (some (none : Option Empty)) (ren (fun i => some (some i)) u) _)
        unfold label box w; rw [renRen]; rfl
def capsule (c : Template) (p x : T A) :=
  J (use c (x ·ₗ proj)) (p ·ₗ p ·ₗ x)
def wrap (c : Template) (p : T A) := lam (capsule c (w p) (var none))
def unit (c : Template) : Closed := lam (wrap c (var none))
def engine (c : Template) : Closed := unit c ·ₗ unit c
def ride (c : Template) (u : Closed) := w (engine c) ·ₗ label u
def adjusted (c : Template) (u : Closed) := use c (read u)

theorem capSub (c : Template) (p x : T A) (r : A → T B) :
    sub r (capsule c p x) = capsule c (sub r p) (sub r x) := by
  simp only [capsule,jSub,useSub,sub,proj,up]; rfl
theorem wrapSub (c : Template) (p : T A) (r : A → T B) :
    sub r (wrap c p) = wrap c (sub r p) := by
  simp only [wrap,sub,capSub,up,w,BohmSeed.shift]
theorem unitHead (c : Template) (p : Slot) :
    Head (w (unit c) ·ₗ p) (wrap c p) := by
  rw [w,BohmSeed.renAsSub,unit,sub,wrapSub,sub,up]
  apply fire
  rw [wrapSub,sub,plug]
theorem wrapHead (c : Template) (p v : T A) :
    Head (wrap c p ·ₗ v) (capsule c p v) := by
  apply fire
  rw [capSub,w,cancel,sub,plug]
theorem ridePath (c : Template) (u : Closed) :
    Path (ride c u) (J (adjusted c u) (ride c u)) :=
  .step (.left (unitHead _ _)) (.step (wrapHead _ _ _) .refl)
theorem rideCases {c : Template} {u : Closed} {M : Slot} (d : Rigid u)
    (t : Red (ride c u) M) :
    (∃ h : Closed, M = w h ·ₗ label u ∧ Red (engine c) h) ∨
    Red (J (adjusted c u) (ride c u)) M := by
  obtain ⟨_,j,k⟩ := factor t
  obtain ⟨_,i⟩ := count j
  have g : Path (w (engine c)) (wrap c (w (unit c))) := .step (unitHead _ _) .refl
  rcases cut g i with ⟨_,rfl,u1,_⟩ | ⟨_,_,p⟩
  · cases k with | app a b =>
      obtain ⟨_,r,rfl⟩ := unrename _ ((trRed u1).trans a.red)
      exact .inl ⟨_,by rw [Rigid.eq (labelRigid d) b]; rfl,r⟩
  · have eq := (WeakHead.Head.root (x := label u)).det (wrapHead c (w (unit c)) (label u))
    rw [eq] at p
    exact .inr ((trRed p).trans k.red)
#print axioms rideCases


theorem subArg {p q : Slot} (u : Red p q) (e : Slot) :
    Red (sub (fun _ => p) e) (sub (fun _ => q) e) := by
  induction u with
  | refl => exact .refl
  | step t _ d => exact .step ((Par.refl e).subst (fun _ => t)) d
theorem readShift (u : Closed) (v : Slot) : Red (sub (fun _ => read u) v) v := by
  have t := subArg (readRed u) v
  change Red (sub (fun _ => read u) v) (embed none v) at t
  rwa [embedZ] at t
theorem changeJ (c : Template) {p q : Slot} (u : Red p q) (v : Slot) :
    Red (J (use c p) v) (J (use c q) v) := by
  induction u with
  | refl => exact .refl
  | @step p q _ g _ ih =>
    let r : Loc → Slot := fun j => match j with | none => v | some _ => p
    let l : Loc → Slot := fun j => match j with | none => v | some _ => q
    have d : ∀ i, Par (r i) (l i) := by
      intro i; cases i with | none => exact .refl _ | some => exact g
    have h := (Par.refl (J (lift c) (var none))).subst d
    refine .step ?_ ih
    simpa only [jSub,inst,lift,w,subRen,use,sub,r,l] using h
theorem actual (c : Template) (u : Closed) :
    Red (ride c u) (J c (ride c u)) := by
  have t := changeJ c (readRed u) (ride c u)
  rw [useVar] at t
  exact (ridePath _ _).red.trans t
theorem goodAdjusted {c : Template} (u : Closed) (t : Good none c) : Good none (adjusted c u) :=
  ⟨safeBeta t.1 (readShift u _).sound,safeBeta t.2.1 (readShift u _).sound,
    safeBeta t.2.2.1 (readShift u _).sound,safeBeta t.2.2.2 (readShift u _).sound⟩
theorem pendingSame {u h : Closed} {m : Slot} (t : Tint none (w h ·ₗ label u) m) :
    m = w h ·ₗ label u := by
  generalize e : w h = q at t
  cases t with | joins v g =>
    subst q
    exact congrArg₂ app (tintClosed h (fun i => nomatch i) v) (labelSame g)

theorem exclusion {u : Closed} {c : Template} (d : Rigid u) (h : ¬ Built pool none c.t)
    {M N : Slot} (v : Red (ride c u) M) (t : Tint none M N) (g : Built pool none N) :
    False := by
  rcases rideCases d v with ⟨_,rfl,i⟩ | b
  · have f := pendingSame t
    subst N
    have l := i.map (fun p => p.rename some)
    have j : Built pool none (ride c u) := moveBuilt (l.sound.app .refl) g
    exact h (reflectState universal (moveBuilt (actual c u).sound.symm j))
  · obtain ⟨_,_,p,l,w,m⟩ := coloredList universal b t g
    exact exclusion d h p w m
termination_by nodes M

theorem outside {u : Closed} {c : Template} (d : Rigid u) (h : ¬ Built pool none c.t) :
    ¬ Safe none (ride c u) := by
  intro t
  obtain ⟨_,_,v,b,g⟩ := safeJoin t
  exact exclusion d h v b g
theorem escaped {u : Closed} {c : Template} (d : Rigid u) (h : ¬ Built pool none c.t) :
    Visible none (ride c u) := fun _ g q => outside d h (safeBeta q g.sound)
theorem labelEq {u v : Closed} (d : label u = label v) : u = v :=
  Generator.renInj some (fun _ _ => Option.some.inj)
    (Generator.renInj some (fun _ _ => Option.some.inj) (app.inj (lam.inj d)).2)
theorem meet {u v : Closed} {c : Template} (d : Rigid u) (f : Rigid v)
    (h : ¬ Built pool none c.t) (g : Good none c)
    {M : Slot} (l : Red (ride c u) M) (r : Red (ride c v) M) : u = v := by
  rcases rideCases d l with ⟨_,rfl,_⟩ | a
  · rcases rideCases f r with ⟨_,q,_⟩ | b
    · exact labelEq (app.inj q).2
    · obtain ⟨_,e,_⟩ := Shorten.binder b
      cases e
  · rcases rideCases f r with ⟨_,rfl,_⟩ | b
    · obtain ⟨_,e,_⟩ := Shorten.binder a
      cases e
    · obtain ⟨_,p,q,w⟩ := jMatch (escaped d h) (goodAdjusted v g) a b
      exact meet d f h g p q
termination_by nodes M
def run (c : Template) (u : Closed) := lam (ride c u)
theorem fixed (c : Template) (u : Closed) : Fixed (operator c) (run c u) :=
  (opStep _ _).trans (.lam ((betaJ _ (atFresh _)).trans (actual _ _).sound.symm))
theorem infinite {c : Template} (g : Good none c) (h : ¬ Built pool none c.t) :
    Infinite (operator c) := by
  refine ⟨fun i => run c (witness i),fun _ => fixed _ _,?_⟩
  intro i j b
  obtain ⟨_,l,r⟩ := churchRosser.mp (betaLam b)
  have f := meet (rigidLam (rigidSpine _ _)) (rigidLam (rigidSpine _ _)) h g l r
  exact witnessDistinct i j (by rw [show witness i = witness j from f]; exact .refl)
#print axioms outside
#print axioms infinite


/- The concrete keyed stream system. -/

/- A concrete two-binder stream. At position n the body program E n is
   used as a single opaque claim. No normal-form requirement on E,
   increment F, initial state N, or any of their intermediate terms. -/
namespace Tape
def cell (x y : T A) := lam (lam (var none ·ₗ w (w x) ·ₗ w (w y)))
def stage1 (E F p : T A) :=
  lam (cell (w E ·ₗ var none) (w p ·ₗ w p ·ₗ (w F ·ₗ var none)))
def driver (E F : T A) := lam (stage1 (w E) (w F) (var none))
def go (E F N : T A) := driver E F ·ₗ driver E F ·ₗ N
def idx (F N : T A) : Nat → T A
  | 0 => N
  | i+1 => F ·ₗ idx F N i
def pos (E F N : T A) (i : Nat) := go E F (idx F N i)
def datum (E F N : T A) (i : Nat) := E ·ₗ idx F N i
theorem cellSub (r : A → T B) (x y : T A) :
    sub r (cell x y) = cell (sub r x) (sub r y) := by
  simp only [cell,sub,up,w,BohmSeed.shift]
theorem stageSub (r : A → T B) (E F p : T A) :
    sub r (stage1 E F p) = stage1 (sub r E) (sub r F) (sub r p) := by
  simp only [stage1,sub,cellSub,up,w,BohmSeed.shift]
theorem driverSub (r : A → T B) (E F : T A) :
    sub r (driver E F) = driver (sub r E) (sub r F) := by
  simp only [driver,sub,up,stageSub,w,BohmSeed.shift]
theorem idxSub (r : A → T B) (F N : T A) (i : Nat) :
    sub r (idx F N i) = idx (sub r F) (sub r N) i := by
  induction i with
  | zero => rfl
  | succ i h => simp only [idx,sub,h]
theorem goSub (r : A → T B) (E F N : T A) :
    sub r (go E F N) = go (sub r E) (sub r F) (sub r N) := by
  simp only [go,sub,driverSub]
theorem posSub (r : A → T B) (E F N : T A) (i : Nat) :
    sub r (pos E F N i) = pos (sub r E) (sub r F) (sub r N) i := by
  simp only [pos,goSub,idxSub]
theorem valSub (r : A → T B) (E F N : T A) (i : Nat) :
    sub r (datum E F N i) = datum (sub r E) (sub r F) (sub r N) i := by
  simp only [datum,sub,idxSub]
theorem driverHead (E F p : T A) : Head (driver E F ·ₗ p) (stage1 E F p) := by
  apply fire
  simp only [stageSub,sub,plug,w,cancel]
theorem stageHead (E F p N : T A) :
    Head (stage1 E F p ·ₗ N) (cell (E ·ₗ N) (p ·ₗ p ·ₗ (F ·ₗ N))) := by
  apply fire
  simp only [cellSub,sub,plug,w,cancel]
theorem cellPath (E F N : T A) (i : Nat) :
    Path (pos E F N i) (cell (datum E F N i) (pos E F N (i+1))) :=
  .step (.left (driverHead _ _ _)) (.step (stageHead _ _ _ _) .refl)
theorem pathStop {u v : T (Option A)} (p : Path m (lam u)) (t : Trace i m (lam v)) :
    u = v := by
  generalize e : lam u = a at p
  induction p generalizing i with
  | refl => subst_vars; exact lam.inj (stop t).symm
  | step a _ d =>
    cases t with
    | refl => cases a
    | step b t => cases a.det b; exact d t e
theorem dock {x y : T A} (t : Made s z x) (u : Made s z y) (h : Path m (cell x y)) :
    Dock s z m := by
  constructor
  · intro n
    exact ⟨_,(h.red.app .refl).trans (.step (Par.root (.refl _) (.refl _)) .refl)⟩
  · intro i b p
    have g := pathStop h p
    subst b
    exact .bind (.pair (.pair (.name (by intro f; cases f)) (madeW (madeW t))) (madeW (madeW u)))


def sources (E F N : Slot) : Sources := fun r => ∃ i, r = pos E F N i ∨ r = datum E F N i
def start (E F N : Slot) : Sources := fun r => r = pos E F N 0
def Verified (E F N : Slot) (c : Template) :=
  ∀ i, Beta (datum E F N i) (J (use c (pos E F N 0)) (datum E F N i))
def Exhaustive (E F N : Slot) (c : Template) :=
  ∀ r : Slot, Beta r (J (use c (pos E F N 0)) r) → ∃ i, Beta r (datum E F N i)
variable {E F N : Slot} {d : Template}
theorem atData (E F N : Slot) (z : A) (i : Nat) :
    Made (sources E F N) z (datum (embed z E) (embed z F) (embed z N) i) := by
  have t : Made (sources E F N) z (embed z (datum E F N i)) := .base ⟨i,.inr rfl⟩
  unfold embed at *
  rw [valSub] at t
  exact t
theorem atPos (E F N : Slot) (z : A) (i : Nat) :
    Made (sources E F N) z (pos (embed z E) (embed z F) (embed z N) i) := by
  have t : Made (sources E F N) z (embed z (pos E F N i)) := .base ⟨i,.inl rfl⟩
  unfold embed at *
  rw [posSub] at t
  exact t
theorem book (h : Verified E F N d) : Book (sources E F N) := by
  intro A z r e
  rcases e with ⟨i,g|g⟩
  · subst r
    right
    unfold embed; rw [posSub]
    exact dock (atData _ _ _ z i) (atPos _ _ _ z (i+1)) (cellPath _ _ _ _)
  · subst r
    left
    let l := fun _ : Option Empty => var z
    have t : Beta (sub l (datum E F N i))
        (sub l (J (use d (pos E F N 0)) (datum E F N i))) := by
      obtain ⟨_,u,v⟩ := churchRosser.mp (h i)
      exact churchRosser.mpr ⟨_,u.map (fun h => h.subst (fun x => Par.refl (l x))),
        v.map (fun h => h.subst (fun x => Par.refl (l x)))⟩
    rw [jSub,useSub,posSub,valSub] at t
    unfold embed; rw [valSub]
    exact ⟨_,_,fundedUse d (atPos _ _ _ z 0),madePacket (atData _ _ _ z i),t⟩

theorem tintContext (z : B) (m : T A) (r q : A → T B) (t : ∀ i, Tint z (r i) (q i)) :
    Tint z (sub r m) (sub q m) := by
  induction m generalizing B with
  | var i => exact t i
  | app _ _ l g => exact .joins (l _ _ _ t) (g _ _ _ t)
  | lam _ d =>
    apply Tint.binds
    apply d
    intro i; cases i with
    | none => exact .name
    | some j => exact tintW (t j)
theorem goodUse (r : Book s) (h : Tint z m n) (p : Made s z n) (c : Template) :
    Good z (use c m) := by
  have g (e : Slot) : Safe z (sub (fun _ => m) e) :=
    represent r (tintContext _ e _ _ (fun _ => h)) (madeData p e)
  exact ⟨g _,g _,g _,g _⟩
theorem tintBox (h : Tint z m n) (p : Tint z a b) :
    Tint z (box m a) (box n b) := .binds (.joins (.joins .name (tintW h)) (tintW p))
theorem tintCell (h : Tint z m n) (p : Tint z a b) :
    Tint z (cell m a) (cell n b) :=
  .binds (.binds (.joins (.joins .name (tintW (tintW h))) (tintW (tintW p))))
theorem tintDriver (h : Tint z m n) (f : T A) : Tint z (driver m f) (driver n f) :=
  .binds (.binds (tintCell (.joins (tintW (tintW h)) .name) (tintId _ _)))
theorem madeBox (j : Made s z m) (h : Made s z n) : Made s z (box m n) :=
  .bind (.pair (.pair (.name (by intro e; cases e)) (madeW j)) (madeW h))
def input (B : Closed) (r : Slot) := w B ·ₗ key r ·ₗ var none
def param (B : Closed) (F N r : Slot) := box (key r) (pos (input B r) F N 0)
def on (B : Closed) (F N : Slot) := param B F N (var none)
def off (B : Closed) (F N : Slot) := param B F N I0
def proper (B : Closed) (F N : Slot) (c : Template) :=
  ∀ i, Beta (datum (input B I0) F N i)
    (J (use c (off B F N)) (datum (input B I0) F N i))
theorem certified {B : Closed} {c : Template} (v : proper B F N c) :
    Verified (input B I0) F N (use c (box (key I0) (var none))) := by
  intro i
  unfold use
  rw [instTwice]
  exact v i
theorem putOff {B : Closed} (F N : Slot) :
    Made (sources (input B I0) F N) none (off B F N) := by
  apply madeBox
  · exact madeClean (key (I0 : Closed)) (r := some) (fun i => nomatch i)
  · have t : Made (sources (input B I0) F N) (none : Option Empty) (embed none (pos (input B I0) F N 0)) :=
      .base ⟨0,.inl rfl⟩
    rwa [embedZ] at t
theorem tilt (B : Closed) (F N : Slot) : Tint none (on B F N) (off B F N) := by
  have d := tintDriver (show Tint none (input B (var none)) (input B I0) from
    .joins (.joins (tintId _ _) .change) .name) F
  exact tintBox .change (.joins (.joins d d) (tintId _ _))
theorem keyed {B : Closed} {c : Template} (v : proper B F N c)
    (j : Beta (use c (on B F N)).t (packet (key (var none)))) :
    Infinite (operator (use c (on B F N))) := by
  refine infinite (goodUse (book (certified v)) (tilt _ _ _) (putOff F N) _) ?_
  intro h
  exact noKey universal (builtPack universal (moveBuilt j.symm h))
#print axioms keyed
end Tape
end Contest
end FrontierResearch.Diagonal


```
