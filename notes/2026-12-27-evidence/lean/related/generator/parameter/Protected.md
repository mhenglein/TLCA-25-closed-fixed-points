# Protected.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Payload

/- Does the open parameter supplying every P tag still admit an infinite
   family of actual fixed points? C021 front and back blocks adapted
   from Stages/Payload at d219e8e. All work is in the project's T and Red.
   Every guard has to survive supplies by arbitrary terms. -/
namespace FrontierResearch.ProtectedCalls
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
#print axioms rowQuiet
#print axioms notQuietList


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

def Adm (m : T A) := ∃ c : Data A, Red (trap c) m

theorem admSub (d : Adm m) (r : A → T B) : Adm (sub r m) := by
  obtain ⟨c,h⟩ := d
  refine ⟨inst r c,?_⟩
  rw [←trapSub]
  exact h.map (fun p => p.subst (fun x => Par.refl (r x)))
theorem admRen (d : Adm m) (r : A → B) : Adm (ren r m) := by
  rw [BohmSeed.renAsSub]
  exact admSub d _
theorem admRed (d : Adm m) (r : Red m n) : Adm n := by
  obtain ⟨c,h⟩ := d
  exact ⟨c,h.trans r⟩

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
theorem noAdmZero (g : Zero m) : ¬ Adm m := by
  rintro ⟨c,h⟩
  exact zeroBeta g (h.sound.symm.trans (trapHead c).par.sound) _ .refl
theorem noAdmOne (g : Zero (m ·ₗ n)) : ¬ Adm m := by
  rintro ⟨c,h⟩
  have b : Beta (m ·ₗ n) (J c (tagged c n)) :=
    (h.sound.symm.app .refl).trans (tagPath c n).red.sound
  exact zeroBeta g b _ .refl

theorem frontNotTrap (c : Data A) (a : T A) (k : Nat) (u : Data A) :
    ¬ Beta (fAt c a k) (trap u) := by
  intro h
  have g : Beta (lam (row c a k a)) (J u (tagged u a)) :=
    (reachRow c a k a).red.sound.symm.trans
      ((h.app .refl).trans (tagPath u a).red.sound)
  obtain ⟨_,p,q⟩ := churchRosser.mp g
  obtain ⟨_,rfl,l⟩ := Shorten.binder p
  obtain ⟨_,e,r⟩ := Shorten.binder q
  cases lam.inj e
  exact notQuietList r (rowQuiet _ _ _ _ l)
#print axioms frontNotTrap


def Safe {A : Type} (z : A) : T A → Prop
  | var x => x ≠ z
  | lam b => Safe (some z) b
  | m ·ₗ n => Safe z m ∧ (Adm m ∨ Safe z n)

theorem sLeft (h : Safe z (m ·ₗ n)) : Safe z m :=
  (show _ ∧ _ from h).1
theorem sRight (h : Safe z (m ·ₗ n)) (b : ¬ Adm m) : Safe z n :=
  (show _ ∧ (_ ∨ _) from h).2.resolve_left b
theorem sApp (h : Safe z m) (g : Safe z n) : Safe z (m ·ₗ n) :=
  ⟨h,.inr g⟩
theorem sZero (h : Safe z (m ·ₗ n)) (b : Zero m) : Safe z n :=
  sRight h (noAdmZero b)
theorem safeFresh (m : T A) {f : A → B} {y : B} (h : ∀ i, f i ≠ y) :
    Safe y (ren f m) := by
  induction m generalizing B with
  | var i => exact h i
  | app _ _ u v => exact sApp (u h) (v h)
  | lam b t =>
    rw [ren,Safe]
    apply t
    intro i
    cases i with
    | none => intro e; cases e
    | some i => exact fun e => h i (Option.some.inj e)
theorem safeRen (h : Safe z m) {f : A → B} {y : B}
    (b : ∀ i, f i = y → i = z) : Safe y (ren f m) := by
  induction m generalizing B with
  | var i => exact fun e => h (b i e)
  | app m n u v =>
    rw [Safe] at h
    exact ⟨u h.1 b,h.2.imp (fun g => admRen g f) (fun g => v g b)⟩
  | lam d t =>
    rw [ren,Safe]
    apply t h
    intro i e
    cases i with
    | none => cases e
    | some i => exact congrArg some (b i (Option.some.inj e))
theorem safeW (h : Safe z m) : Safe (some z) (w m) :=
  safeRen h (fun _ e => Option.some.inj e)

theorem safeSub {y : B} (r : A → T B) (m : T A)
    (g : ∀ i, Safe i m ∨ Safe y (r i)) : Safe y (sub r m) := by
  induction m generalizing B with
  | var i => exact (g i).resolve_left (fun h => h rfl)
  | app m n u v =>
    rw [sub,Safe]
    refine ⟨u r (fun i => (g i).imp_left sLeft),?_⟩
    by_cases h : Adm m
    · exact .inl (admSub h r)
    · exact .inr (v r (fun i => (g i).imp_left (fun p => sRight p h)))
  | lam b t =>
    rw [sub,Safe]
    apply t
    intro i
    cases i with
    | none => exact .inr (fun e => by cases e)
    | some i => exact (g i).imp (fun h => h) safeW

theorem dropSafe (h : Safe (some z) (w m)) : Safe z m := by
  have t := safeSub (y := z) (plug (lam (var none))) (w m) (by
    intro i
    cases i with
    | none => exact .inr (fun e => by cases e)
    | some x =>
      by_cases e : x = z
      · cases e; exact .inl h
      · exact .inr e)
  rw [w,cancel] at t
  exact t

theorem safeReads : Reads @Safe where
  down := fun h => h
  weak := fun h => dropSafe h
  lft := fun h => sLeft h
  front := by
    intro A z c a v m k e h
    apply sRight h
    rintro ⟨u,d⟩
    exact frontNotTrap c a k u (e.sound.trans d.sound.symm)
  one := by
    intro A z c a v m n k e h
    apply sRight h
    apply noAdmOne (n := m)
    exact zeroBeta (fun _ g => noLam (c := c) (a := a) (k := k)
      (M := n) (R := m) g) (e.sound.app .refl)
  zero := by
    intro A z c a v m n r k e h
    exact sZero h (fun _ g => noLam (e.trans g))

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
theorem packetInj (h : packet m = packet n) : m = n := by
  have t := congrArg (sub (plug (lam (var none)))) (app.inj (lam.inj h)).2
  simp only [w,cancel] at t
  exact t

theorem packetRead (h : Safe z (packet m)) : Safe z m :=
  dropSafe (sZero h (zeroApp (zeroVar _) _))

theorem listRead (h : Red (list c m) Z) (t : Safe z Z) :
    ∃ n, Red m n ∧ Safe z n ∧ nodes n < nodes Z := by
  obtain ⟨b,rfl,u⟩ := Shorten.binder h
  obtain ⟨_,e,g,l⟩ := (reading safeReads b (some z)).1 (.inl rfl) u t
  obtain ⟨_,rfl,r⟩ := varArg e
  obtain ⟨n,d,rfl⟩ := unrename _ r
  refine ⟨n,d,dropSafe (sZero g (zeroVar _)),?_⟩
  simp only [nodes,nodesRen] at l ⊢
  omega
theorem jRead (h : Red (J c m) Z) (t : Safe z Z) :
    ∃ n, Red m n ∧ Safe z n ∧ nodes n < nodes Z := by
  obtain ⟨_,e,g,l⟩ := listRead h t
  obtain ⟨n,rfl,d⟩ := packetRed e
  refine ⟨n,d,packetRead g,?_⟩
  simp only [packet,w,nodes,nodesRen] at l
  omega
#print axioms jRead


/- Supply does not rely on closure of Safe under reduction.
   In this section every term in the control package omits the tested letter.
   The inherited tail contains items whose old entry is hereditarily safe. -/
def Total (z : A) (m : T A) := ∀ ⦃n⦄, Red m n → Safe z n
def Clean (z : A) (c : Data A) (a : T A) :=
  ∃ (B : Type) (f : B → A) (d : Data B) (b : T B),
    (∀ i, f i ≠ z) ∧ c = inst (fun i => var (f i)) d ∧ a = ren f b

theorem upVar (f : A → B) :
    up (fun i => var (f i)) = (fun i => var (Option.map f i)) := by
  funext i; cases i <;> rfl
theorem cleanLift (t : Clean z c a) : Clean (some z) (lift c) (w a) := by
  obtain ⟨B,f,d,b,l,rfl,rfl⟩ := t
  refine ⟨Option B,Option.map f,lift d,w b,?_,?_,?_⟩
  · intro i
    cases i with
    | none => intro e; cases e
    | some i => exact fun g => l i (Option.some.inj g)
  · rw [←upVar,instLift]
  · rw [w,w,renRen,renRen]
    rfl
theorem totalFresh (m : T A) {f : A → B} {y : B} (h : ∀ i, f i ≠ y) :
    Total y (ren f m) := by
  intro n e
  obtain ⟨_,_,rfl⟩ := unrename _ e
  exact safeFresh _ h
theorem totalW (h : Total z m) : Total (some z) (w m) := by
  intro n e
  obtain ⟨_,d,rfl⟩ := unrename _ e
  exact safeW (h d)
theorem totalVar {x : A} (h : x ≠ z) : Total z (var x) := by
  intro n d
  have g : Rigid (var x) := by intro _ f; cases f; rfl
  rw [g.eq d]; exact h
theorem totalVarApp {x : A} (g : x ≠ z) (h : Total z m) :
    Total z (var x ·ₗ m) := by
  intro n d
  obtain ⟨_,rfl,r⟩ := varArg d
  exact sApp g (h r)
theorem cleanF (t : Clean z c a) (k : Nat) : Total z (fAt c a k) := by
  obtain ⟨B,f,d,b,l,rfl,rfl⟩ := t
  have e : Total z (ren f (fAt d b k)) := totalFresh _ l
  rw [BohmSeed.renAsSub,fSub] at e
  rw [BohmSeed.renAsSub f b]
  exact e
theorem cleanG (t : Clean z c a) (k : Nat) : Total z (gAt c a k) := by
  obtain ⟨B,f,d,b,l,rfl,rfl⟩ := t
  have e : Total z (ren f (gAt d b k)) := totalFresh _ l
  rw [BohmSeed.renAsSub,gSub] at e
  rw [BohmSeed.renAsSub f b]
  exact e
theorem cleanEntry (t : Clean z c a) (k : Nat) : Total z (a ·ₗ entry c k) := by
  obtain ⟨B,f,d,b,l,rfl,rfl⟩ := t
  have e : Total z (ren f (b ·ₗ entry d k)) := totalFresh _ l
  rw [BohmSeed.renAsSub,entry,sub,sub,indSub] at e
  rw [BohmSeed.renAsSub f b]
  exact e

variable {budget : Nat}
def Part (budget : Nat) (z : A) (m : T A) :=
  ∀ ⦃n⦄, Red m n → nodes n ≤ budget → Safe z n
theorem partW (h : Part budget z m) : Part budget (some z) (w m) := by
  intro n e l
  obtain ⟨_,d,rfl⟩ := unrename _ e
  rw [nodesRen] at l
  exact safeW (h d l)
theorem totalPart (h : Total z m) : Part budget z m := fun {_} e _ => h e
theorem partVarApp {x : A} (g : x ≠ z) (h : Part budget z m) :
    Part budget z (var x ·ₗ m) := by
  intro n d l
  obtain ⟨_,rfl,r⟩ := varArg d
  rw [nodes] at l
  exact sApp g (h r (by omega))

inductive Walk (budget : Nat) (z : A) (c : Data A) (a : T A) (k : Nat) : T A → Prop where
  | start {R : T A} : Total z R → Walk budget z c a k R
  | more {R M : T A} :
      Part budget z M → Walk budget z c a k R → Walk budget z c a k (item c a (k+1) M ·ₗ R)

theorem travelTotal (t : Clean z c a) (g : Travel c a k M R N U)
    (b : Part budget z M) (d : Walk budget z c a k R) : Part budget z N ∧ Walk budget z c a k U := by
  induction g with
  | refl => exact ⟨b,d⟩
  | more _ ih => exact ih (totalPart (cleanEntry t k)) (.more b d)

def TotalStage (budget : Nat) (z : A) (Z : T A) :=
  ∀ {c a k M R}, Clean z c a → Part budget z M → Walk budget z c a k R →
    Red (stage c a k M R) Z → nodes Z ≤ budget → Safe z Z
def TotalTail (budget : Nat) (z : A) (Z : T A) :=
  ∀ {c a k R}, Clean z c a → Walk budget z c a k R → Red R Z → nodes Z ≤ budget → Safe z Z
def LessTotal (budget d : Nat) :=
  ∀ {B : Type} {y : B} {U : T B}, nodes U < d → TotalStage budget y U ∧ TotalTail budget y U

theorem totalStages (ih : LessTotal budget (nodes Z)) : TotalStage budget z Z := by
  intro c a k M R t b d e bound
  obtain ⟨N,U,v,u,l,rfl,j,g⟩ := stageCases e
  obtain ⟨p,q⟩ := travelTotal t l b d
  apply sApp _ ((ih (by rw [nodes]; omega : nodes u < nodes (v ·ₗ u))).2 t q g (by rw [nodes] at bound; omega))
  cases j with
  | visible i o => exact sApp (cleanF t k i) (p o (by simp only [nodes] at bound; omega))
  | @pending h s =>
    rw [openRow] at s
    have lt : nodes h < nodes (lam h ·ₗ u) := by simp only [nodes]; omega
    exact (ih lt).1 (cleanLift t) (totalPart (cleanEntry (cleanLift t) k))
      (.more (partW p) (.start (totalVar (by intro e; cases e)))) s (by omega)

theorem totalTails (ih : LessTotal budget (nodes Z)) : TotalTail budget z Z := by
  intro c a k R t d e bound
  cases d with
  | start b => exact b e
  | more b d =>
    obtain ⟨v,u,rfl,h,g⟩ := nonempty e
    have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    have r : nodes v < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact sApp ((ih r).1 t b (.start (cleanG t _)) h (by omega)) ((ih l).2 t d g (by omega))

theorem totals {A : Type} (Z : T A) (z : A) :
    TotalStage budget z Z ∧ TotalTail budget z Z := by
  have ih : LessTotal budget (nodes Z) := by
    intro B y U h
    exact totals U y
  exact ⟨totalStages ih,totalTails ih⟩
termination_by nodes Z


theorem partPacket (p : Part budget z m) : Part budget z (packet m) := by
  intro n d g
  obtain ⟨_,rfl,u⟩ := packetRed d
  simp only [packet,w,nodes,nodesRen] at g
  exact sApp (sApp (fun e => by cases e) (fun e => by cases e)) (safeW (p u (by omega)))

theorem jFresh {M Z : T (Option A)} (d : Red (J (lift c) M) Z)
    (p : ∀ ⦃U⦄, Red M U → nodes U < nodes Z → Safe none U) : Safe none Z := by
  obtain ⟨b,rfl,u⟩ := Shorten.binder d
  have t : Clean (some (none : Option A)) (lift (lift c)) (var none) := by
    refine ⟨Option A,Option.map some,lift c,var none,?_,?_,rfl⟩
    · intro i
      cases i <;> intro e <;> cases e
    · rw [←upVar,instLift,instSome]
  refine (totals (budget := nodes b) b (some none)).1 t
    (partVarApp (by intro e; cases e) (partW (partPacket ?_))) (.start (cleanG t 0)) u
    (Nat.le_refl _)
  intro n r g
  exact p r (by rw [nodes]; omega)

theorem tagPending {n : T (Option A)} (d : Below (tagged (lift c) (var none)) n) :
    Safe none n := by
  cases d with
  | app e u =>
    have f : Rigid (var (A := Option A) none) := by intro _ h; cases h; rfl
    cases f.eq u
    refine ⟨?_,.inl ⟨_,e.red⟩⟩
    have r := e.red
    rw [←wTrap] at r
    exact totalFresh _ (fun i a => by cases a) r

theorem tagSafe {Z : T (Option A)} (d : Red (tagged (lift c) (var none)) Z) :
    Safe none Z := by
  rcases Shorten.expose (.left (trapHead (lift c))) d with u | v
  · exact tagPending u
  rcases Shorten.expose (tagHead (lift c) (var none)) v with u | r
  · cases u with
    | app e p =>
      have f : Rigid (var (A := Option A) none) := by intro _ h; cases h; rfl
      cases f.eq p
      have g := Red.step (trapHead (lift c)).par e.red
      refine ⟨?_,.inl ⟨_,g⟩⟩
      rw [←wTrap] at g
      exact totalFresh _ (fun i a => by cases a) g
  · refine jFresh r ?_
    intro U e l
    exact tagSafe e
termination_by nodes Z

theorem supply {b : T (Option A)} (d : Adm (lam b)) : Safe none b := by
  obtain ⟨c,r⟩ := d
  rcases Shorten.expose (trapHead c) r with u | v
  · cases u
  obtain ⟨_,e,h⟩ := Shorten.binder v
  cases lam.inj e
  exact jFresh h (fun {_} g _ => tagSafe g)

theorem safePar (t : Safe z m) (g : Par m n) : Safe z n := by
  induction g with
  | var => exact t
  | app e _ u v =>
    rw [Safe] at t
    exact ⟨u t.1,t.2.imp (fun h => admRed h (.step e .refl)) (fun h => v h)⟩
  | lam _ u => exact u t
  | @root A a b m n e _ u v =>
    rw [Safe,Safe] at t
    have w := u t.1
    apply safeSub
    intro i
    cases i with
    | none =>
      exact t.2.imp (fun h => supply (admRed h (.step (.lam e) .refl))) (fun h => v h)
    | some i =>
      by_cases a : i = z
      · cases a; exact .inl w
      · exact .inr a

theorem safeRed (t : Safe z m) (h : Red m n) : Safe z n := by
  induction h with
  | refl => exact t
  | step g _ ih => exact ih (safePar t g)

#print axioms supply
#print axioms safeRed


/- An escaping call. The extra code u can itself contain z. -/
def D (c : Data A) := lam (J (lift c) (var none ·ₗ var none))
def K (c : Data A) := const (const (const (const (D c))))
def probe (c : Data A) (z : A) (u : T A) :=
  lam (var none ·ₗ w (K c) ·ₗ w (var z ·ₗ u) ·ₗ var none)
def Q (c : Data A) (z : A) (u : T A) := probe c z u ·ₗ probe c z u

theorem headProbe (c : Data A) (z : A) (u m : T A) :
    WeakHead.Head (probe c z u ·ₗ m) (m ·ₗ K c ·ₗ (var z ·ₗ u) ·ₗ m) := by
  apply fire
  simp only [sub,plug,w,cancel]
theorem skip (m n : T A) : WeakHead.Head (const m ·ₗ n) m := fire (cancel m n)
theorem toD (c : Data A) (z : A) (u : T A) :
    Path (probe c z u ·ₗ K c ·ₗ (var z ·ₗ u)) (D c) := by
  apply Path.step (.left (headProbe _ _ _ _))
  apply Path.step (.left (.left (.left (skip _ _))))
  apply Path.step (.left (.left (skip _ _)))
  exact .step (.left (skip _ _)) (.step (skip _ _) .refl)
theorem headD (c : Data A) (m : T A) :
    WeakHead.Head (D c ·ₗ m) (J c (m ·ₗ m)) := by
  apply fire
  simp only [jSub,unLift,sub,plug]
theorem qPath (c : Data A) (z : A) (u : T A) :
    Path (Q c z u) (J c (Q c z u)) :=
  .step (headProbe _ _ _ _) ((left (toD c z u) (probe c z u)).trans
    (.step (headD _ _) .refl))

theorem dNotAdm (e : Beta (D c) m) : ¬ Adm m := by
  intro t
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  obtain ⟨_,rfl,u⟩ := Shorten.binder p
  obtain ⟨_,g,h,_⟩ := jRead u (supply (admRed t q))
  obtain ⟨_,rfl,_⟩ := varArg g
  exact sLeft h rfl

variable {u v : T A}
theorem probeNotAdm (e : Beta (probe c z u) m) : ¬ Adm m := by
  apply noAdmOne (n := var z)
  exact zeroBeta (zeroApp (zeroApp (zeroApp (zeroVar z) _) _) _)
    ((headProbe c z u (var z)).par.sound.symm.trans (e.app .refl))

theorem probeRead (h : Red (probe c z u) Z) :
    ∃ k v, Z = lam (var none ·ₗ w k ·ₗ w (var z ·ₗ v) ·ₗ var none) ∧ Red u v := by
  obtain ⟨_,rfl,b⟩ := Shorten.binder h
  obtain ⟨_,_,rfl,l,d⟩ := zeroAppRed (zeroApp (zeroApp (zeroVar _) _) _) b
  have f : Rigid (var (A := Option A) none) := by intro _ t; cases t; rfl
  cases f.eq d
  obtain ⟨_,_,rfl,p,q⟩ := zeroAppRed (zeroApp (zeroVar _) _) l
  obtain ⟨_,rfl,r⟩ := varArg p
  obtain ⟨k,_,rfl⟩ := unrename _ r
  obtain ⟨_,g,rfl⟩ := unrename _ q
  obtain ⟨v,rfl,a⟩ := varArg g
  exact ⟨_,_,rfl,a⟩

theorem probeUnsafe (h : Red (probe c z u) Z) : ¬ Safe z Z := by
  intro t
  obtain ⟨_,_,rfl,_⟩ := probeRead h
  have q := sZero (sLeft (show Safe (some z) _ from t)) (zeroApp (zeroVar _) _)
  exact sLeft (dropSafe q) rfl

theorem probeAgree {e : Data A} (l : Red (probe c z u) Z) (r : Red (probe e z v) Z) :
    Beta u v := by
  obtain ⟨_,_,rfl,h⟩ := probeRead l
  obtain ⟨_,_,a,g⟩ := probeRead r
  have b := congrArg (sub (plug (lam (var none)))) (app.inj (app.inj (lam.inj a)).1).2
  simp only [w,cancel] at b
  cases (app.inj b).2
  exact h.sound.trans g.sound.symm

theorem qCases (h : Red (Q c z u) Z) :
    (∃ x y, Z = x ·ₗ y ∧ Red (probe c z u) y ∧ ¬ Adm x) ∨
    Red (J c (Q c z u)) Z := by
  rcases Shorten.expose (headProbe c z u (probe c z u)) h with d | l
  · cases d with | app p q => exact .inl ⟨_,_,rfl,q,probeNotAdm p.red.sound⟩
  obtain ⟨_,p,r⟩ := factor l
  obtain ⟨_,t⟩ := count p
  rcases cut (toD c z u) t with ⟨_,rfl,_,a⟩ | ⟨_,_,w⟩
  · cases r with
    | app e g => exact .inl ⟨_,_,rfl,g,dNotAdm (a.red.sound.symm.trans e.red.sound)⟩
  · right
    have eq := (WeakHead.Head.root (x := probe c z u)).det (headD c (probe c z u))
    rw [eq] at w
    exact (trRed w).trans r.red

theorem escape {Z : T A} (h : Red (Q c z u) Z) (t : Safe z Z) : False := by
  rcases qCases h with ⟨_,_,rfl,p,b⟩ | j
  · exact probeUnsafe p (sRight t b)
  · obtain ⟨n,d,g,l⟩ := jRead j t
    exact escape d g
termination_by nodes Z

theorem off (g : Safe z m) : ¬ Beta (Q c z u) m := by
  intro h
  obtain ⟨_,d,t⟩ := churchRosser.mp h
  exact escape d (safeRed g t)
#print axioms qPath
#print axioms escape
#print axioms off


/- Two-sided reading even with unrelated control packages, levels and
   wrapper programs. The right prints are safe, the left mark never is. -/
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
  obtain ⟨_,rfl,u⟩ := packetRed h
  exact t u (packetRead s)
theorem visibleWrap (t : Visible z X) (x : A) : Visible z (var x ·ₗ X) := by
  intro Z h s
  obtain ⟨_,rfl,u⟩ := varArg h
  exact t u (sZero s (zeroVar x))

theorem jMatch (t : Visible z X) (g : Good z e) (l : Red (J c X) Z) (r : Red (J e Y) Z) :
    ∃ n, Red X n ∧ Red Y n ∧ nodes n < nodes Z := by
  obtain ⟨b,rfl,u⟩ := Shorten.binder l
  obtain ⟨_,eq,w1⟩ := Shorten.binder r
  cases lam.inj eq
  have p := goodPrints (goodW g) (show Safe (some z) (var none) from fun e => by cases e)
  obtain ⟨_,d,f,h⟩ := (joint b (some z)).1
    (visibleWrap (visibleW (visiblePacket t)) none) p (.inl rfl) (.inl rfl) .nil u w1
  obtain ⟨_,rfl,s⟩ := varArg d
  obtain ⟨_,e,q⟩ := varArg f
  cases (app.inj e).2
  obtain ⟨_,y,rfl⟩ := unrename _ s
  have i := dropW _ _ q
  obtain ⟨_,rfl,dy⟩ := packetRed y
  obtain ⟨_,a,di⟩ := packetRed i
  cases packetInj a
  refine ⟨_,dy,di,?_⟩
  simp only [nodesRen,nodes,packet,w] at h ⊢
  omega

theorem qMeet {Z : T A} (g : Good z e)
    (l : Red (Q c z u) Z) (r : Red (Q e z v) Z) : Beta u v := by
  rcases qCases l with ⟨_,_,rfl,a,_⟩ | h
  · rcases qCases r with ⟨_,_,b,t,_⟩ | f
    · cases (app.inj b).2
      exact probeAgree a t
    · obtain ⟨_,d,_⟩ := Shorten.binder f
      cases d
  · rcases qCases r with ⟨_,_,rfl,_,_⟩ | f
    · obtain ⟨_,d,_⟩ := Shorten.binder h
      cases d
    · obtain ⟨_,x,y,k⟩ := jMatch (fun _ s => escape s) g h f
      exact qMeet g x y
termination_by nodes Z

theorem qInj (g : Good z e) (h : Beta (Q c z u) (Q e z v)) : Beta u v := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact qMeet g l r
#print axioms qInj


/- Close the equation without eta and instantiate the parameter. -/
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
theorem goodUse (c : Template) (g : Safe z m) : Good z (use c m) := by
  exact ⟨safeSub _ _ (fun _ => .inr g),safeSub _ _ (fun _ => .inr g),
    safeSub _ _ (fun _ => .inr g),safeSub _ _ (fun _ => .inr g)⟩

def operator (c : Template) : Closed :=
  lam (lam (J (use c (var none)) (var (some none) ·ₗ var none)))
def sol (c : Template) (u : Slot) := lam (Q c none u)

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
theorem fixedSol (c : Template) (u : Slot) : Fixed (operator c) (sol c u) :=
  (opStep _ _).trans (.lam ((betaJ _ (atFresh _)).trans (qPath _ _ _).red.sound.symm))
theorem solInj {c e : Template} (g : Good none e) {u v : Slot}
    (h : Beta (sol c u) (sol e v)) : Beta u v := qInj g (betaLam h)
theorem betaDrop (h : Beta (w m) (w n)) : Beta m n := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  obtain ⟨_,d,rfl⟩ := unrename _ u
  exact d.sound.trans (dropW _ _ v).sound.symm

theorem infinity {c : Template} (g : Good none c) : Infinite (operator c) := by
  exact ⟨fun i => sol c (w (witness i)),fun _ => fixedSol _ _,
    fun i j h => witnessDistinct i j (betaDrop (solInj g h))⟩
theorem parameterInfinite (c : Template) {a : Slot} (g : Safe none a) :
    Infinite (operator (use c a)) := infinity (goodUse c g)

def W (c : Template) : Slot :=
  lam (lam (tagged (use c (var (some none) ·ₗ var (some none)))
    (var none ·ₗ var (some (some none)))))
def self (c : Template) := W c ·ₗ W c
theorem tagUse (c : Template) (h : Safe z m) (t : T A) :
    Safe z (tagged (use c m) t) := by
  refine ⟨?_,.inl ⟨_,.refl⟩⟩
  rw [use,←trapSub]
  exact safeSub _ _ (fun _ => .inr h)
theorem selfSafe (c : Template) : Safe none (self c) := by
  have b : Safe none (W c) := by
    rw [W,Safe,Safe]
    apply tagUse
    exact sApp (fun e => by cases e) (fun e => by cases e)
  exact sApp b b
theorem selfUnroll (c : Template) :
    WeakHead.Head (self c)
      (lam (tagged (lift (use c (self c))) (var none ·ₗ var (some none)))) := by
  unfold self W
  apply fire
  simp only [tagged,sub,trapSub,useSub,up,plug,liftUse]
  rfl
theorem selfApply (c : Template) (n : Slot) :
    Beta (self c ·ₗ n) (tagged (use c (self c)) (n ·ₗ var none)) := by
  apply Beta.trans ((selfUnroll c).par.sound.app .refl)
  apply Beta.trans .root
  simp only [tagged,sub,trapSub,unLift,plug]
  exact .refl
theorem allPrograms (c : Template) (h : Closed) : Safe none (w h ·ₗ self c) :=
  sApp (safeFresh _ (fun i => nomatch i)) (selfSafe c)
theorem selfEscapes (c : Template) (u : Slot) (h : Closed) :
    ¬ Beta (Q (use c (self c)) none u) (w h ·ₗ self c) := off (allPrograms c h)
theorem selfInfinite (c : Template) : Infinite (operator (use c (self c))) :=
  parameterInfinite c (selfSafe c)
#print axioms selfApply
#print axioms selfEscapes
#print axioms selfInfinite


def feed (c : Template) : Slot :=
  lam (lam (tagged (use c (var (some none))) (var none ·ₗ var (some (some none)))))
theorem feedSafe (c : Template) : Safe none (feed c) := by
  rw [feed,Safe,Safe]
  apply tagUse
  intro e; cases e
theorem fpcInfinite (c : Template) (Y : Closed) :
    Infinite (operator (use c (w Y ·ₗ feed c))) :=
  parameterInfinite c (sApp (safeFresh _ (fun i => nomatch i)) (feedSafe c))

theorem openTag (c : Template) (t : Slot) :
    Beta (self c ·ₗ w (lam t)) (tagged (use c (self c)) t) :=
  (selfApply c _).trans (.app .refl (atFresh t))

theorem missingTag (c : Template) (u t : Slot) :
    ¬ Beta (Q (use c (self c)) none u) (tagged (use c (self c)) t) :=
  off (tagUse c (selfSafe c) t)
#print axioms fpcInfinite
#print axioms openTag
#print axioms missingTag
end FrontierResearch.ProtectedCalls


```
