# Terminal.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Payload
import FrontierResearch.Directed.Delay
import FrontierResearch.Flexible

/- Can a supplied unrelated list overlap a target stage?
   Extract the surviving back programs and indices even before operation
   on nonstandard states. Reuse literal controls and local lemmas from
   Charged.lean in this folder, without writing library output. -/
namespace FrontierResearch.Terminal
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
inductive Chain (s : Sources) (z : A) : T A → Prop where
  | start {r : Slot} : s r → Chain s z (embed z r)
  | more {m n : T A} : Chain s z m → Live m → Made s z n → Chain s z (m ·ₗ n)

def Atom (s : Sources) (z : A) (m : T A) := ∃ q, Chain s z q ∧ Red q m

inductive Surface (s : Sources) (z : A) : T A → Prop where
  | letter {i : A} : i ≠ z → Surface s z (var i)
  | funTerm {b : T (Option A)} : Made s (some z) b → Surface s z (lam b)
  | product {m n : T A} : Mark s z m → Mark s z n → Surface s z (m ·ₗ n)
  | opaqueCase {m : T A} : Atom s z m → Surface s z m


/- Work to an exact endpoint. A consumed argument always came from
   a syntactically generated term at the time of its head supply. -/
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

theorem surface {m Z : T A} {i : Nat} (t : Made s z m)
    (r : Trace i m Z) : Surface s z Z := by
  cases t with
  | name h =>
    cases r with
    | refl => exact .letter h
    | step d => cases d
  | base h => exact .opaqueCase ⟨_,.start h,trRed r⟩
  | bind d =>
    cases r with
    | refl => exact .funTerm d
    | step f => cases f
  | pair a b =>
    rcases splitApp r with ⟨_,rfl,d⟩ | ⟨w,j,k,f,g,l,h⟩
    · exact .product ⟨_,a,d⟩ (mark b)
    · have u := surface a l
      cases u with
      | funTerm e => exact surface (madeApply e b) h
      | opaqueCase v =>
        obtain ⟨_,q,e⟩ := v
        exact .opaqueCase ⟨_,.more q ⟨_,e⟩ b,(e.app .refl).trans
          (.step (Par.root (.refl _) (.refl _)) (trRed h))⟩
termination_by i

inductive StructureAt (s : Sources) (z : A) : T A → Prop where
  | letter {i : A} : i ≠ z → StructureAt s z (var i)
  | funTerm {b : T (Option A)} : Mark s (some z) b → StructureAt s z (lam b)
  | product {m n : T A} : Mark s z m → Mark s z n → StructureAt s z (m ·ₗ n)

theorem inspect (t : Mark s z m) : StructureAt s z m ∨ Atom s z m := by
  obtain ⟨_,g,h⟩ := t
  obtain ⟨_,p,r⟩ := WeakHead.factor h
  obtain ⟨_,u⟩ := count p
  cases surface g u with
  | letter a => cases r; exact .inl (.letter a)
  | funTerm d => cases r with | lam e => exact .inl (.funTerm ⟨_,d,e⟩)
  | product a b =>
    cases r with | app f g => exact .inl (.product (markRed a f.red) (markRed b g))
  | opaqueCase t =>
    obtain ⟨_,q,e⟩ := t
    exact .inr ⟨_,q,e.trans r.red⟩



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
theorem atomRed (t : Atom s z m) (h : Red m n) : Atom s z n := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,u,v.trans h⟩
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
def display (c : Data A) (P : T (Option A)) :=
  lam (item (lift c) (var none) 0 P)

/- Suffix of an arbitrary partially completed tail, ending in an
   untouched terminal at any state or in a bare variable. -/
variable {e : Data A} {b : T A}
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


/- Comparison at an arbitrary state of the two common back programs. -/
def put (c : Data A) (x : T A) : Data A := { c with t := x }
def back (c : Data A) (x : T A) := c.e ·ₗ (c.d ·ₗ x)
def atState (c : Data A) (a x M : T A) := item (put c x) a 0 M
theorem backStep (c : Data A) (a x : T A) :
    Red (G c a ·ₗ x) (atState c a (c.s ·ₗ x) (a ·ₗ back c x) ·ₗ (G c a ·ₗ x)) :=
  ((reachG c a).red.app .refl).trans (.step (finalG (put c x) a 0).par .refl)

theorem betaZeroApp (p : Zero m) (q : Zero n) (h : Beta (m ·ₗ X) (n ·ₗ Y)) :
    Beta m n ∧ Beta X Y := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  obtain ⟨_,l⟩ := Directed.Budget.count u
  obtain ⟨_,r⟩ := Directed.Budget.count v
  obtain ⟨_,_,rfl,i,j⟩ := inertApp l (fun e => p _ e)
  obtain ⟨_,_,g,c,d⟩ := inertApp r (fun e => q _ e)
  obtain ⟨rfl,rfl⟩ := app.inj g
  exact ⟨(erase i).sound.trans (erase c).sound.symm,(erase j).sound.trans (erase d).sound.symm⟩
theorem sameBack (h : Beta (G c a) (G e b)) (x : T A) :
    Beta (atState c a (c.s ·ₗ x) (a ·ₗ back c x))
      (atState e b (e.s ·ₗ x) (b ·ₗ back e x)) := by
  have t := (backStep c a x).sound.symm.trans ((h.app .refl).trans (backStep e b x).sound)
  exact (betaZeroApp (stageZero _ _ _ _ _) (stageZero _ _ _ _ _) t).1
theorem sameNext (h : Beta (G c a) (G e b)) (x : T A) : Beta (c.s ·ₗ x) (e.s ·ₗ x) :=
  (itemRead (sameBack h x)).2
theorem atEq (c : Data A) (a : T A) {x y : T A}
    (h : Beta x y) (i : Beta M N) : Beta (atState c a x M) (atState c a y N) :=
  .app (.app (.app .refl h) i) (.app .refl h)

theorem reset (h : Aligned c a k e b j) {x m : T A}
    (g : Beta (c.s ·ₗ x) (index c k)) (l : Beta (back c x) m) :
    Beta (item c a k (a ·ₗ m)) (item e b j (b ·ₗ back e x)) := by
  have f := (sameNext h.1 x).symm.trans (g.trans h.2)
  exact (atEq c a g.symm (.app .refl l.symm)).trans
    ((sameBack h.1 x).trans (atEq e b f .refl))
#print axioms sameNext
#print axioms reset

def Built (s : Sources) (z : A) (m : T A) := ∃ p, Made s z p ∧ Beta m p
theorem exactBuilt (t : Made s z m) : Built s z m := ⟨_,t,.refl⟩
theorem moveBuilt (g : Beta n m) (t : Built s z m) : Built s z n := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,u,g.trans v⟩
theorem appBuilt (t : Built s z m) (u : Built s z n) : Built s z (m ·ₗ n) := by
  obtain ⟨_,v,w⟩ := t
  obtain ⟨_,p,q⟩ := u
  exact ⟨_,.pair v p,.app w q⟩
theorem bindBuilt {b : T (Option A)} (t : Built s (some z) b) : Built s z (lam b) := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,.bind u,.lam v⟩
theorem constantBuild (m : T B) (r : B → T A) (g : ∀ i, Made s z (r i)) :
    Made s z (sub r m) := by
  induction m generalizing A with
  | var i => exact g i
  | app _ _ l h => exact .pair (l _ g) (h _ g)
  | lam _ t =>
    apply Made.bind
    apply t
    intro i
    cases i with
    | none => exact .name (by intro e; cases e)
    | some i => exact madeW (g _)
def pattern : Data (Option (Option (Option (Option Unit)))) :=
  ⟨var none,var (some none),var (some (some none)),var (some (some (some none)))⟩
def fields (c : Data A) (a : T A) : Option (Option (Option (Option Unit))) → T A
  | none => c.e
  | some none => c.s
  | some (some none) => c.d
  | some (some (some none)) => c.t
  | some (some (some (some _))) => a

theorem constructFG (p : Funded s z c) (u : Made s z a) (k : Nat) :
    Made s z (fAt c a k) ∧ Made s z (gAt c a k) := by
  have w : ∀ i, Made s z (fields c a i) := by
    rintro (_|_|_|_|_)
    · exact p.1
    · exact p.2.1
    · exact p.2.2.1
    · exact p.2.2.2
    · exact u
  let x : Option (Option (Option (Option Unit))) := some (some (some (some ())))
  have f := constantBuild (fAt pattern (var x) k) _ w
  have g := constantBuild (gAt pattern (var x) k) _ w
  rw [fSub] at f
  rw [gSub] at g
  exact ⟨f,g⟩

theorem frontStep (c : Data A) (a : T A) (k : Nat) (M R : T A) :
    Red (stage c a k M R)
      (stage c a k (a ·ₗ entry c k) (item c a (k+1) M ·ₗ R)) :=
  ((reachRow c a k M).red.app .refl).trans (.step (fire (fill _ _ _ _ _)).par .refl)
theorem restore (p : Funded s z c) (u : Made s z a) (k : Nat)
    (t : Built s z (item c a k M)) : Built s z (item c a 0 M) := by
  induction k with
  | zero => exact t
  | succ k ih =>
    obtain ⟨f,g⟩ := constructFG p u k
    apply ih
    apply moveBuilt (frontStep _ _ _ _ _).sound
    exact appBuilt (exactBuilt (.pair f (fundedEntry p u k))) (appBuilt t (exactBuilt g))
#print axioms restore


/- Bind the free parameter and leave the list consumer free. -/
abbrev Scope := Option (Option Empty)
abbrev Parent := T Scope
def hole : Scope := some none
def letter : Parent := var none
def hide : Scope → Option Scope
  | none => some none
  | some _ => none
def enclose (p : Parent) : Parent := lam (ren hide p)
theorem enclosed (p : Parent) : Made s hole (enclose p) := by
  apply Made.bind
  apply madeClean
  intro i
  cases i <;> intro e <;> cases e
theorem recover (p : Parent) : Beta (enclose p ·ₗ var hole) p := by
  apply Beta.trans .root
  rw [subRen]
  have e : (fun i : Scope => plug (var hole) (hide i)) = var := by
    funext i
    cases i with
    | none => rfl
    | some j => cases j with | none => rfl | some a => nomatch a
  rw [e,subId]; exact .refl

def raw (a : Slot) (d : Template) :=
  Beta (w a ·ₗ letter) (list (lift d) (letter ·ₗ var hole))
def packed (a : Slot) (d : Template) :=
  Beta (w a ·ₗ letter) (J (lift d) (letter ·ₗ var hole))
def input (z : A) (m : T A) : Scope → T A
  | none => m
  | some _ => var z
theorem inputW (z : A) (m : T A) (r : Slot) :
    sub (input z m) (w r) = embed z r := by rw [w,subRen]; rfl
theorem betaSub (t : Beta p q) (r : A → T B) : Beta (sub r p) (sub r q) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp t
  exact churchRosser.mpr ⟨_,u.map (fun h => h.subst (fun x => Par.refl (r x))),
    v.map (fun h => h.subst (fun x => Par.refl (r x)))⟩
theorem liftIsUse (d : Template) : lift d = use d (var hole) := by
  have t := liftUse d (var (A := Option Empty) none)
  rw [useVar] at t
  exact t

variable {a0 : Slot} {d0 c0 : Template} {v0 : Parent}
theorem atRaw (h : raw a0 d0) (z : A) (n : T A) :
    Beta (embed z a0 ·ₗ n) (list (use d0 (var z)) (n ·ₗ var z)) := by
  have t := betaSub h (input z n)
  rw [liftIsUse] at t
  simp only [listSub,useSub,sub,inputW,letter,hole,input] at t
  exact t
theorem atPacked (h : packed a0 d0) (z : A) (n : T A) :
    Beta (embed z a0 ·ₗ n) (J (use d0 (var z)) (n ·ₗ var z)) := by
  have t := betaSub h (input z n)
  rw [liftIsUse] at t
  simp only [jSub,useSub,sub,inputW,letter,hole,input] at t
  exact t

theorem betaList (c : Data A) (h : Beta m n) : Beta (list c m) (list c n) :=
  .lam (.app (.app .refl (.app .refl (betaW h))) .refl)
theorem rawBuild (h : raw a0 d0) (g : s a0) (p : Made s hole v0) (u : Parent) :
    Built s hole (item (lift d0) v0 0 (v0 ·ₗ u)) := by
  have f := atRaw h hole (enclose u)
  rw [←liftIsUse] at f
  have e := (f.trans (betaList _ (recover u))).app (Beta.refl (m := v0))
  exact ⟨_,.pair (.pair (.base g) (enclosed u)) p,(e.trans (listFire _ _ _).par.sound).symm⟩
theorem packedBuild (h : packed a0 d0) (g : s a0) (p : Made s hole v0) (u : Parent) :
    Built s hole (item (lift d0) v0 0 (v0 ·ₗ packet u)) := by
  have f := atPacked h hole (enclose u)
  rw [←liftIsUse] at f
  have e := (f.trans (betaJ _ (recover u))).app (Beta.refl (m := v0))
  exact ⟨_,.pair (.pair (.base g) (enclosed u)) p,(e.trans (listFire _ _ _).par.sound).symm⟩

def Reset (c : Template) :=
  ∀ (k : Nat) (X : Parent), ∃ x : Parent,
    Beta ((lift c).s ·ₗ x) (index (lift c) k) ∧ Beta (back (lift c) x) X
def Fits (c d : Template) (V : Parent) (k : Nat) := Aligned (lift c) letter k (lift d) V 0

theorem allImages (f : Funded s none c0) (t : Reset c0)
    (h : raw a0 d0) (g : s a0) (p : Made s hole v0) (a : Fits c0 d0 v0 k)
    (X : Slot) : Built s none (list c0 X) := by
  obtain ⟨x,l,r⟩ := t k (w X)
  apply bindBuilt
  apply restore (fundedW f) (show Made s hole letter from .name (by intro e; cases e)) k
  exact moveBuilt (reset a l r) (rawBuild h g p _)

theorem allJ (f : Funded s none c0) (t : Reset c0)
    (h : packed a0 d0) (g : s a0) (p : Made s hole v0) (a : Fits c0 d0 v0 k)
    (same : ∀ x : Parent, Beta (back (lift d0) x) (back (lift c0) x))
    (X : Slot) : Built s none (J c0 X) := by
  obtain ⟨x,l,r⟩ := t k (w (packet X))
  have b := (same x).trans r
  have h1 : w (packet X) = packet (w X) := by
    have e : ∀ {A B : Type} (r : A → T B) (m : T A),
        sub r (packet m) = packet (sub r m) := by
      intro A B r m
      simp only [packet,zero,sub,up,w,BohmSeed.shift]
    simp only [w,BohmSeed.renAsSub,e]
  rw [h1] at b
  apply bindBuilt
  apply restore (fundedW f) (show Made s hole letter from .name (by intro e; cases e)) k
  apply moveBuilt (reset a l r)
  apply moveBuilt (Beta.app (Beta.app .refl (.app .refl b)) .refl)
  exact packedBuild h g p _
#print axioms allImages
#print axioms allJ


/- A free supplier may be used beside the uniformly priced ones. -/
abbrev Ports := Template → Prop
variable {ports : Ports}
def CollisionFree (s : Sources) (ports : Ports) (z : A) (c : Data A) (a : T A) :=
  ∀ ⦃k d m⦄, ports d → Made s z m → ¬ Aligned c a k (use d (var z)) m 0

theorem Gsub (r : A → T B) (c : Data A) (a : T A) :
    sub r (G c a) = G (inst r c) (sub r a) :=
  (app.inj (gSub r c a 0)).1
theorem subAlign (h : Aligned c a k e b j) (r : A → T B) :
    Aligned (inst r c) (sub r a) k (inst r e) (sub r b) j := by
  have p := betaSub h.1 r
  have q := betaSub h.2 r
  rw [Gsub,Gsub] at p
  rw [indSub,indSub] at q
  exact ⟨p,q⟩
theorem clearLift (l : CollisionFree s ports z c a) :
    CollisionFree s ports (some z) (lift c) (w a) := by
  intro k d m u p h
  have b := subAlign h (plug I0)
  rw [unLift,w,cancel,useSub] at b
  exact l u (madeApply p madeI) b

theorem clearTail (l : CollisionFree s ports z c a) (f : Ends c a k o R)
    {d : Template} (u : ports d) (p : Made s z b)
    (v : Beta (stage c a k M R) (item (use d (var z)) b 0 N)) : False :=
  l u p (stageRead f (.start rfl) v).2

def Loose (ports : Ports) (z : A) (m : T A) :=
  ∃ (d : Template), ∃ N, ports d ∧ Beta m (list (use d (var z)) N)
def Sold (s : Sources) (ports : Ports) (z : A) (m : T A) :=
  ∃ (d : Template), ∃ b N, ports d ∧ Made s z b ∧ Beta m (item (use d (var z)) b 0 N)
def PriceOne (s : Sources) (Bnd : Nat) (z : A) (m : T A) :=
  ∃ (c : Data A), ∃ X, Funded s z c ∧ Made s z X ∧ Compare Bnd m (list c X)
def PriceTwo (s : Sources) (Bnd : Nat) (z : A) (m : T A) :=
  ∃ (c : Data A), ∃ a k M, Funded s z c ∧ Made s z a ∧ Made s z M ∧
    Compare (Bnd+1) m (item c a k M)

inductive Offer (s : Sources) (ports : Ports) (Bnd : Nat) (z : A) : T A → Prop where
  | priced {m : T A} : PriceOne s Bnd z m → Offer s ports Bnd z m
  | loose {m : T A} : Loose ports z m → Offer s ports Bnd z m
  | before {m : T A} : (∀ n, Live (m ·ₗ n)) →
    (∀ n, Made s z n → Offer s ports Bnd z (m ·ₗ n)) → Offer s ports Bnd z m

def Book (s : Sources) (ports : Ports) (Bnd : Nat) :=
  ∀ {A : Type} {z : A} {r : Slot}, s r → Offer s ports Bnd z (embed z r)

theorem priceApp (t : PriceOne s Bnd z m) (g : Made s z n) : PriceTwo s Bnd z (m ·ₗ n) := by
  obtain ⟨c,X,f,h,p⟩ := t
  have t1 : Compare Bnd (m ·ₗ n) (list c X ·ₗ n) := by
    obtain ⟨_,u,v⟩ := p
    exact ⟨_,Directed.Budget.map (fun x => x ·ₗ n) (fun d => .app d (.refl _)) u,v.app .refl⟩
  exact ⟨_,_,0,_,f,g,.pair g h,t1.right ⟨_,.more (listFire _ _ _).par .done,.refl⟩⟩
theorem sell (t : Loose ports z m) (g : Made s z n) : Sold s ports z (m ·ₗ n) := by
  obtain ⟨d,N,f,h⟩ := t
  exact ⟨_,_,_,f,g,(h.app .refl).trans (listFire _ _ _).par.sound⟩

theorem soldZero (t : PriceTwo s Bnd z m ∨ Sold s ports z m) : Zero m := by
  rcases t with ⟨_,_,_,_,_,_,_,g⟩ | ⟨_,_,_,_,_,g⟩
  · exact zeroBeta (stageZero _ _ _ _ _) g.sound.symm
  · exact zeroBeta (stageZero _ _ _ _ _) g.symm
theorem offers (r : Book s ports Bnd) (g : Chain s z m) :
    Offer s ports Bnd z m ∨ (PriceTwo s Bnd z m ∨ Sold s ports z m) := by
  induction g with
  | start d => exact .inl (r d)
  | more _ l t ih =>
    rcases ih with u | b
    · cases u with
      | before _ d => exact .inl (d _ t)
      | priced p => exact .inr (.inl (priceApp p t))
      | loose p => exact .inr (.inr (sell p t))
    · exact (noLiveZero l (soldZero b)).elim

theorem zeroBill (r : Book s ports Bnd) (t : Atom s z m) (g : Zero m) :
    PriceTwo s Bnd z m ∨ Sold s ports z m := by
  obtain ⟨_,a,d⟩ := t
  rcases offers r a with u | ⟨_,_,_,_,p,l,b,h⟩ | ⟨_,_,_,p,l,h⟩
  · have l := zeroBeta g d.sound.symm
    cases u with
    | before p => exact (noLiveZero (p I0) (zeroApp l _)).elim
    | priced f =>
      obtain ⟨_,_,_,_,j⟩ := f
      exact (zeroBeta l j.sound _ .refl).elim
    | loose f =>
      obtain ⟨_,_,_,j⟩ := f
      exact (zeroBeta l j _ .refl).elim
  · exact .inl ⟨_,_,_,_,p,l,b,h.left d⟩
  · exact .inr ⟨_,_,_,p,l,d.sound.symm.trans h⟩
theorem oneBill (r : Book s ports Bnd) (t : Atom s z m)
    (l : Live m) (v : Zero (m ·ₗ n)) : PriceOne s Bnd z m ∨ Loose ports z m := by
  obtain ⟨_,a,d⟩ := t
  rcases offers r a with h | b
  · cases h with
    | before p => exact (noLiveZero (p n) (zeroBeta v (d.sound.symm.app .refl))).elim
    | priced f =>
      obtain ⟨_,_,u,g,q⟩ := f
      exact .inl ⟨_,_,u,g,q.left d⟩
    | loose f =>
      obtain ⟨_,_,u,g⟩ := f
      exact .inr ⟨_,_,u,d.sound.symm.trans g⟩
  · exact (noLiveZero l (zeroBeta (soldZero b) d.sound)).elim
theorem oneList (r : Book s ports Bnd) (t : Atom s z m) (l : Live m) (v : Zero (m ·ₗ n)) :
    ∃ (c : Data A), ∃ N, Beta m (list c N) := by
  rcases oneBill r t l v with ⟨_,_,_,_,h⟩ | ⟨_,_,_,h⟩
  · exact ⟨_,_,h.sound⟩
  · exact ⟨_,_,h⟩
theorem thinAtom (r : Book s ports Bnd) (g : Thin m) (t : Atom s z m) : False := by
  have u : ∃ (c : Data A), ∃ a k M, Beta m (item c a k M) := by
    rcases zeroBill r t g.1 with ⟨_,_,_,_,_,_,_,h⟩ | ⟨_,_,_,_,_,h⟩
    · exact ⟨_,_,_,_,h.sound⟩
    · exact ⟨_,_,_,_,h⟩
  obtain ⟨_,_,_,_,v⟩ := u
  obtain ⟨_,l,h⟩ := churchRosser.mp v
  exact thinStage (thinRed g l) h


theorem thinStructure (e : Book s ports Bnd) (g : Thin m) (d : Mark s z m) :
    StructureAt s z m := (inspect d).resolve_right (thinAtom e g)
theorem pairThin (e : Book s ports Bnd) (g : Zero m) (d : Mark s z (m ·ₗ n)) :
    Mark s z m ∧ Mark s z n := by
  cases thinStructure e (thinApp g _) d with
  | product u v => exact ⟨u,v⟩
theorem noMark (e : Book s ports Bnd) (t : Mark s z (var z)) : False := by
  cases thinStructure e (thinVar z) t with
  | letter a => exact a rfl
theorem thinLam {b : T (Option A)} (e : Book s ports Bnd) (l : Thin b) (t : Atom s z (lam b)) :
    False := by
  obtain ⟨_,_,u⟩ := oneList e t ⟨_,.refl⟩ (zeroLam l.1 z)
  obtain ⟨_,w,v⟩ := churchRosser.mp u
  obtain ⟨_,rfl,i⟩ := Shorten.binder w
  obtain ⟨_,a,j⟩ := Shorten.binder v
  cases lam.inj a
  exact thinStage (thinRed l i) j
theorem peelLam {b : T (Option A)} (e : Book s ports Bnd) (l : Thin b)
    (t : Mark s z (lam b)) : Mark s (some z) b := by
  cases (inspect t).resolve_right (thinLam e l) with
  | funTerm u => exact u
theorem noOp (e : Book s ports Bnd) (r : Red (op c a k M) m) (t : Atom s z m) : False := by
  have l := liveBeta ⟨_,(reachRow c a k M).red⟩ r.sound
  have g : Zero (m ·ₗ I0) := zeroBeta (stageZero c a k M I0) (r.sound.app .refl)
  obtain ⟨d,X,b⟩ := oneList e t l g
  have q := (reachRow c a k M).red.sound.symm.trans (r.sound.trans b)
  obtain ⟨_,p,u⟩ := churchRosser.mp q
  obtain ⟨_,rfl,v⟩ := Shorten.binder p
  obtain ⟨_,eq,i⟩ := Shorten.binder u
  cases lam.inj eq
  exact notQuietList i (rowQuiet _ _ _ _ v)
#print axioms noOp
#print axioms thinLam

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


/- If an atom covers the whole stage, pay once and go directly to
   the selected wrapper by joint. At a split no atom can cover it. -/
theorem whole (d : M = X ∨ Has c a X k R) (h : Rounds i (stage c a k M R) Z)
    (t : PriceTwo s Bnd z Z) : Reach s z (i+(Bnd+1)) X := by
  obtain ⟨_,_,_,_,p,q,u,_,f,g⟩ := t
  exact (joint s _ _ z).1 p q d u .nil (append h f) g


theorem popEnd (t : Ends c a k o (item c a (k+1) M ·ₗ R)) : Ends c a k o R := by
  cases t with
  | step t => exact t


def ReadOne (s : Sources) (ports : Ports) (Bnd i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k M R X o}, CollisionFree s ports z c a → Ends c a k o R → (M = X ∨ Has c a X k R) →
    Rounds i (stage c a k M R) Z → Mark s z Z → Reach s z (i+(Bnd+1)) X
def ReadMany (s : Sources) (ports : Ports) (Bnd i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k R X o}, CollisionFree s ports z c a → Ends c a k o R → Has c a X k R → Rounds i R Z → Mark s z Z → Reach s z (i+(Bnd+1)) X
def LessOne (s : Sources) (ports : Ports) (Bnd i d : Nat) : Prop :=
  ∀ {B : Type} {y : B} {U : T B}, nodes U < d → ReadOne s ports Bnd i y U ∧ ReadMany s ports Bnd i y U

theorem priceAtOp (r : Book s ports Bnd) (ih : LessOne s ports Bnd i (nodes (V ·ₗ U)))
    (f : CollisionFree s ports z c a) (v : ViewI c a k i X V) (t : Mark s z V) : Reach s z (i+(Bnd+1)) X := by
  have g := (inspect t).resolve_right (noOp r (viewIRed v))
  cases v with
  | visible _ a =>
    cases g with
    | product _ q => exact reachPad ⟨_,a,q⟩ (by omega)
  | @pending b d =>
    rw [openRow] at d
    have l : nodes b < nodes (lam b ·ₗ U) := by simp only [nodes]; omega
    cases g with
    | funTerm q => exact reachDrop ((ih l).1 (clearLift f) (.step (.name rfl)) (.inr .first) d q)

theorem oneStage (r : Book s ports Bnd) (ih : LessOne s ports Bnd i (nodes Z)) :
    ReadOne s ports Bnd i z Z := by
  intro c a k M R X o clear te d e t
  rcases inspect t with g | h
  · obtain ⟨_,_,v,u,h,rfl,k1,w⟩ := pricedStage e
    cases g with
    | product a1 a2 =>
      rcases onLeft h d with rfl | b
      · exact priceAtOp r ih clear k1 a1
      · have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
        exact (ih l).2 clear (movedEnd h te) b w a2
  · rcases zeroBill r h (zeroBeta (stageZero _ _ _ _ _) (erase e).sound) with f | ⟨_,_,_,u,p,v⟩
    · exact whole d e f
    · exact (clearTail clear te u p ((erase e).sound.trans v)).elim

theorem oneTail (r : Book s ports Bnd) (ih : LessOne s ports Bnd i (nodes Z)) :
    ReadMany s ports Bnd i z Z := by
  intro c a k R X o clear te d e t
  cases d with
  | first =>
    obtain ⟨v,u,rfl,h,_⟩ := priceItem e
    have l : nodes v < nodes (v ·ₗ u) := by rw [nodes]; omega
    have g := pairThin r (zeroBeta (stageZero _ _ _ _ _) (erase h).sound) t
    exact (ih l).1 clear (.start rfl) (.inl rfl) h g.1
  | later b =>
    obtain ⟨v,u,rfl,h,g⟩ := priceItem e
    have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    have w := pairThin r (zeroBeta (stageZero _ _ _ _ _) (erase h).sound) t
    exact (ih l).2 clear (popEnd te) b g w.2

theorem singleCharge (r : Book s ports Bnd) (i : Nat) {A : Type} (Z : T A) (z : A) :
    ReadOne s ports Bnd i z Z ∧ ReadMany s ports Bnd i z Z := by
  have ih : LessOne s ports Bnd i (nodes Z) := by
    intro B y U h
    exact singleCharge r i U y
  exact ⟨oneStage r ih,oneTail r ih⟩
termination_by nodes Z

theorem charge {P : T (Option A)} (r : Book s ports Bnd)
    (clear : CollisionFree s ports (some z) (lift c) (var none))
    (h : Reach s z i (display c P)) : Reach s (some z) (i+(Bnd+1)) P := by
  obtain ⟨_,u,t⟩ := h
  rcases inspect t with g | a
  · obtain ⟨_,rfl,h⟩ := binder u
    cases g with | funTerm f => exact (singleCharge r i _ _).1 clear (.start rfl) (.inl rfl) h f
  · have l := liveBeta ⟨_,(Red.refl : Red (display c P) _)⟩ (erase u).sound
    have w : Zero (display c P ·ₗ var z) := zeroLam (stageZero _ _ _ _ _) _

    have g : Made s (some z) (var none) := .name (by intro e; cases e)
    rcases oneBill r a l (zeroBeta w ((erase u).sound.app .refl)) with
      ⟨_,_,p,m,_,b,f⟩ | ⟨d,N,f,v⟩
    · obtain ⟨_,rfl,k⟩ := binder (append u b)
      obtain ⟨_,eq,j⟩ := Shorten.binder f
      cases lam.inj eq
      exact reachPad ((joint s _ _ _).1 (fundedW p) g (.inl rfl)
        (.pair g (madeW m)) .nil k j) (by omega)
    · have h := itemRead (betaLam ((erase u).sound.trans v))
      rw [liftUse] at h
      exact (clear f g h).elim
#print axioms singleCharge
#print axioms charge


/- Costly family with two independent inputs. The target controls
   are c(C). At a variable label z, the delay cannot disappear.
   At label I the whole term is generated. -/
namespace Vary
open Directed.Delay (half seed chain suspend Tick tick point call
  suspendNormal halfNormal codeNormal seedNormal unfoldPoint restart strip chainRed)
def inside (c : Template) (p x y : T A) :=
  display (use c x) (w p ·ₗ w x ·ₗ w y ·ₗ var none)
def output (c : Template) (p x y : T A) :=
  lam (var none ·ₗ packet (w (inside c p x y)))
def lastInput (c : Template) (p x : T A) :=
  lam (output c (w p) (w x) (var none))
def feed (c : Template) (p : T A) := lam (lastInput c (w p) (var none))
def turn (c : Template) : Closed := lam (feed c (var none))
def later (c : Template) (h : Nat) := Directed.Delay.point h (turn c)
def start (c : Template) (h : Nat) := half h ·ₗ seed h ·ₗ Directed.Delay.code (turn c)
def solution (c : Template) (h : Nat) (x y : Slot) := inside c (w (later c h)) x y
def part (m : Closed) (x y : Slot) := w (w m) ·ₗ w x ·ₗ w y
def callAt (m : Closed) (x y : Slot) := part m x y ·ₗ letter

theorem dispSub (c : Data A) (p : T (Option A)) (r : A → T B) :
    sub r (display c p) = display (inst r c) (sub (up r) p) := by
  simp only [display,item,stage,op,sub,fSub,gSub,instLift,up]
theorem insideSub (c : Template) (p x y : T A) (r : A → T B) :
    sub r (inside c p x y) = inside c (sub r p) (sub r x) (sub r y) := by
  simp only [inside,dispSub,useSub,sub,w,BohmSeed.shift,up]
theorem insideW (c : Template) (p x y : T A) :
    w (inside c p x y) = inside c (w p) (w x) (w y) := by
  simp only [w,BohmSeed.renAsSub,insideSub]
theorem packetSub (r : A → T B) (m : T A) :
    sub r (packet m) = packet (sub r m) := by simp only [packet,zero,sub,up,w,BohmSeed.shift]
theorem packetW (m : T A) : w (packet m) = packet (w m) := by
  simp only [w,BohmSeed.renAsSub,packetSub]
theorem outSub (c : Template) (p x y : T A) (r : A → T B) :
    sub r (output c p x y) = output c (sub r p) (sub r x) (sub r y) := by
  simp only [output,sub,packetSub,w,BohmSeed.shift,insideSub,up]
theorem lastSub (c : Template) (p x : T A) (r : A → T B) :
    sub r (lastInput c p x) = lastInput c (sub r p) (sub r x) := by
  simp only [lastInput,sub,outSub,w,BohmSeed.shift,up]
theorem feedSub (c : Template) (p : T A) (r : A → T B) :
    sub r (feed c p) = feed c (sub r p) := by
  simp only [feed,sub,lastSub,w,BohmSeed.shift,up]
theorem feedW (c : Template) (p : T A) : w (feed c p) = feed c (w p) := by
  simp only [w,BohmSeed.renAsSub,feedSub]

theorem turnHead (c : Template) (p : Closed) :
    WeakHead.Head (turn c ·ₗ p) (feed c p) := by
  apply fire
  rw [feedSub]
  rfl
theorem feedHead (c : Template) (p x : T A) :
    WeakHead.Head (feed c p ·ₗ x) (lastInput c p x) := by
  apply fire
  rw [lastSub,w,cancel]; rfl
theorem lastHead (c : Template) (p x y : T A) :
    WeakHead.Head (lastInput c p x ·ₗ y) (output c p x y) := by
  apply fire
  simp only [outSub,w,cancel,sub,plug]
theorem outHead (c : Template) (p x y u : T A) :
    WeakHead.Head (output c p x y ·ₗ u) (u ·ₗ packet (inside c p x y)) := by
  apply fire
  rw [sub,packetSub,w,cancel]; rfl
theorem redW (t : Red m n) : Red (w m) (w n) :=
  t.map (fun d => d.rename some)
theorem runPart {c : Template} {h : Nat} {m : Closed}
    (d : Red m (turn c ·ₗ later c h)) (x y : Slot) :
    Red (part m x y) (output c (w (w (later c h))) (w x) (w y)) := by
  have q := redW (redW (d.trans (.step (turnHead _ _).par .refl)))
  rw [feedW,feedW] at q
  exact ((q.app .refl).app .refl).trans
    (.step (.app (feedHead _ _ _).par (.refl _)) (.step (lastHead _ _ _ _).par .refl))
theorem run {c : Template} {h : Nat} {m : Closed}
    (d : Red m (turn c ·ₗ later c h)) (x y : Slot) :
    Red (callAt m x y) (letter ·ₗ packet (w (solution c h x y))) := by
  rw [solution,insideW]
  exact ((runPart d x y).app .refl).trans (.step (outHead _ _ _ _ _).par .refl)
theorem exposeX (c : Template) (h : Nat) (x y : Slot) :
    solution c h x y = display (use c x) (callAt (later c h) x y) := rfl
theorem unfoldX (c : Template) (h : Nat) (x y : Slot) :
    Red (solution c h x y) (J (use c x) (solution c h x y)) := by
  have e := run (c := c) (h := h) (m := later c h) (unfoldPoint _ _) x y
  rw [←packetW] at e
  exact .lam (.app (.app .refl e) .refl)
theorem fixedX (c : Template) (h : Nat) (x y : Slot) :
    Fixed (operator (use c x)) (lam (solution c h x y)) :=
  (opStep _ _).trans (.lam ((betaJ _ (atFresh _)).trans (unfoldX _ _ _ _).sound.symm))
#print axioms fixedX


variable {c : Template} {h : Nat} {x y : Slot}
theorem untouched (r : Book s ports Bnd) {m : Closed}
    (d : Red m (turn c ·ₗ later c h)) (e : Mark s hole (callAt m x (var none))) : False := by
  rcases inspect e with v | a
  · cases v with
    | product p _ =>
      rcases inspect p with f | q
      · cases f with | product _ g => exact noMark r g
      · exact thinLam r (thinApp (zeroVar _) _) (atomRed q (runPart d _ _))
  · exact thinAtom r (thinApp (zeroVar _) _) (atomRed a (run d _ _))

theorem march {m n : Closed} (t : Tick m n) {p : Parent}
    (l : Par (callAt m x (var none)) p) :
    ∃ y, Par x y ∧ (p = callAt m y (var none) ∨ p = callAt n y (var none)) := by
  cases l with
  | app e g =>
    cases g
    unfold part at e
    cases e with
    | app a j =>
      cases j
      generalize f : w (w m) = z at a
      cases a with
      | app u v =>
        rw [←f] at u
        obtain ⟨_,d,rfl⟩ := unrenameStep _ u
        obtain ⟨_,r,rfl⟩ := unrenameStep _ d
        obtain ⟨_,p,rfl⟩ := unrenameStep _ v
        rcases t.2 _ r with rfl | rfl
        · exact ⟨_,p,.inl rfl⟩
        · exact ⟨_,p,.inr rfl⟩
      | root =>
        have q := t.1
        cases m <;> cases f
        cases q

theorem takeTick (r : Book s ports Bnd) {m n : Closed} (t : Tick m n)
    (u : Red m (turn c ·ₗ later c h)) (d : Reach s hole i (callAt m x (var none))) :
    ∃ j y, i = j+1 ∧ Red x y ∧ Reach s hole j (callAt n y (var none)) := by
  induction i generalizing x with
  | zero =>
    obtain ⟨_,q,e⟩ := d
    cases q
    exact (untouched r u e).elim
  | succ k ih =>
    obtain ⟨_,q,e⟩ := d
    cases q with
    | more l j =>
      obtain ⟨y,f,g⟩ := march t l
      rcases g with rfl | rfl
      · obtain ⟨_,_,a,b,g⟩ := ih ⟨_,j,e⟩
        exact ⟨k,_,rfl,.step f b,reachPad g (by omega)⟩
      · exact ⟨k,_,rfl,.step f .refl,_,j,e⟩

def runner (c : Template) (h k : Nat) :=
  chain k (suspend k (half h)) ·ₗ seed h ·ₗ Directed.Delay.code (turn c)
theorem toTurn (c : Template) (h k : Nat) : Red (runner c h k) (turn c ·ₗ later c h) :=
  Red.trans (.app (.app (strip k (half h)) .refl) .refl) (restart h (turn c))

theorem spend (r : Book s ports Bnd) {i k : Nat}
    (d : Reach s hole i (callAt (runner c h k) x (var none))) :
    ∃ j y, i = j+k ∧ Red x y ∧ Reach s hole j (callAt (start c h) y (var none)) := by
  induction k generalizing i x with
  | zero => exact ⟨_,_,rfl,.refl,d⟩
  | succ k ih =>
    have step : Tick (runner c h (k+1)) (runner c h k) :=
      (((tick (suspendNormal k (halfNormal h))).spine k).arg (seedNormal h)).arg (codeNormal (turn c))
    obtain ⟨j,y,l,v,w⟩ := takeTick r step (toTurn c h (k+1)) d
    obtain ⟨a,_,p,u,t⟩ := ih w
    exact ⟨_,_,by omega,v.trans u,t⟩


theorem reachAdvance (d : Reach s z i m) (t : Red m n) : Reach s z i n := by
  obtain ⟨_,p,q⟩ := d
  obtain ⟨_,l,g⟩ := rectangle p t
  exact ⟨_,l,markRed q g⟩
theorem reachApp (r : Book s ports Bnd) (g : Zero m)
    (d : Reach s z i (m ·ₗ n)) : Reach s z i n := by
  obtain ⟨_,p,t⟩ := d
  obtain ⟨_,_,rfl,l,u⟩ := inertApp p (fun e => g _ e)
  exact ⟨_,u,(pairThin r (zeroBeta g (erase l).sound) t).2⟩
theorem reachPack (r : Book s ports Bnd) (d : Reach s z i (packet m)) : Reach s z i m := by
  obtain ⟨_,p,t⟩ := d
  obtain ⟨_,rfl,u⟩ := binder p
  have g := zeroApp (zeroVar none) (zero : T (Option A))
  have b := peelLam r (thinRed (thinApp g _) (erase u)) t
  exact reachDrop (reachApp r g ⟨_,u,b⟩)


theorem spent (r : Book s ports Bnd)
    (d : Reach s hole i (callAt (later c h) x (var none))) :
    ∃ j y, i = j+h ∧ Red x y ∧ Reach s none j (solution c h y (var none)) := by
  obtain ⟨j,y,t,p,u⟩ := spend (c := c) (h := h) (k := h) r d
  have g := reachAdvance u (run (c := c) (h := h) (restart _ _) _ _)
  exact ⟨_,_,t,p,reachDrop (reachPack r (reachApp r (zeroVar none) g))⟩

theorem sameTemplate (c : Template) (k : Nat) (f : Red x y) :
    Aligned (lift (use c x)) letter k (lift (use c y)) letter k := by
  induction f with
  | refl => exact ⟨.refl,.refl⟩
  | @step p q _ g _ ih =>
    let r : Option Empty → Slot := fun _ => p
    let u : Option Empty → Slot := fun _ => q
    have d : ∀ i, Par (r i) (u i) := fun _ => g
    have t := (Par.refl (G (lift c) letter)).subst (upPar d)
    have v := (Par.refl (index (lift c) k)).subst (upPar d)
    rw [Gsub,Gsub,instLift,instLift] at t
    rw [indSub,indSub,instLift,instLift] at v
    exact ⟨t.sound.trans ih.1,v.sound.trans ih.2⟩

theorem clearRed (f : CollisionFree s ports hole (lift (use c x)) letter) (e : Red x y) :
    CollisionFree s ports hole (lift (use c y)) letter := by
  intro k d m u p h
  have t := sameTemplate c k e
  exact f (k := k) u p ⟨t.1.trans h.1,t.2.trans h.2⟩

theorem escape (r : Book s ports Bnd) (g : Bnd+1 < h) {i : Nat} {x : Slot}
    (f : CollisionFree s ports hole (lift (use c x)) letter)
    (d : Reach s none i (solution c h x (var none))) : False := by
  obtain ⟨j,y,a,e,t⟩ := spent r (charge r f d)
  exact escape r g (clearRed f e) t
termination_by i
decreasing_by omega

theorem outside (r : Book s ports Bnd) (g : Bnd+1 < h)
    (f : CollisionFree s ports hole (lift (use c x)) letter)
    (t : Built s none (solution c h x (var none))) : False := by
  obtain ⟨_,u,v⟩ := t
  obtain ⟨_,l,p⟩ := churchRosser.mp v
  obtain ⟨_,k⟩ := Directed.Budget.count l
  exact escape r g f ⟨_,k,_,u,p⟩
#print axioms spent
#print axioms outside


def family (c : Template) (h : Nat) (x : Slot) : Closed :=
  lam (lam (inside c (ren (Option.map some) (w (later c h)))
    (ren (Option.map some) x) (var (some none) ·ₗ var none)))
theorem familyStep (c : Template) (h : Nat) (x : Slot) (q : Closed) :
    Beta (family c h x ·ₗ q) (lam (solution c h x (w q ·ₗ var none))) := by
  apply Beta.trans .root
  simp only [sub,insideSub,Stages.dropOuter,up,plug]
  exact .refl

theorem betaLabel (c : Template) (h : Nat) (x : Slot) {u v : Slot} (g : Beta u v) :
    Beta (solution c h x u) (solution c h x v) :=
  .lam (.app (.app .refl (.app (.app .refl (betaW g)) .refl)) .refl)
theorem familyFixed (c : Template) (h : Nat) (x : Slot) (q : Closed) :
    Fixed (operator (use c x)) (family c h x ·ₗ q) := by
  have t := familyStep c h x q
  exact (.trans (.app .refl t) ((fixedX c h x _).trans t.symm) : Beta _ _)

theorem madeSol (c : Template) (h : Nat) (g : Made s none x) (t : Made s none y) :
    Made s none (solution c h x y) := by
  have b : Made s hole letter := .name (by intro e; cases e)
  obtain ⟨p,q⟩ := constructFG (fundedW (fundedUse c g)) b 0
  have v : Made s none (w (later c h)) := madeClean _ (fun i => nomatch i)
  exact .bind (.pair (.pair p (.pair (.pair (.pair (madeW v) (madeW g)) (madeW t)) b)) q)

theorem vary (r : Book s ports Bnd) (g : Made s none x)
    (f : CollisionFree s ports hole (lift (use c x)) letter) :
    Infinite (operator (use c x)) := by
  apply Classical.byContradiction
  intro u
  obtain ⟨v,p⟩ := Flexible.finite u
  let h := Bnd+2
  have t (q : Closed) :
      Beta (family c h x ·ₗ v) (family c h x ·ₗ q) :=
    p _ q (familyFixed c h x v) (familyFixed c h x q)
  have l := (familyStep c h x ident).symm.trans
    ((t ident).symm.trans ((t (const ident)).trans (familyStep _ _ _ _)))
  have a : Beta (w ident ·ₗ var none) (var none) := .root
  have b : Beta (w (const ident) ·ₗ var none) I0 := by
    exact .root
  have k := (betaLabel c h x a).symm.trans ((betaLam l).trans (betaLabel _ _ _ b))
  exact outside r (h := h) (Nat.lt_succ_self _) f ⟨_,madeSol c h g madeI,k⟩
#print axioms vary
end Vary

def BindsAll (s : Sources) (c : Template) :=
  ∀ (u v : Slot), Built s none u → Built s none v →
    Beta u (J c u) → Beta v (J c v) → Beta u v
def Access (s : Sources) (c : Template) (d : Template) :=
  ∃ a : Slot, s a ∧ (raw a d ∨ (packed a d ∧
    ∀ x : Parent, Beta (back (lift d) x) (back (lift c) x)))
def Meets (s : Sources) (ports : Ports) (c : Template) :=
  ∃ (d : Template), ∃ k m, ports d ∧ Made s hole m ∧ Fits c d m k

theorem completeImages (f : Funded s none c0) (t : Reset c0)
    (a : ∀ d, ports d → Access s c0 d)
    (m : Meets s ports c0) (u : Slot) : Built s none (J c0 u) := by
  obtain ⟨d,k,v,g,p,l⟩ := m
  obtain ⟨_,q,o⟩ := a d g
  rcases o with o | ⟨o,w⟩
  · exact allImages f t o q p l (packet u)
  · exact allJ f t o q p l w u

def showAt (x : Closed) := w x ·ₗ var none
theorem displayFixed {x : Closed} (f : Fixed (operator c0) x) :
    Beta x (lam (showAt x)) ∧ Beta (showAt x) (J c0 (showAt x)) := by
  have a := f.symm.trans (opStep _ _)
  have b : Beta (showAt x) (J c0 (showAt x)) :=
    ((betaW a).app .refl).trans (atFresh _)
  exact ⟨a.trans (.lam b.symm),b⟩

theorem singleton (j : BindsAll s c0)
    (f : ∀ u, Built s none (J c0 u)) : Unique (operator c0) := by
  have g := pointFixed (operator c0)
  obtain ⟨a,b⟩ := displayFixed g
  refine ⟨_,g,?_⟩
  intro y h
  obtain ⟨p,q⟩ := displayFixed h
  exact p.trans ((Beta.lam (j _ _ (moveBuilt q (f _)) (moveBuilt b (f _)) q b)).trans a.symm)

theorem notMeet (g : ¬ Meets s ports c0) :
    CollisionFree s ports hole (lift c0) letter := by
  intro k d m u p h
  rw [←liftIsUse] at h
  exact g ⟨_,_,_,u,p,h⟩

theorem dichotomy {x : Slot} (r : Book s ports Bnd) (p : Made s none x)
    (t : Reset (use c0 x)) (a : ∀ d, ports d → Access s (use c0 x) d)
    (j : BindsAll s (use c0 x)) :
    Unique (operator (use c0 x)) ∨ Infinite (operator (use c0 x)) := by
  by_cases h : Meets s ports (use c0 x)
  · exact .inl (singleton j (completeImages (fundedUse _ p) t a h))
  · exact .inr (Vary.vary r p (notMeet h))
#print axioms singleton
#print axioms dichotomy


/- Direct instance for two sources, including a uniform fixed-value
   supplier and one source with arbitrary data independent of the call. -/
namespace Pair
def src (u v : Slot) : Sources := fun r => r = u ∨ r = v
def port (d : Template) : Ports := fun e => e = d
def mix (u v : Slot) := lam (var none ·ₗ w u ·ₗ w v)
def Uniform (u : Slot) (c : Template) :=
  Beta (w u ·ₗ letter) (J (lift c) (w u ·ₗ letter))
theorem subPrice (t : Compare i m n) (f : A → T B) :
    Compare i (sub f m) (sub f n) := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,Directed.Budget.map _ (fun h => h.subst (fun x => Par.refl (f x))) u,
    v.map (fun h => h.subst (fun x => Par.refl (f x)))⟩
variable {u v : Slot}
theorem inMix (u v : Slot) : Made (src u v) none (mix u v) := by
  have a : Made (src u v) none (embed (A := Option Empty) none u) := .base (.inl rfl)
  have b : Made (src u v) none (embed (A := Option Empty) none v) := .base (.inr rfl)
  rw [embedZ] at a b
  exact .bind (.pair (.pair (.name (by intro h; cases h)) (madeW a)) (madeW b))
theorem fresh (t : Compare i (w u ·ₗ letter)
    (J (lift (use c0 (mix u v))) (w u ·ₗ letter))) (z : A) (m : T A) :
    Compare i (embed z u ·ₗ m)
      (J (use c0 (embed z (mix u v))) (embed z u ·ₗ m)) := by
  have g := subPrice t (input z m)
  simp only [sub,jSub,liftUse,useSub,inputW,letter,input] at g
  exact g
theorem book (h : Uniform u (use c0 (mix u v))) (l : raw v d0 ∨ packed v d0) :
    ∃ b, Book (src u v) (port d0) b := by
  obtain ⟨b,t⟩ := compareIff.mp h
  refine ⟨b,?_⟩
  intro A z r w
  have a : Made (src u v) z (embed z u) := .base (.inl rfl)
  have m : Made (src u v) z (embed z (mix u v)) := by
    apply madeSub (inMix u v) (fun _ => var z) rfl
    intro x g; cases x with
    | none => exact (g rfl).elim
    | some a => nomatch a
  rcases w with g | g
  · subst r
    apply Offer.before
    · intro n
      exact liveBeta ⟨_,.refl⟩ (fresh t z n).sound.symm
    · intro n g
      exact .priced ⟨_,_,fundedUse c0 m,madePacket (.pair a g),fresh t z n⟩
  · subst r
    have f (n : T A) : Loose (port d0) z (embed z v ·ₗ n) := by
      rcases l with l | l
      · exact ⟨_,_,rfl,atRaw l z n⟩
      · exact ⟨_,_,rfl,atPacked l z n⟩
    apply Offer.before
    · intro n
      obtain ⟨_,_,_,p⟩ := f n
      exact liveBeta ⟨_,.refl⟩ p.symm
    · exact fun n _ => .loose (f n)

theorem incompatible (h : Uniform u (use c0 (mix u v))) (l : raw v d0 ∨ packed v d0)
    {x : Parent} (t : ¬ Beta ((lift (use c0 (mix u v))).s ·ₗ x) ((lift d0).s ·ₗ x)) :
    Infinite (operator (use c0 (mix u v))) := by
  obtain ⟨_,p⟩ := book h l
  apply Vary.vary p (inMix u v)
  apply notMeet
  rintro ⟨d,k,m,rfl,_,a⟩
  exact t (sameNext a.1 x)

theorem mixed (h : Uniform u (use c0 (mix u v)))
    (l : raw v d0 ∨ (packed v d0 ∧
      ∀ x : Parent, Beta (back (lift d0) x) (back (lift (use c0 (mix u v))) x)))
    (t : Reset (use c0 (mix u v))) (j : BindsAll (src u v) (use c0 (mix u v))) :
    Unique (operator (use c0 (mix u v))) ∨ Infinite (operator (use c0 (mix u v))) := by
  have l' : raw v d0 ∨ packed v d0 := l.imp_right And.left
  obtain ⟨_,p⟩ := book h l'
  apply dichotomy p (inMix u v) t _ j
  intro d a
  change d = d0 at a; subst d
  exact ⟨v,.inr rfl,l⟩
#print axioms book
#print axioms incompatible
#print axioms mixed
end Pair


/- Realization of Reset and a sibling with front and successor swapped.
   Their initial states need not be normal or generated. -/
namespace Triple
def kt (x : T A) := lam (w x)
theorem ktSub (r : A → T B) (x : T A) : sub r (kt x) = kt (sub r x) := by
  simp only [kt, sub, w, BohmSeed.shift]
theorem ktApp (x y : T A) : Beta (kt x ·ₗ y) x := by
  apply Beta.trans .root
  rw [w,cancel]; exact .refl
def a1 : T A := lam (kt (kt (var none)))
def a2 : T A := kt (lam (kt (var none)))
def a3t : T A := kt (kt I0)
def proj (u : T A) := lam (var none ·ₗ w u)
def triple (u v t : T A) := lam (var none ·ₗ w u ·ₗ w v ·ₗ w t)
def new1 : T A := lam (triple I0 (var none ·ₗ a3t) I0)
def new2 : T A := lam (triple (var none ·ₗ a3t) I0 I0)
def straight (u : T A) : Data A := ⟨proj a2,proj a1,new1,u⟩
def perm (u : T A) : Data A := ⟨proj a1,proj a2,new2,u⟩
theorem test (x y t q : T A) :
    Beta (proj q ·ₗ triple x y t) (q ·ₗ x ·ₗ y ·ₗ t) := by
  apply Beta.trans .root
  simp only [sub,plug,w,cancel]
  apply Beta.trans .root
  simp only [sub,plug,w,cancel]
  exact .refl
theorem take1 (x y t : T A) :
    Beta (proj a1 ·ₗ triple x y t) x := by
  apply Beta.trans (test _ _ _ _)
  have f : Beta (a1 ·ₗ x) (kt (kt x)) := by
    apply Beta.trans .root
    simp only [ktSub,sub,plug]
    exact .refl
  exact ((f.app .refl).app .refl).trans (((ktApp _ y).app .refl).trans (ktApp _ t))
theorem take2 (x y t : T A) :
    Beta (proj a2 ·ₗ triple x y t) y := by
  apply Beta.trans (test _ _ _ _)
  apply Beta.trans (((ktApp _ x).app .refl).app .refl)
  have f : Beta (lam (kt (var none)) ·ₗ y) (kt y) := by
    apply Beta.trans .root
    simp only [ktSub,sub,plug]
    exact .refl
  exact (f.app .refl).trans (ktApp _ t)
theorem take3 (x y t : T A) :
    Beta (triple x y t ·ₗ a3t) t := by
  apply Beta.trans .root
  simp only [sub,plug,w,cancel]
  exact (((ktApp _ x).app .refl).app .refl).trans
    (((ktApp _ y).app .refl).trans .root)
theorem tripleSub (r : A → T B) (x y t : T A) :
    sub r (triple x y t) = triple (sub r x) (sub r y) (sub r t) := by
  simp only [triple,sub,up,w,BohmSeed.shift]
theorem back1 (u x : T A) : Beta (back (straight u) x) (x ·ₗ a3t) := by
  have p : Beta (new1 ·ₗ x) (triple I0 (x ·ₗ a3t) I0) := by
    apply Beta.trans .root
    rw [tripleSub]; exact .refl
  exact (Beta.app .refl p).trans (take2 _ _ _)
theorem back2 (u x : T A) : Beta (back (perm u) x) (x ·ₗ a3t) := by
  have p : Beta (new2 ·ₗ x) (triple (x ·ₗ a3t) I0 I0) := by
    apply Beta.trans .root
    rw [tripleSub]; exact .refl
  exact (Beta.app .refl p).trans (take1 _ _ _)
theorem possible (u : Slot) : Reset (straight u) := by
  intro k X
  let t := index (lift (straight u)) k
  exact ⟨triple t I0 X,take1 _ _ _,(back1 (w u) _).trans (take3 _ _ _)⟩
theorem wrong (u v : Slot) :
    ¬ Beta ((lift (straight u)).s ·ₗ triple I0 zero I0)
      ((lift (perm v)).s ·ₗ triple I0 zero I0) := by
  intro g
  have p := (take1 _ _ _).symm.trans (g.trans (take2 _ _ _))
  have e : Beta (var (A := Option Scope) none) (lam (var none)) := betaLam p
  exact zeroBeta (zeroVar _) e _ .refl

theorem swap {u v t : Slot} (h : Pair.Uniform u (use (straight t) (Pair.mix u v)))
    {y : Slot} (l : raw v (perm y) ∨ packed v (perm y)) :
    Infinite (operator (use (straight t) (Pair.mix u v))) :=
  Pair.incompatible h l (wrong (sub (fun _ => Pair.mix u v) t) y)
#print axioms possible
#print axioms swap
end Triple
end FrontierResearch.Terminal


```
