# Charged.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Payload
import FrontierResearch.Directed.Delay

/- Arbitrary hidden suppliers of list values. Does one priced comparison
   suffice all the way to the old wrapper of a marked stage?
   The raw stage, Quiet and pack lemmas are copied from Protected.lean
   in this folder to allow the test without library builds. -/
namespace FrontierResearch.Charged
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
#print axioms inspect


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

theorem priceApp (h : Compare Bnd m (list c X)) (n : T A) :
    Compare (Bnd+1) (m ·ₗ n) (item c n 0 (n ·ₗ X)) := by
  have t : Compare Bnd (m ·ₗ n) (list c X ·ₗ n) := by
    obtain ⟨_,u,v⟩ := h
    exact ⟨_,Directed.Budget.map (fun x => x ·ₗ n) (fun d => .app d (.refl _)) u,v.app .refl⟩
  exact t.right ⟨_,.more (listFire _ _ _).par .done,.refl⟩

def Prior (m : T A) := ∀ n, Live (m ·ₗ n)
inductive Ready (s : Sources) (Bnd : Nat) (z : A) : T A → Prop where
  | listCase {c : Data A} {M m : T A} :
      Funded s z c → Made s z M → Compare Bnd m (list c M) → Ready s Bnd z m
  | before {m : T A} :
      Prior m → (∀ n, Made s z n → Ready s Bnd z (m ·ₗ n)) → Ready s Bnd z m

def Book (s : Sources) (Bnd : Nat) :=
  ∀ {A : Type} {z : A} {r : Slot}, s r → Ready s Bnd z (embed z r)

def Bill (s : Sources) (Bnd : Nat) (z : A) (m : T A) :=
  ∃ (c : Data A), ∃ a k M, Funded s z c ∧ Made s z a ∧ Made s z M ∧
    Compare (Bnd+1) m (item c a k M)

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
theorem billZero (d : Bill s Bnd z m) : Zero m := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := d
  exact zeroBeta (stageZero _ _ _ _ _) g.sound.symm

theorem chainBill (e : Book s Bnd) (g : Chain s z m) :
    Ready s Bnd z m ∨ Bill s Bnd z m := by
  induction g with
  | start d => exact .inl (e d)
  | more _ l t ih =>
    rcases ih with r | b
    · cases r with
      | before _ d => exact .inl (d _ t)
      | listCase f u g => exact .inr ⟨_,_,0,_,f,t,.pair t u,priceApp g _⟩
    · exact (noLiveZero l (billZero b)).elim

theorem billMove (t : Bill s Bnd z m) (d : Red m n) : Bill s Bnd z n := by
  obtain ⟨_,_,_,_,a,b,g,h⟩ := t
  exact ⟨_,_,_,_,a,b,g,h.left d⟩
theorem zeroBill (e : Book s Bnd) (t : Atom s z m) (g : Zero m) : Bill s Bnd z m := by
  obtain ⟨_,a,d⟩ := t
  rcases chainBill e a with r | h
  · have l := zeroBeta g d.sound.symm
    cases r with
    | before p => exact (noLiveZero (p I0) (zeroApp l _)).elim
    | listCase _ _ f => exact (zeroBeta l f.sound _ .refl).elim
  · exact billMove h d
theorem oneBill (e : Book s Bnd) (t : Atom s z m) (l : Live m) (v : Zero (m ·ₗ n)) :
    ∃ (c : Data A), ∃ X, Funded s z c ∧ Made s z X ∧ Compare Bnd m (list c X) := by
  obtain ⟨_,a,d⟩ := t
  rcases chainBill e a with r | h
  · cases r with
    | before p => exact (noLiveZero (p n) (zeroBeta v (d.sound.symm.app .refl))).elim
    | listCase u f g => exact ⟨_,_,u,f,g.left d⟩
  · exact (noLiveZero l (billZero (billMove h d))).elim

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
theorem thinAtom (e : Book s Bnd) (l : Thin m) (t : Atom s z m) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,u,v⟩ := zeroBill e t l.1
  exact thinStage (thinRed l (erase u)) v
#print axioms zeroBill
#print axioms oneBill


theorem atomRed (t : Atom s z m) (h : Red m n) : Atom s z n := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,u,v.trans h⟩
theorem thinStructure (e : Book s Bnd) (g : Thin m) (d : Mark s z m) :
    StructureAt s z m := (inspect d).resolve_right (thinAtom e g)
theorem pairThin (e : Book s Bnd) (g : Zero m) (d : Mark s z (m ·ₗ n)) :
    Mark s z m ∧ Mark s z n := by
  cases thinStructure e (thinApp g _) d with
  | product u v => exact ⟨u,v⟩
theorem noMark (e : Book s Bnd) (t : Mark s z (var z)) : False := by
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
theorem thinLam {b : T (Option A)} (e : Book s Bnd) (l : Thin b) (t : Atom s z (lam b)) :
    False := by
  obtain ⟨_,_,_,_,_,u,v⟩ := oneBill e t ⟨_,.refl⟩ (zeroLam l.1 z)
  obtain ⟨_,rfl,i⟩ := Shorten.binder (erase u)
  obtain ⟨_,a,j⟩ := Shorten.binder v
  cases lam.inj a
  exact thinStage (thinRed l i) j
theorem peelLam {b : T (Option A)} (e : Book s Bnd) (l : Thin b)
    (t : Mark s z (lam b)) : Mark s (some z) b := by
  cases (inspect t).resolve_right (thinLam e l) with
  | funTerm u => exact u
theorem noOp (e : Book s Bnd) (r : Red (op c a k M) m) (t : Atom s z m) : False := by
  have l := liveBeta ⟨_,(reachRow c a k M).red⟩ r.sound
  have g : Zero (m ·ₗ I0) := zeroBeta (stageZero c a k M I0) (r.sound.app .refl)
  obtain ⟨d,X,_,_,b⟩ := oneBill e t l g
  have q := (reachRow c a k M).red.sound.symm.trans (r.sound.trans b.sound)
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


/- If an atom covers the whole stage, pay once and go directly to
   the selected wrapper by joint. At a split no atom can cover it. -/
theorem whole (d : M = X ∨ Has c a X k R) (h : Rounds i (stage c a k M R) Z)
    (t : Bill s Bnd z Z) : Reach s z (i+(Bnd+1)) X := by
  obtain ⟨_,_,_,_,p,q,u,_,f,g⟩ := t
  exact (joint s _ _ z).1 p q d u .nil (append h f) g

def ReadOne (s : Sources) (Bnd i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k M R X}, (M = X ∨ Has c a X k R) →
    Rounds i (stage c a k M R) Z → Mark s z Z → Reach s z (i+(Bnd+1)) X
def ReadMany (s : Sources) (Bnd i : Nat) (z : A) (Z : T A) : Prop :=
  ∀ {c a k R X}, Has c a X k R → Rounds i R Z → Mark s z Z → Reach s z (i+(Bnd+1)) X
def LessOne (s : Sources) (Bnd i d : Nat) : Prop :=
  ∀ {B : Type} {y : B} {U : T B}, nodes U < d → ReadOne s Bnd i y U ∧ ReadMany s Bnd i y U

theorem priceAtOp (r : Book s Bnd) (ih : LessOne s Bnd i (nodes (V ·ₗ U)))
    (v : ViewI c a k i X V) (t : Mark s z V) : Reach s z (i+(Bnd+1)) X := by
  have g := (inspect t).resolve_right (noOp r (viewIRed v))
  cases v with
  | visible _ a =>
    cases g with
    | product _ q => exact reachPad ⟨_,a,q⟩ (by omega)
  | @pending b d =>
    rw [openRow] at d
    have l : nodes b < nodes (lam b ·ₗ U) := by simp only [nodes]; omega
    cases g with
    | funTerm q => exact reachDrop ((ih l).1 (.inr .first) d q)

theorem oneStage (r : Book s Bnd) (ih : LessOne s Bnd i (nodes Z)) :
    ReadOne s Bnd i z Z := by
  intro c a k M R X d e t
  rcases inspect t with g | h
  · obtain ⟨_,_,v,u,h,rfl,k1,w⟩ := pricedStage e
    cases g with
    | product a1 a2 =>
      rcases onLeft h d with rfl | b
      · exact priceAtOp r ih k1 a1
      · have l : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
        exact (ih l).2 b w a2
  · exact whole d e (zeroBill r h (zeroBeta (stageZero _ _ _ _ _) (erase e).sound))

theorem oneTail (r : Book s Bnd) (ih : LessOne s Bnd i (nodes Z)) :
    ReadMany s Bnd i z Z := by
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

theorem singleCharge (r : Book s Bnd) (i : Nat) {A : Type} (Z : T A) (z : A) :
    ReadOne s Bnd i z Z ∧ ReadMany s Bnd i z Z := by
  have ih : LessOne s Bnd i (nodes Z) := by
    intro B y U h
    exact singleCharge r i U y
  exact ⟨oneStage r ih,oneTail r ih⟩
termination_by nodes Z

def display (c : Data A) (P : T (Option A)) :=
  lam (item (lift c) (var none) 0 P)
theorem charge {P : T (Option A)} (r : Book s Bnd)
    (h : Reach s z i (display c P)) : Reach s (some z) (i+(Bnd+1)) P := by
  obtain ⟨_,u,t⟩ := h
  rcases inspect t with g | a
  · obtain ⟨_,rfl,h⟩ := binder u
    cases g with | funTerm f => exact (singleCharge r i _ _).1 (.inl rfl) h f
  · have l := liveBeta ⟨_,(Red.refl : Red (display c P) _)⟩ (erase u).sound
    have w : Zero (display c P ·ₗ var z) := zeroLam (stageZero _ _ _ _ _) _
    obtain ⟨_,_,p,m,_,b,f⟩ := oneBill r a l (zeroBeta w ((erase u).sound.app .refl))
    obtain ⟨_,rfl,k⟩ := binder (append u b)
    obtain ⟨_,eq,j⟩ := Shorten.binder f
    cases lam.inj eq
    have g : Made s (some z) (var none) := .name (by intro e; cases e)
    exact reachPad ((joint s _ _ _).1 (fundedW p) g (.inl rfl)
      (.pair g (madeW m)) .nil k j) (by omega)
#print axioms singleCharge
#print axioms charge


/- The closed recursive program receives both z and the wrapper name.
   The first h ticks precede any possible interaction with the bare z. -/
namespace Slow
open Directed.Delay (half seed code chain suspend Tick tick point call
  suspendNormal halfNormal codeNormal seedNormal unfoldPoint restart strip chainRed)
open Factor (normal absHead)
def inside (c : Template) (p x : T A) :=
  display (use c x) (w p ·ₗ w x ·ₗ var none)
def output (c : Template) (p x : T A) :=
  lam (var none ·ₗ packet (w (inside c p x)))
def feed (c : Template) (p : T A) := lam (output c (w p) (var none))
def turn (c : Template) : Closed := lam (feed c (var none))
def later (c : Template) (h : Nat) := Directed.Delay.point h (turn c)
def start (c : Template) (h : Nat) := half h ·ₗ seed h ·ₗ Directed.Delay.code (turn c)
def solution (c : Template) (h : Nat) : Slot := inside c (w (later c h)) (var none)
abbrev Scope := Option (Option Empty)
def hole : Scope := some none
def wrap : Scope := none
def part (m : Closed) := w (w m) ·ₗ var hole
def callAt (m : Closed) := part m ·ₗ var wrap

theorem dispSub (c : Data A) (p : T (Option A)) (r : A → T B) :
    sub r (display c p) = display (inst r c) (sub (up r) p) := by
  simp only [display,item,stage,op,sub,fSub,gSub,instLift,up]
theorem insideSub (c : Template) (p x : T A) (r : A → T B) :
    sub r (inside c p x) = inside c (sub r p) (sub r x) := by
  simp only [inside,dispSub,useSub,sub,w,BohmSeed.shift,up]
theorem insideW (c : Template) (p x : T A) :
    w (inside c p x) = inside c (w p) (w x) := by
  simp only [w,BohmSeed.renAsSub,insideSub]
theorem packetSub (r : A → T B) (m : T A) :
    sub r (packet m) = packet (sub r m) := by simp only [packet,zero,sub,up,w,BohmSeed.shift]
theorem packetW (m : T A) : w (packet m) = packet (w m) := by
  simp only [w,BohmSeed.renAsSub,packetSub]
theorem outSub (c : Template) (p x : T A) (r : A → T B) :
    sub r (output c p x) = output c (sub r p) (sub r x) := by
  simp only [output,sub,packetSub,w,BohmSeed.shift,insideSub,up]
theorem feedSub (c : Template) (p : T A) (r : A → T B) :
    sub r (feed c p) = feed c (sub r p) := by
  simp only [feed,sub,outSub,w,BohmSeed.shift,up]
theorem feedW (c : Template) (p : T A) : w (feed c p) = feed c (w p) := by
  simp only [w,BohmSeed.renAsSub,feedSub]

theorem turnHead (c : Template) (p : Closed) :
    WeakHead.Head (turn c ·ₗ p) (feed c p) := by
  apply fire
  rw [feedSub]
  rfl
theorem feedHead (c : Template) (p x : T A) :
    WeakHead.Head (feed c p ·ₗ x) (output c p x) := by
  apply fire
  rw [outSub,w,cancel]; rfl
theorem outHead (c : Template) (p x y : T A) :
    WeakHead.Head (output c p x ·ₗ y) (y ·ₗ packet (inside c p x)) := by
  apply fire
  rw [sub,packetSub,w,cancel]; rfl
theorem redW (t : Red m n) : Red (w m) (w n) :=
  t.map (fun d => d.rename some)
theorem runPart {c : Template} {h : Nat} {m : Closed}
    (d : Red m (turn c ·ₗ later c h)) :
    Red (part m) (output c (w (w (later c h))) (var hole)) := by
  have q := redW (redW (d.trans (.step (turnHead _ _).par .refl)))
  rw [feedW,feedW] at q
  exact (q.app .refl).trans (.step (feedHead _ _ _).par .refl)
theorem run {c : Template} {h : Nat} {m : Closed}
    (d : Red m (turn c ·ₗ later c h)) :
    Red (callAt m) (var wrap ·ₗ packet (w (solution c h))) := by
  rw [solution,insideW]
  exact ((runPart d).app .refl).trans (.step (outHead _ _ _ _).par .refl)
theorem exposeX (c : Template) (h : Nat) :
    solution c h = display c (callAt (later c h)) := by rw [solution,inside,useVar]; rfl
theorem unfoldX (c : Template) (h : Nat) : Red (solution c h) (J c (solution c h)) := by
  rw [exposeX c h] at *
  have e := run (c := c) (h := h) (m := later c h) (unfoldPoint _ _)
  rw [exposeX,←packetW] at e
  exact .lam (.app (.app .refl e) .refl)
theorem fixedX (c : Template) (h : Nat) : Fixed (operator c) (lam (solution c h)) :=
  (opStep _ _).trans (.lam ((betaJ _ (atFresh _)).trans (unfoldX _ _).sound.symm))
#print axioms fixedX


/- The immediate prefix cannot be a residual of any source program.
   Even a source with an abstraction is unsolvable after its supplies. -/
variable {c : Template} {h : Nat}
theorem untouched (r : Book s Bnd) {m : Closed}
    (d : Red m (turn c ·ₗ later c h)) (e : Mark s hole (callAt m)) : False := by
  rcases inspect e with v | a
  · cases v with
    | product p _ =>
      rcases inspect p with f | q
      · cases f with | product _ g => exact noMark r g
      · exact thinLam r (thinApp (zeroVar _) _) (atomRed q (runPart d))
  · exact thinAtom r (thinApp (zeroVar _) _) (atomRed a (run d))

theorem march {m n : Closed} (t : Tick m n) {p : T Scope}
    (l : Par (callAt m) p) : p = callAt m ∨ p = callAt n := by
  cases l with
  | app e g =>
    cases g
    unfold part at e
    generalize f : w (w m) = x at e
    cases e with
    | app a j =>
      cases j
      rw [←f] at a
      obtain ⟨_,u,rfl⟩ := unrenameStep _ a
      obtain ⟨_,v,rfl⟩ := unrenameStep _ u
      rcases t.2 _ v with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | root =>
      have q := t.1
      cases m <;> cases f
      cases q

theorem takeTick {m n : Closed} (t : Tick m n) (u : ¬ Mark s hole (callAt m))
    (d : Reach s hole i (callAt m)) :
    ∃ j, i = j+1 ∧ Reach s hole j (callAt n) := by
  obtain ⟨_,q,e⟩ := d
  induction i with
  | zero =>
    cases q
    exact (u e).elim
  | succ k ih =>
    cases q with
    | more l j =>
      rcases march t l with rfl | rfl
      · obtain ⟨_,f,g⟩ := ih j
        exact ⟨k,rfl,reachPad g (by omega)⟩
      · exact ⟨k,rfl,_,j,e⟩

def runner (c : Template) (h k : Nat) :=
  chain k (suspend k (half h)) ·ₗ seed h ·ₗ Directed.Delay.code (turn c)
theorem toTurn (c : Template) (h k : Nat) : Red (runner c h k) (turn c ·ₗ later c h) :=
  Red.trans (.app (.app (strip k (half h)) .refl) .refl) (restart h (turn c))

theorem spend (r : Book s Bnd) {i k : Nat} (d : Reach s hole i (callAt (runner c h k))) :
    ∃ j, i = j+k ∧ Reach s hole j (callAt (start c h)) := by
  induction k generalizing i with
  | zero => exact ⟨_,rfl,d⟩
  | succ k ih =>
    have step : Tick (runner c h (k+1)) (runner c h k) :=
      (((tick (suspendNormal k (halfNormal h))).spine k).arg (seedNormal h)).arg (codeNormal (turn c))
    obtain ⟨j,l,w⟩ := takeTick step (untouched r (toTurn c h (k+1))) d
    obtain ⟨a,p,t⟩ := ih w
    exact ⟨_,by omega,t⟩

theorem reachAdvance (d : Reach s z i m) (t : Red m n) : Reach s z i n := by
  obtain ⟨_,p,q⟩ := d
  obtain ⟨_,l,g⟩ := rectangle p t
  exact ⟨_,l,markRed q g⟩
theorem reachApp (r : Book s Bnd) (g : Zero m)
    (d : Reach s z i (m ·ₗ n)) : Reach s z i n := by
  obtain ⟨_,p,t⟩ := d
  obtain ⟨_,_,rfl,l,u⟩ := inertApp p (fun e => g _ e)
  exact ⟨_,u,(pairThin r (zeroBeta g (erase l).sound) t).2⟩
theorem reachPack (r : Book s Bnd) (d : Reach s z i (packet m)) : Reach s z i m := by
  obtain ⟨_,p,t⟩ := d
  obtain ⟨_,rfl,u⟩ := binder p
  have g := zeroApp (zeroVar none) (zero : T (Option A))
  have b := peelLam r (thinRed (thinApp g _) (erase u)) t
  exact reachDrop (reachApp r g ⟨_,u,b⟩)

theorem spent (r : Book s Bnd) (d : Reach s hole i (callAt (later c h))) :
    ∃ j, i = j+h ∧ Reach s none j (solution c h) := by
  obtain ⟨j,t,u⟩ := spend (c := c) (h := h) (k := h) r d
  have g := reachAdvance u (run (c := c) (h := h) (restart _ _))
  exact ⟨_,t,reachDrop (reachPack r (reachApp r (zeroVar wrap) g))⟩
theorem escape (r : Book s Bnd) (g : Bnd+1 < h) {i : Nat}
    (d : Reach s none i (solution c h)) : False := by
  rw [exposeX] at d
  obtain ⟨j,e,t⟩ := spent r (charge r d)
  exact escape r g t
termination_by i
decreasing_by omega

theorem outside (r : Book s Bnd) (g : Bnd+1 < h) {u : Slot}
    (k : Made s none u) (d : Beta (solution c h) u) : False := by
  obtain ⟨_,l,t⟩ := churchRosser.mp d
  obtain ⟨_,p⟩ := Directed.Budget.count l
  exact escape r g ⟨_,p,_,k,t⟩
#print axioms untouched
#print axioms spent
#print axioms outside
end Slow


/- Uniformly fixed open values and any finite selection of further
   solutions. All cost comparisons are checked on actual expressions. -/
theorem subPrice (t : Compare i m n) (f : A → T B) :
    Compare i (sub f m) (sub f n) := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,Directed.Budget.map _ (fun h => h.subst (fun x => Par.refl (f x))) u,
    v.map (fun h => h.subst (fun x => Par.refl (f x)))⟩
theorem padCompare (t : Compare i m n) (e : i ≤ j) : Compare j m n := by
  obtain ⟨_,u,v⟩ := t
  exact ⟨_,pad u e,v⟩
def vault (c : Template) (S : Sources) (Bnd : Nat) : Sources :=
  fun x => S x ∨ Compare Bnd x (J c x)
def Stable (c : Template) (S : Sources) (b : Nat) :=
  ∀ ⦃j : Nat⦄, b ≤ j → Book (vault c S j) j

namespace Seq
variable {c : Template} {b : Nat} {S : Sources}
noncomputable def chargeAt (c : Template) (k : Nat) :=
  Classical.choose (Directed.Budget.count (Slow.unfoldX c (k+2)))
theorem paidAt (c : Template) (k : Nat) :
    Compare (chargeAt c k) (Slow.solution c (k+2)) (J c (Slow.solution c (k+2))) :=
  ⟨_,Classical.choose_spec (Directed.Budget.count (Slow.unfoldX c (k+2))),.refl⟩

noncomputable def level (c : Template) (b : Nat) : Nat → Nat
  | 0 => b
  | i+1 => max (level c b i) (chargeAt c (level c b i))

theorem above (c : Template) (b : Nat) {i j : Nat} (h : i ≤ j) :
    level c b i ≤ level c b j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [level]; exact Nat.le_trans ih (Nat.le_max_left _ _)
theorem member {i j : Nat} (t : i < j) :
    vault c S (level c b j) (Slow.solution c (level c b i + 2)) := by
  right
  apply padCompare (paidAt c _)
  have f := above c b (i := i+1) t
  rw [level] at f
  exact Nat.le_trans (Nat.le_max_right _ _) f

theorem firstMade {r : Slot} (t : S r) : Made S none r := by
  have g : Made S (none : Option Empty) (embed none r) := .base t
  rw [embedZ] at g
  exact g
theorem noBack (p : Stable c S b) {i j : Nat} (d : i < j)
    (h : Beta (lam (Slow.solution c (level c b i + 2)))
      (lam (Slow.solution c (level c b j + 2)))) : False := by
  have v := above c b (Nat.zero_le j)
  rw [level] at v
  exact Slow.outside (p v) (Nat.lt_succ_self _) (firstMade (member d)) (betaLam h.symm)

theorem infinite (p : Stable c S b) : Infinite (operator c) := by
  refine ⟨fun i => lam (Slow.solution c (level c b i + 2)),
    fun _ => Slow.fixedX _ _,?_⟩
  intro i j h
  rcases Nat.lt_trichotomy i j with l | q | r
  · exact (noBack p l h).elim
  · exact q
  · exact (noBack p r h.symm).elim
end Seq

def Single (a : Slot) : Sources := fun r => r = a
def Uniform (a : Slot) (c : Template) :=
  Beta (w a ·ₗ var none) (J (lift c) (w a ·ₗ var none))
def enter (z : A) (m : T A) : Option (Option Empty) → T A
  | none => m
  | some _ => var z
theorem enterW (z : A) (m : T A) (r : Slot) :
    sub (enter z m) (w r) = embed z r := by rw [w,subRen]; rfl

theorem freshPrice {a : Slot} {c : Template}
    (p : Compare i (w a ·ₗ var none)
      (J (lift (use c a)) (w a ·ₗ var none))) (z : A) (m : T A) :
    Compare i (embed z a ·ₗ m)
      (J (use c (embed z a)) (embed z a ·ₗ m)) := by
  have t := subPrice p (enter z m)
  simp only [sub,jSub,liftUse,useSub,enterW,enter] at t
  exact t

theorem stableOne {a : Slot} {c : Template}
    (p : Compare i (w a ·ₗ var none)
      (J (lift (use c a)) (w a ·ₗ var none))) :
    Stable (use c a) (Single a) i := by
  intro j u A z r d
  have m : Made (vault (use c a) (Single a) j) z (embed z a) := .base (.inl rfl)
  have f := fundedUse c m
  rcases d with d | h
  · change r = a at d
    subst r
    apply Ready.before
    · intro n
      exact liveBeta ⟨_,.refl⟩ (freshPrice p z n).sound.symm
    · intro n t
      exact .listCase f (madePacket (.pair m t)) (padCompare (freshPrice p z n) u)
  · have g := subPrice h (fun _ => var z)
    rw [jSub,useSub] at g
    exact .listCase f (madePacket (.base (.inr h))) g

theorem uniformInfinite {a : Slot} {c : Template} (d : Uniform a (use c a)) :
    Infinite (operator (use c a)) := by
  obtain ⟨_,p⟩ := compareIff.mp d
  exact Seq.infinite (stableOne p)
#print axioms Seq.infinite
#print axioms uniformInfinite


/- The actual open self-reference from the second example. -/
def diag (c : Data A) :=
  lam (lam (J (lift (lift c)) (var (some none) ·ₗ var (some none) ·ₗ var none)))
def trap (c : Data A) := diag c ·ₗ diag c
def tagged (c : Data A) (m : T A) := trap c ·ₗ m
def body (c : Data A) := J (lift c) (tagged (lift c) (var none))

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


def supplies (c : Template) (a : Slot) :=
  Beta a (lam (tagged (lift (use c a)) (var none ·ₗ var (some none))))
theorem freshOpen (t : T (Option A)) : Beta (w (lam t) ·ₗ var none) t := by
  unfold w
  rw [ren]
  apply Beta.trans .root
  rw [subRen]
  have e : (fun i : Option A => plug (var (A := Option A) none) (Option.map some i)) = var := by
    funext i; cases i <;> rfl
  rw [e,subId]; exact .refl
theorem uniformOfSupplies {c : Template} {a : Slot} (d : supplies c a) :
    Uniform a (use c a) := by
  let t := tagged (lift (use c a)) (var none ·ₗ var (some none))
  have g : Beta (w a ·ₗ var none) t := ((betaW d).app .refl).trans (freshOpen _)
  exact g.trans ((tagPath _ _).red.sound.trans (betaJ _ g.symm))

theorem allSuppliers {c : Template} {a : Slot} (d : supplies c a) :
    Infinite (operator (use c a)) := uniformInfinite (uniformOfSupplies d)

theorem beyond {c : Template} {a : Slot} (d : Uniform a (use c a)) :
    ∃ b, ∀ h, b ≤ h → Fixed (operator (use c a)) (lam (Slow.solution (use c a) (h+2))) ∧
      ∀ p : Slot, Made (vault (use c a) (Single a) h) none p →
        ¬ Beta (Slow.solution (use c a) (h+2)) p := by
  obtain ⟨i,t⟩ := compareIff.mp d
  exact ⟨i,fun _ l => ⟨Slow.fixedX _ _,fun _ g =>
    Slow.outside (stableOne t l) (Nat.lt_succ_self _) g⟩⟩
#print axioms uniformOfSupplies
#print axioms allSuppliers
#print axioms beyond
end FrontierResearch.Charged


```
