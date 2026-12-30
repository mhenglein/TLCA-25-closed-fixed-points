# Cuts.lean

Historical Lean input for related/generator/parameter. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

/-! Private continuation after Cycles.lean. Actual weak-head cuts,
    including an arbitrary right tail and reductions under the last binder.
    Test cancellation (33) and preservation of one selected occurrence. -/
namespace FrontierResearch.Cuts
open T WeakHead Recurrence
open Stages (Trace count cut stop left fire w)
open Cycles (E cur Q R I power eval headE downE frontE backE start feed putAll addSlot extend)
local infixl:70 " ·ₗ " => T.app
variable {A B C : Type} {m n o p q : T A} {j k l r : Nat} {x : A}

def put (k : Nat) (ρ : Nat → T A) : List (T A) → Nat → T A
  | [] => ρ
  | t :: ts => put k (addSlot ρ (k+ts.length) t) ts

theorem reach (e : E) (ρ : Nat → T A) (ts : List (T A)) (k : Nat) :
    Path (feed (cur e ρ (k+ts.length)) ts) (cur e (put k ρ ts) k) := by
  induction ts generalizing ρ with
  | nil => exact .refl
  | cons t ts ih =>
    rw [List.length_cons,← Nat.add_assoc]
    exact .step (Cycles.headFeed (Cycles.curStep e ρ (k+ts.length) t).erase ts) (ih _)

theorem delay (m : T A) (k : Nat) : Path (power I m k) m := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact .step .root ih

structure Env (A : Type) where
  r : Nat
  e : T A
  s : T A
  d : T A
  a : T A

variable {c f : Env A} {i X Y U V Z S t : T A}
def inst (σ : A → T B) (c : Env A) : Env B :=
  ⟨c.r,sub σ c.e,sub σ c.s,sub σ c.d,sub σ c.a⟩
def lift (c : Env A) : Env (Option A) := ⟨c.r,w c.e,w c.s,w c.d,w c.a⟩
def F (c : Env A) (i : T A) :=
  feed (power I (R c.r) c.r) [R c.r,Q c.r,I,c.e,c.s,c.d,c.a,i]
def G (c : Env A) :=
  feed (Q c.r) [R c.r,Q c.r,I,c.e,c.s,c.d,c.a]
def rearArgs (c : Env A) := [R c.r,Q c.r,I,c.e,c.s,c.d]
def prior (c : Env A) := feed (Q c.r) (rearArgs c)
def op (c : Env A) (i X : T A) := F c i ·ₗ X
def stage (c : Env A) (i X t : T A) := op c i X ·ₗ t
def item (c : Env A) (i X : T A) := stage c i X (G c ·ₗ i)
def upAt (c : Env A) (i : T A) := c.a ·ₗ (c.e ·ₗ i)
def dnAt (c : Env A) (i : T A) := c.a ·ₗ (c.e ·ₗ (c.d ·ₗ i))
def row (c : Env A) (i X : T A) :=
  w (op c i (upAt c i)) ·ₗ (w (item c (c.s ·ₗ i) X) ·ₗ var none)
def backBody (c : Env A) :=
  item (lift c) (w c.s ·ₗ var none) (dnAt (lift c) (var none)) ·ₗ (G (lift c) ·ₗ var none)

theorem subQ (σ : A → T B) (r : Nat) : sub σ (Q r) = Q r := by
  unfold Q
  rw [Cycles.subCur]
  rfl

theorem subF (σ : A → T B) (c : Env A) (i : T A) :
    sub σ (F c i) = F (inst σ c) (sub σ i) := by
  simp only [F,Cycles.subFeed,Cycles.subPower,List.map_cons,List.map_nil,
    Cycles.subI,Cycles.subR,subQ]
  rfl

theorem subG (σ : A → T B) (c : Env A) :
    sub σ (G c) = G (inst σ c) := by
  simp only [G,Cycles.subFeed,List.map_cons,List.map_nil,Cycles.subI,Cycles.subR,subQ]
  rfl

theorem subItem (σ : A → T B) (c : Env A) (i X : T A) :
    sub σ (item c i X) = item (inst σ c) (sub σ i) (sub σ X) := by
  simp only [item,stage,op,sub,subF,subG]

theorem instSome (c : Env A) : inst (fun i => var (some i)) c = lift c := by
  simp only [inst,lift,w,BohmSeed.renAsSub]

theorem wItem (c : Env A) (i X : T A) :
    w (item c i X) = item (lift c) (w i) (w X) := by
  simp only [w,BohmSeed.renAsSub,subItem,instSome]

theorem wF (c : Env A) (i : T A) : w (F c i) = F (lift c) (w i) := by
  simp only [w,BohmSeed.renAsSub,subF,instSome]
theorem wG (c : Env A) : w (G c) = G (lift c) := by
  simp only [w,BohmSeed.renAsSub,subG,instSome]

def prefixF (c : Env A) (i : T A) :=
  put 2 start [R c.r,Q c.r,I,c.e,c.s,c.d,c.a,i]
def hF (c : Env A) (i : T A) :=
  cur (frontE c.r) (extend (prefixF c i) 1) 1

theorem pathF (c : Env A) (i : T A) :
    Path (F c i) (lam (hF c i)) :=
  (Cycles.pathFeed (delay (R c.r) c.r) _).trans
    (reach (frontE c.r) start [R c.r,Q c.r,I,c.e,c.s,c.d,c.a,i] 2)

theorem wR (r : Nat) : w (R r : T A) = R r := by
  rw [w,BohmSeed.renAsSub,Cycles.subR]

theorem wQ (r : Nat) : w (Q r : T A) = Q r := by
  rw [w,BohmSeed.renAsSub,subQ]

theorem wOp (c : Env A) (i X : T A) :
    w (op c i X) = op (lift c) (w i) (w X) := by
  change w (F c i) ·ₗ w X = _
  rw [wF]
  rfl

theorem giveF (c : Env A) (i X : T A) :
    sub (plug X) (hF c i) = lam (row c i X) := by
  have g : sub (plug X) (hF c i) =
      cur (frontE c.r) (addSlot (prefixF c i) 1 X) 1 :=
    WeakHead.Head.det .root (Cycles.curStep (frontE c.r) (prefixF c i) 1 X).erase
  rw [g,cur,cur]
  simp only [frontE,headE,downE,eval,Cycles.powerEval]
  unfold row
  rw [wItem,wOp]
  have p : extend (addSlot (prefixF c i) 1 X) 0 9 = R c.r := wR _
  have q : extend (addSlot (prefixF c i) 1 X) 0 8 = Q c.r := wQ _
  rw [p,q]
  change _ = lam (op (lift c) (w i) (upAt (lift c) (w i)) ·ₗ
    (item (lift c) (w (c.s ·ₗ i)) (w X) ·ₗ var none)) -- check lifted operator
  rfl


theorem consume (c : Env A) (i X t : T A) :
    sub (plug t) (row c i X) =
    stage c i (upAt c i) (item c (c.s ·ₗ i) X ·ₗ t) := by
  simp only [row,w,sub,cancel,plug]
  rfl

theorem pathOp (c : Env A) (i X : T A) : Path (op c i X) (lam (row c i X)) :=
  (left (pathF c i) X).trans (.step (fire (giveF c i X)) .refl)

def prefixG (c : Env A) := put 2 start (rearArgs c)
def hG (c : Env A) := cur (backE c.r) (extend (prefixG c) 1) 1
theorem pathPrior (c : Env A) : Path (prior c) (lam (hG c)) :=
  reach (backE c.r) start (rearArgs c) 2

theorem giveG (c : Env A) : sub (plug c.a) (hG c) = lam (backBody c) := by
  have g : sub (plug c.a) (hG c) =
      cur (backE c.r) (addSlot (prefixG c) 1 c.a) 1 :=
    WeakHead.Head.det .root (Cycles.curStep (backE c.r) (prefixG c) 1 c.a).erase
  rw [g,cur,cur]
  simp only [backE,headE,downE,eval,Cycles.powerEval]
  have p : extend (addSlot (prefixG c) 1 c.a) 0 7 = R c.r := wR _
  have q : extend (addSlot (prefixG c) 1 c.a) 0 6 = Q c.r := wQ _
  rw [p,q]
  rfl

theorem pathG (c : Env A) : Path (G c) (lam (backBody c)) :=
  (left (pathPrior c) c.a).trans (.step (fire (giveG c)) .refl)

theorem drop (c : Env A) (i : T A) : inst (plug i) (lift c) = c := by
  simp only [inst,lift,w,cancel]

theorem backSupply (c : Env A) (i : T A) :
    sub (plug i) (backBody c) =
      item c (c.s ·ₗ i) (dnAt c i) ·ₗ (G c ·ₗ i) := by
  simp only [backBody,sub,subItem,subG,drop]
  simp only [sub,w,cancel,dnAt,plug,lift]

def Live (m : T A) := ∃ b, Red m (lam b)
def Zero (m : T A) := ¬ Live m

theorem liveBeta (l : Live m) (h : Beta m n) : Live n := by
  obtain ⟨_,u⟩ := l
  obtain ⟨_,a,b⟩ := churchRosser.mp (h.symm.trans u.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder b
  exact ⟨_,a⟩

theorem zeroBeta (z : Zero m) (h : Beta m n) : Zero n :=
  fun l => z (liveBeta l h.symm)

theorem traceRed (h : Trace j m n) : Red m n := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step a.par ih

theorem block (r : Trace j (stage c i X t) Z) :
    (∃ v, Z = v ·ₗ X ·ₗ t ∧ Red (F c i) v) ∨ Z = lam (row c i X) ·ₗ t ∨
    ∃ k, k < j ∧ Trace k (stage c i (upAt c i) (item c (c.s ·ₗ i) X ·ₗ t)) Z := by
  change Trace j (op c i X ·ₗ t) Z at r
  rcases cut (pathOp c i X) r with ⟨u,rfl,h,_⟩ | ⟨k,l,f⟩
  · rcases cut (pathF c i) h with ⟨v,rfl,g,_⟩ | ⟨_,_,u⟩
    · exact .inl ⟨_,rfl,traceRed g⟩
    · rw [giveF] at u
      rw [stop u]
      exact .inr (.inl rfl)
  · rw [consume] at f
    exact .inr (.inr ⟨k,l,f⟩)

inductive Travel (c : Env A) (i : T A) : T A → T A → T A → T A → Prop where
  | refl {X t : T A} : Travel c i X t X t
  | more {X Y S t : T A} :
      Travel c i (upAt c i) (item c (c.s ·ₗ i) X ·ₗ t) Y S → Travel c i X t Y S

theorem stopped {j : Nat} {X t : T A} (r : Trace j (stage c i X t) Z) :
    ∃ Y S, Travel c i X t Y S ∧
      ((∃ v, Z = v ·ₗ Y ·ₗ S ∧ Red (F c i) v) ∨ Z = lam (row c i Y) ·ₗ S) := by
  rcases block r with h | h | ⟨_,_,g⟩
  · exact ⟨_,_,.refl,.inl h⟩
  · exact ⟨_,_,.refl,.inr h⟩
  · obtain ⟨_,_,u,w⟩ := stopped g
    exact ⟨_,_,.more u,w⟩
termination_by j


open Directed.Budget (Rounds Inner erase innerApp innerLam inertApp)
theorem inside (h : Inner j m n) : Red m n := by
  induction h with
  | done => exact .refl
  | more a _ ih => exact .step a.par ih

inductive View (c : Env A) (i X : T A) (j : Nat) : T A → Prop where
  | now {v Y : T A} : Red (F c i) v → Rounds j X Y → View c i X j (v ·ₗ Y)
  | later {b : T (Option A)} : Rounds j (row c i X) b → View c i X j (lam b)

theorem viewLive (h : View c i X j V) : Live V := by
  cases h with
  | now a b =>
    exact liveBeta ⟨_,(pathOp c i X).red⟩ (.app a.sound (erase b).sound)
  | later => exact ⟨_,.refl⟩

theorem stageCases (h : Rounds j (stage c i X t) Z) :
    ∃ Y S v u, Travel c i X t Y S ∧ Z = v ·ₗ u ∧ View c i Y j v ∧ Rounds j S u := by
  obtain ⟨_,p,g⟩ := Directed.Budget.factor h
  obtain ⟨_,d⟩ := count p
  obtain ⟨_,_,a,b⟩ := stopped d
  rcases b with ⟨_,rfl,u⟩ | rfl
  · obtain ⟨_,_,rfl,l,r⟩ := innerApp g
    obtain ⟨_,_,rfl,v,y⟩ := innerApp l
    exact ⟨_,_,_,_,a,rfl,.now (u.trans (inside v)) y,r⟩
  · obtain ⟨_,_,rfl,l,r⟩ := innerApp g
    obtain ⟨_,rfl,v⟩ := innerLam l
    exact ⟨_,_,_,_,a,rfl,.later v,r⟩

theorem noStage (c : Env A) (i X t : T A) : Zero (stage c i X t) := by
  rintro ⟨_,h⟩
  obtain ⟨_,u⟩ := Directed.Budget.count h
  obtain ⟨_,_,_,_,_,e,_⟩ := stageCases u
  cases e

theorem expose (z : Zero m) (h : Red (m ·ₗ n) Z) :
    ∃ l r, Z = l ·ₗ r ∧ Red m l ∧ Red n r := by
  obtain ⟨_,u⟩ := Directed.Budget.count h
  obtain ⟨_,_,e,g,f⟩ := inertApp u (fun a => z ⟨_,a⟩)
  exact ⟨_,_,e,erase g,erase f⟩

theorem cutAt (c : Env A) (h : Red (G c ·ₗ i) Z) :
    (∃ v t, Z = v ·ₗ t ∧ Live v ∧ Red (G c) v ∧ Red i t) ∨
    Red (item c (c.s ·ₗ i) (dnAt c i) ·ₗ (G c ·ₗ i)) Z := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  rcases cut (pathG c) d with ⟨_,rfl,g,l⟩ | ⟨_,_,t⟩
  · cases r with
    | app j o =>
      exact .inl ⟨_,_,rfl,liveBeta ⟨_,l.red⟩ j.red.sound,(traceRed g).trans j.red,o⟩
  · rw [backSupply] at t
    exact .inr ((traceRed t).trans r.red)

theorem cutHead (h : Red (G c) Z) :
    (∃ v t, Z = v ·ₗ t ∧ Red c.a t) ∨
    ∃ b, Z = lam b ∧ Red (backBody c) b := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  change Trace _ (prior c ·ₗ c.a) _ at d
  rcases cut (pathPrior c) d with ⟨_,rfl,_,_⟩ | ⟨_,_,t⟩
  · cases r with
    | app _ a => exact .inl ⟨_,_,rfl,a⟩
  · rw [giveG] at t
    cases stop t
    cases r with
    | lam a => exact .inr ⟨_,rfl,a⟩


inductive Ends (c : Env A) (i : T A) (o : Option A) : T A → Prop where
  | start : o = none → Ends c i o (G c ·ₗ i)
  | name {x : A} : o = some x → Ends c i o (var x)
  | step {m t : T A} : Zero m → Ends c i o t → Ends c i o (m ·ₗ t)

variable {a : Option A} {i' : T A}
theorem moved (d : Ends c i a t) (u : Travel c i X t Y S) : Ends c i a S := by
  induction u with
  | refl => exact d
  | more _ ih => exact ih (.step (noStage _ _ _ _) d)

inductive StopAt (c : Env A) (i : T A) (a : Option A) : T A → Prop where
  | bare {x : A} : a = some x → StopAt c i a (var x)
  | program {v t : T A} : a = none → Live v → Red (G c) v → Red i t → StopAt c i a (v ·ₗ t)
  | cons {v t R : T A} : Zero v → Ends c i a R → Red R t → StopAt c i a (v ·ₗ t)

theorem suffix (u : Ends c i a t) (h : Red t Z) : StopAt c i a Z := by
  cases u with
  | start g =>
    rcases cutAt c h with ⟨_,_,rfl,l,p,q⟩ | y
    · exact .program g l p q
    · obtain ⟨_,_,rfl,m,n⟩ := expose (noStage _ _ _ _) y
      exact .cons (zeroBeta (noStage _ _ _ _) m.sound) (.start g) n
  | name g =>
    have f : ∀ {x : A}, Rigid (var x) := by intro _ _ f; cases f; rfl
    rw [Rigid.eq f h]
    exact .bare g
  | step z y =>
    obtain ⟨_,_,rfl,m,n⟩ := expose z h
    exact .cons (zeroBeta z m.sound) y n

theorem smaller {Z t S : T A} (u : Ends c i a t) (v : Ends f i' none S)
    (l : Red t Z) (r : Red S Z) :
    a = none ∧ Beta i i' ∧ ∃ q, Red (G c) q ∧ Red (G f) q ∧ nodes q < nodes Z := by
  have p := suffix u l
  have y := suffix v r
  cases p with
  | bare => cases y with | bare h => cases h
  | program e g m t0 =>
    cases y with
    | program _ _ n t1 =>
      exact ⟨e,t0.sound.trans t1.sound.symm,_,m,n,by rw [nodes]; omega⟩
    | cons h => exact (h g).elim
  | cons h b t0 =>
    cases y with
    | program _ g => exact (h g).elim
    | cons _ d t1 =>
      obtain ⟨q,w,_,m,n,k⟩ := smaller b d t0 t1
      exact ⟨q,w,_,m,n,by rw [nodes]; omega⟩
termination_by nodes Z
decreasing_by subst Z; rw [nodes]; omega

theorem cancelG {A : Type} {c f : Env A} {Z : T A}
    (l : Red (G c) Z) (r : Red (G f) Z) : Beta c.a f.a := by
  rcases cutHead l with ⟨_,_,rfl,m⟩ | ⟨_,rfl,u⟩
  · rcases cutHead r with ⟨_,_,e,n⟩ | ⟨_,e,_⟩
    · cases e; exact m.sound.trans n.sound.symm
    · contradiction
  · rcases cutHead r with ⟨_,_,e,_⟩ | ⟨_,e,v⟩
    · contradiction
    · cases e
      obtain ⟨_,_,rfl,_,a⟩ := expose (noStage _ _ _ _) u
      obtain ⟨_,_,e,_,b⟩ := expose (noStage _ _ _ _) v
      cases e
      obtain ⟨_,_,_,x,y,h⟩ := smaller (.start rfl) (.start rfl) a b
      have g := Cycles.subBeta (plug I) (cancelG x y)
      change Beta (sub (plug I) (ren some c.a)) (sub (plug I) (ren some f.a)) at g
      rwa [cancel,cancel] at g
termination_by nodes Z
decreasing_by subst_vars; simp only [nodes]; omega

theorem heads (u : Ends c i a t) (v : Ends f i' none S)
    (h : Beta (stage c i X t) (stage f i' Y S)) :
    a = none ∧ Beta i i' ∧ Beta c.a f.a := by
  obtain ⟨_,x,y⟩ := churchRosser.mp h
  obtain ⟨_,g⟩ := Directed.Budget.count x
  obtain ⟨_,w⟩ := Directed.Budget.count y
  obtain ⟨_,_,_,_,p,rfl,_,l⟩ := stageCases g
  obtain ⟨_,_,_,_,q,eq,_,r⟩ := stageCases w
  cases eq
  obtain ⟨s,t,_,m,n,_⟩ := smaller (moved u p) (moved v q) (erase l) (erase r)
  exact ⟨s,t,cancelG m n⟩

theorem itemHeads (h : Beta (item c i X) (item f i' Y)) :
    Beta i i' ∧ Beta c.a f.a := (heads (.start rfl) (.start rfl) h).2

#print axioms cutHead
#print axioms smaller
#print axioms cancelG
#print axioms heads


/- Exact token count, not just visibility. Both wrapper and remaining tail
    may contribute arbitrary mass, provided their small reducts preserve it. -/
variable {v : A → Nat} {d : Nat}

theorem parMass (h : Par m n) (w0 : mass v m = 0) : mass v n = 0 := by
  induction h with
  | var => exact w0
  | lam _ ih => exact ih w0
  | app _ _ ih jh =>
    rw [mass] at w0 ⊢
    rw [ih (Nat.eq_zero_of_add_eq_zero_right w0), jh (Nat.eq_zero_of_add_eq_zero_left w0)]
  | root _ _ ih jh =>
    rw [mass,mass] at w0
    rw [plugMass, ih (Nat.eq_zero_of_add_eq_zero_right w0), jh (Nat.eq_zero_of_add_eq_zero_left w0)]
    have g (A : Type) : @fee A 0 = fun _ => 0 := by funext x; cases x <;> rfl
    rw [g,zeroMass]

theorem redMass (h : Red m n) (w0 : mass v m = 0) : mass v n = 0 := by
  induction h with
  | refl => exact w0
  | step a _ ih => exact ih (parMass a w0)

theorem weightW (v : A → Nat) (m : T A) : mass (push v) (w m) = mass v m :=
  renMass m some (push v)

theorem weightR (v : A → Nat) (r : Nat) : mass v (R r) = 0 := by
  have g : sub (fun i : Unit => I (A := A)) (R r) = R r := Cycles.subR _ _
  rw [← g,subMass]
  exact zeroMass _

theorem weightQ (v : A → Nat) (r : Nat) : mass v (Q r) = 0 := by
  have g : sub (fun i : Unit => I (A := A)) (Q r) = Q r := subQ _ _
  rw [← g,subMass]
  exact zeroMass _

theorem weightPower (v : A → Nat) (r : Nat) :
    mass v (power I (R r) r) = 0 := by
  have g : sub (fun i : Unit => I (A := A)) (power I (R r) r) =
      power I (R r) r := Cycles.subPower _ _ _
  rw [← g,subMass]
  exact zeroMass _

structure Clean (v : A → Nat) (c : Env A) : Prop where
  e : mass v c.e = 0
  s : mass v c.s = 0
  d : mass v c.d = 0
  a : mass v c.a = 0

theorem Clean.lifted (h : Clean v c) : Clean (push v) (lift c) := by
  constructor <;> simp only [lift,weightW,h.e,h.s,h.d,h.a]

theorem Clean.next (h : Clean v c) (u : mass v i = 0) : mass v (c.s ·ₗ i) = 0 := by
  rw [mass,h.s,u]

theorem Clean.upAt (h : Clean v c) (u : mass v i = 0) : mass v (upAt c i) = 0 := by
  rw [Cuts.upAt,mass,mass,h.a,h.e,u]

theorem Clean.front (h : Clean v c) (u : mass v i = 0) : mass v (F c i) = 0 := by
  have y : mass v I = 0 := rfl
  simp only [F,feed,mass,weightPower,weightR,weightQ,h.e,h.s,h.d,h.a,y,u]

theorem Clean.rear (h : Clean v c) : mass v (G c) = 0 := by
  have y : mass v I = 0 := rfl
  simp only [G,feed,mass,weightR,weightQ,h.e,h.s,h.d,h.a,y]

theorem Clean.terminal (h : Clean v c) (u : mass v i = 0) :
    mass v (G c ·ₗ i) = 0 := by
  rw [mass,h.rear,u]


def Stable (v : A → Nat) (d : Nat) (m : T A) :=
  ∀ {p}, nodes p < d → Red m p → mass v p = mass v m

theorem stableZero (h : mass v m = 0) : Stable v d m :=
  fun _ r => (redMass r h).trans h.symm

theorem Stable.weak (h : Stable v d m) : Stable (push v) d (w m) := by
  intro p l r
  obtain ⟨_,u,rfl⟩ := unrename _ r
  rw [nodesRen] at l
  exact (weightW v _).trans ((h l u).trans (weightW v _).symm)

theorem Stable.smaller (h : Stable v d m) (l : k ≤ d) : Stable v k m :=
  fun a p => h (Nat.lt_of_lt_of_le a l) p

theorem Stable.app (z : Zero m) (h : Stable v d m) (g : Stable v d n) :
    Stable v d (m ·ₗ n) := by
  intro p l r
  obtain ⟨_,_,rfl,u,w⟩ := expose z r
  rw [nodes] at l
  rw [mass,mass,h (by omega) u,g (by omega) w]

theorem Clean.item (h : Clean v c) (u : mass v i = 0) (X : T A) :
    mass v (item c i X) = mass v X := by
  simp only [Cuts.item,stage,op,mass,h.front u,h.rear,u,Nat.zero_add,Nat.add_zero]

def AllBelow (d : Nat) :=
  ∀ {A : Type} {v : A → Nat} {c : Env A} {i X t Z : T A},
  nodes Z < d → Clean v c → mass v i = 0 → Stable v d X → Stable v d t →
  Red (stage c i X t) Z → mass v Z = mass v X + mass v t

theorem AllBelow.item (a : AllBelow d) (h : Clean v c) (u : mass v i = 0)
    (s : Stable v d X) : Stable v d (Cuts.item c i X) := by
  intro Z l r
  rw [h.item u]
  have g := a l h u s (stableZero (h.terminal u)) r
  rwa [h.terminal u,Nat.add_zero] at g

theorem AllBelow.traveled (a : AllBelow d) (h : Clean v c) (u : mass v i = 0)
    (s : Stable v d X) (b : Stable v d t) (r : Travel c i X t Y S) :
    Stable v d Y ∧ Stable v d S ∧ mass v Y + mass v S = mass v X + mass v t := by
  induction r with
  | refl => exact ⟨s,b,rfl⟩
  | more _ ih =>
    obtain ⟨k,g,w⟩ := ih (stableZero (h.upAt u))
      (Stable.app (noStage _ _ _ _) (a.item h (h.next u) s) b)
    rw [mass,h.upAt u,h.item (h.next u),Nat.zero_add] at w
    exact ⟨k,g,w⟩

theorem rowOpen (c : Env A) (i X : T A) :
    row c i X = stage (lift c) (w i) (upAt (lift c) (w i))
      (item (lift c) ((lift c).s ·ₗ w i) (w X) ·ₗ var none) := by
  rw [row,wOp,wItem]
  rfl

theorem AllBelow.view (a : AllBelow d) (h : Clean v c) (u : mass v i = 0)
    (s : Stable v d X) (p : View c i X j V) (l : nodes V < d) : mass v V = mass v X := by
  cases p with
  | now g b =>
    rw [nodes] at l
    rw [mass,redMass g (h.front u),Nat.zero_add,s (by omega) (erase b)]
  | later g =>
    rw [rowOpen] at g
    rw [nodes] at l
    have e := (weightW v i).trans u
    have w := h.lifted.next e
    have k := a (by omega) h.lifted e (stableZero (h.lifted.upAt e))
      (Stable.app (noStage _ _ _ _) (a.item h.lifted w s.weak)
        (stableZero (show mass (push v) (var none) = 0 from rfl))) (erase g)
    have rwitem : mass (push v)
        (stage (lift c) ((lift c).s ·ₗ Stages.w i) (Stages.w X)
          (G (lift c) ·ₗ ((lift c).s ·ₗ Stages.w i))) = mass v X :=
      (h.lifted.item w _).trans (weightW _ _)
    rw [mass,h.lifted.upAt e,rwitem,Nat.zero_add] at k
    exact k

theorem weightExact (c : Env A) (i X t Z : T A) (v : A → Nat)
    (a : AllBelow (nodes Z)) (h : Clean v c) (u : mass v i = 0)
    (s : Stable v (nodes Z) X) (b : Stable v (nodes Z) t) (r : Red (stage c i X t) Z) :
    mass v Z = mass v X + mass v t := by
  obtain ⟨_,g⟩ := Directed.Budget.count r
  obtain ⟨_,_,_,_,e,rfl,w,o⟩ := stageCases g
  obtain ⟨l,y,f⟩ := a.traveled h u s b e
  rw [mass,a.view h u l w (by rw [nodes]; omega),y (by rw [nodes]; omega) (erase o),f]

theorem allBelow (d : Nat) : AllBelow d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro A v c i X t Z l h u s b r
    exact weightExact c i X t Z v (ih _ l) h u
      (s.smaller (Nat.le_of_lt l)) (b.smaller (Nat.le_of_lt l)) r

theorem copies (h : Clean v c) (u : mass v i = 0)
    (r : Red (item c i (var x)) Z) : mass v Z = v x := by
  have y : Stable v (nodes Z) (var x) := by
    intro q _ a
    have l : Rigid (var x) := by intro _ f; cases f; rfl
    rw [l.eq a]
  have g := weightExact c i _ _ Z v (allBelow _) h u y (stableZero (h.terminal u)) r
  rw [h.terminal u,Nat.add_zero] at g
  exact g

#print axioms weightExact
#print axioms copies

end FrontierResearch.Cuts

```
