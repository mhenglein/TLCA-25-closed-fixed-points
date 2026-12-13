import FrontierResearch.Shorten

/-! The literal head calculations of Statman and Barendregt,
    Applications of Plotkin-terms, Definition 2.3, pp. 7–9.
    No assumptions on enumeration or arithmetic. -/
namespace FrontierResearch.Stages
open T WeakHead Recurrence
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n p q : T A} {i : Nat}

theorem fire {b : T (Option A)} (e : sub (plug m) b = n) :
    WeakHead.Head (lam b ·ₗ m) n := e ▸ WeakHead.Head.root

theorem left (h : Path m n) (t : T A) : Path (m ·ₗ t) (n ·ₗ t) := by
  induction h with
  | refl => exact .refl
  | step r _ ih => exact .step (.left r) ih

/-- Keep the number of head steps to allow any finite number of blocks. -/
inductive Trace : Nat → T A → T A → Prop where
  | refl {m : T A} : Trace 0 m m
  | step {m n p : T A} {i : Nat} : WeakHead.Head m n → Trace i n p → Trace (i+1) m p

theorem count (h : Path m n) : ∃ i, Trace i m n := by
  induction h with
  | refl => exact ⟨_,.refl⟩
  | step a _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.step a k⟩

/-- An application either retains the argument or consumes it before
    continuing with strictly fewer remaining steps. -/
theorem cut {b : T (Option A)} (h : Path m (lam b)) (r : Trace i (m ·ₗ n) p) :
    (∃ u, p = u ·ₗ n ∧ Trace i m u ∧ Path u (lam b)) ∨
    ∃ j, j < i ∧ Trace j (sub (plug n) b) p := by
  generalize e : lam b = z at h
  induction h generalizing i with
  | refl =>
    cases e
    cases r with
    | refl => exact .inl ⟨_,rfl,.refl,.refl⟩
    | step a k => cases a with
      | root => exact .inr ⟨_,Nat.lt_succ_self _,k⟩
      | left f => cases f
  | step a k ih =>
    cases r with
    | refl => exact .inl ⟨_,rfl,.refl,.step a k⟩
    | step g d =>
      cases g with
      | root => cases a
      | left l =>
        cases a.det l
        rcases ih d e with ⟨u,q,r,w⟩ | ⟨j,v,y⟩
        · exact .inl ⟨u,q,.step a r,w⟩
        · exact .inr ⟨j,Nat.lt_succ_of_lt v,y⟩

theorem stop {b : T (Option A)} (h : Trace i (lam b) p) : p = lam b := by
  cases h with
  | refl => rfl
  | step a => cases a

def w (m : T A) := ren some m

/-- Partial applications after substituting f,g,x. -/
def a3 (a e s f g x : T A) : T A :=
  lam (lam (w (w f) ·ₗ w (w x) ·ₗ (w (w a) ·ₗ (w (w e) ·ₗ w (w x))) ·ₗ
    (w (w f) ·ₗ (w (w s) ·ₗ w (w x)) ·ₗ var (some none) ·ₗ
      (w (w g) ·ₗ (w (w s) ·ₗ w (w x))) ·ₗ var none)))

def auxA (a e s : T A) : T A :=
  lam (lam (lam (a3 (w (w (w a))) (w (w (w e))) (w (w (w s)))
    (var (some (some none))) (var (some none)) (var none))))

def b2 (a e s d f g : T A) : T A :=
  lam (w f ·ₗ (w s ·ₗ var none) ·ₗ (w a ·ₗ (w e ·ₗ (w d ·ₗ var none))) ·ₗ
    (w g ·ₗ (w s ·ₗ var none)) ·ₗ (w g ·ₗ var none))

def auxB (a e s d : T A) : T A :=
  lam (lam (b2 (w (w a)) (w (w e)) (w (w s)) (w (w d)) (var (some none)) (var none)))

theorem a3Sub {B : Type} (ρ : A → T B) (a e s f g x : T A) :
    sub ρ (a3 a e s f g x) = a3 (sub ρ a) (sub ρ e) (sub ρ s) (sub ρ f)
      (sub ρ g) (sub ρ x) := by
  simp only [a3,w,sub,BohmSeed.shift,up,ren]

theorem b2Sub {B : Type} (ρ : A → T B) (a e s d f g : T A) :
    sub ρ (b2 a e s d f g) = b2 (sub ρ a) (sub ρ e) (sub ρ s) (sub ρ d)
      (sub ρ f) (sub ρ g) := by
  simp only [b2,w,sub,BohmSeed.shift,up]

theorem pathA (a e s f g x : T A) :
    Path (auxA a e s ·ₗ f ·ₗ g ·ₗ x) (a3 a e s f g x) := by
  unfold auxA
  apply Path.step (.left (.left .root))
  simp only [sub,a3Sub,w,BohmSeed.shift,up,plug,cancel]
  apply Path.step (.left .root)
  simp only [sub,a3Sub,BohmSeed.shift,up,plug,cancel]
  apply Path.step .root
  simp only [a3Sub,sub,plug,cancel]
  exact .refl

theorem pathB (a e s d f g : T A) :
    Path (auxB a e s d ·ₗ f ·ₗ g) (b2 a e s d f g) := by
  unfold auxB
  apply Path.step (.left .root)
  simp only [sub,b2Sub,w,BohmSeed.shift,up,plug,cancel]
  apply Path.step .root
  simp only [b2Sub,sub,plug,cancel]
  exact .refl

def D : T A :=
  lam (lam (var none ·ₗ (var (some none) ·ₗ var (some none) ·ₗ var none)))
def Y : T A := D ·ₗ D
def fixF (a g : T A) : T A := Y ·ₗ lam (w a ·ₗ var none ·ₗ w g)
def fixG (a b : T A) : T A := Y ·ₗ lam (w b ·ₗ fixF (w a) (var none) ·ₗ var none)

theorem fixedUnroll (v : T A) : Path (Y ·ₗ v) (v ·ₗ (Y ·ₗ v)) := by
  exact .step (.left .root) (.step .root .refl)

theorem pathF (a g : T A) : Path (fixF a g) (a ·ₗ fixF a g ·ₗ g) := by
  unfold fixF
  refine (fixedUnroll _).trans (.step (fire ?_) .refl)
  simp only [sub,w,plug,cancel]

theorem pathG (a b : T A) : Path (fixG a b) (b ·ₗ fixF a (fixG a b) ·ₗ fixG a b) := by
  unfold fixG
  refine (fixedUnroll _).trans (.step (fire ?_) .refl)
  simp only [fixF,sub,w,plug,BohmSeed.shift,cancel]
  rfl

/-- The one open name is a. -/
abbrev Body := T (Option Empty)
def a : Body := var none
structure Data where
  e : Closed
  s : Closed
  d : Closed
  t : Closed

def index (c : Data) : Nat → Closed
  | 0 => c.t
  | k+1 => c.s ·ₗ index c k

def entry (c : Data) (k : Nat) := c.e ·ₗ index c k
def twice (c : Data) (k : Nat) := c.e ·ₗ (c.d ·ₗ index c k)
def Listed (c : Data) (X : Closed) : Prop :=
  ∃ k, Beta X (entry c k) ∨ Beta X (twice c k)

def fstAux (c : Data) := auxA a (w c.e) (w c.s)
def sndAux (c : Data) := auxB a (w c.e) (w c.s) (w c.d)
def G (c : Data) := fixG (fstAux c) (sndAux c)
def F (c : Data) := fixF (fstAux c) (G c)
def gAt (c : Data) (k : Nat) := G c ·ₗ w (index c k)
def fAt (c : Data) (k : Nat) := F c ·ₗ w (index c k)
def op (c : Data) (k : Nat) (M : Closed) := fAt c k ·ₗ (a ·ₗ w M)
def stage (c : Data) (k : Nat) (M : Closed) (R : Body) := op c k M ·ₗ R
def item (c : Data) (k : Nat) (M : Closed) := stage c k M (gAt c k)

/-- Insert an extra outer binder for the original payload. -/
def body (c : Data) : Shorten.Template :=
  ren (Option.map some) (fAt c 0) ·ₗ (var none ·ₗ var (some none)) ·ₗ
    ren (Option.map some) (gAt c 0)
def classifier (c : Data) : Closed := Shorten.fn (body c)

theorem dropOuter (X : Closed) (m : Body) :
    sub (up (plug X)) (ren (Option.map some) m) = m := by
  rw [subRen]
  have e : (fun x : Option Empty => up (plug X) (Option.map some x)) = var := by
    funext x; cases x with
    | none => rfl
    | some x => nomatch x
  rw [e,subId]

theorem outBody (c : Data) (M : Closed) :
    Shorten.out (body c) M = lam (item c 0 M) := by
  simp only [Shorten.out,body,sub,dropOuter]
  rfl

def row (c : Data) (k : Nat) (M : Closed) :=
  w (op c k (entry c k)) ·ₗ (w (item c (k+1) M) ·ₗ var none)

theorem fill (c : Data) (k : Nat) (M : Closed) (R : Body) :
    sub (plug R) (row c k M) =
      stage c k (entry c k) (item c (k+1) M ·ₗ R) := by
  simp only [row,stage,w,sub,plug,cancel]

def closeName : Option (Option Empty) → Option Empty := fun _ => none

theorem closeW (m : Body) : ren closeName (w m) = m := by
  rw [w,renRen,BohmSeed.renAsSub]
  have e : (fun x : Option Empty => var (closeName (some x))) = var := by
    funext x; cases x with
    | none => rfl
    | some x => nomatch x
  rw [e,subId]

theorem openRow (c : Data) (k : Nat) (M : Closed) :
    ren closeName (row c k M) = stage c k (entry c k) (item c (k+1) M ·ₗ a) := by
  simp only [row,ren,closeW]
  rfl

theorem reachRow (c : Data) (k : Nat) (M : Closed) :
    Path (op c k M) (lam (row c k M)) := by
  have e := (left (pathF (fstAux c) (G c)) (w (index c k))).trans
    (pathA a (w c.e) (w c.s) (F c) (G c) (w (index c k)))
  refine (left e (a ·ₗ w M)).trans (.step (fire ?_) .refl)
  simp only [w,sub,BohmSeed.shift,plug,up,cancel,ren]
  rfl

def beforeG (c : Data) := b2 a (w c.e) (w c.s) (w c.d) (F c) (G c)

theorem reachG (c : Data) : Path (G c) (beforeG c) :=
  (pathG (fstAux c) (sndAux c)).trans
    (pathB a (w c.e) (w c.s) (w c.d) (F c) (G c))

theorem finalG (c : Data) (k : Nat) :
    WeakHead.Head (beforeG c ·ₗ w (index c k))
      (item c (k+1) (twice c k) ·ₗ gAt c k) := by
  unfold beforeG b2
  apply fire
  simp only [w,sub,cancel,plug]
  rfl

variable {c : Data} {k : Nat} {M N : Closed} {R U V Z : Body}

theorem already {b : T (Option A)} (h : Path (lam b) p) : lam b = p := by
  cases h with
  | refl => rfl
  | step a => cases a

theorem block (r : Trace i (stage c k M R) Z) :
    (∃ v, Z = v ·ₗ (a ·ₗ w M) ·ₗ R) ∨ Z = lam (row c k M) ·ₗ R ∨
    ∃ j, j < i ∧ Trace j (stage c k (entry c k) (item c (k+1) M ·ₗ R)) Z := by
  rcases cut (reachRow c k M) r with ⟨u,rfl,h,t⟩ | ⟨j,l,f⟩
  · have e := (left (pathF (fstAux c) (G c)) (w (index c k))).trans
      (pathA a (w c.e) (w c.s) (F c) (G c) (w (index c k)))
    rcases cut e h with ⟨v,rfl,_⟩ | ⟨_,_,k⟩
    · exact .inl ⟨_,rfl⟩
    · have g := stop k
      rw [g] at t
      exact .inr (.inl (congrArg (fun f => f ·ₗ R) (g.trans (already t))))
  · rw [fill] at f
    exact .inr (.inr ⟨j,l,f⟩)

/-- Description changes along complete blocks. -/
inductive Travel (c : Data) (k : Nat) : Closed → Body → Closed → Body → Prop where
  | refl {M : Closed} {R : Body} : Travel c k M R M R
  | more {M N : Closed} {R U : Body} :
      Travel c k (entry c k) (item c (k+1) M ·ₗ R) N U → Travel c k M R N U

theorem stopped {i : Nat} {M : Closed} {R : Body} (r : Trace i (stage c k M R) Z) :
    ∃ N U, Travel c k M R N U ∧
      ((∃ v, Z = v ·ₗ (a ·ₗ w N) ·ₗ U) ∨ Z = lam (row c k N) ·ₗ U) := by
  rcases block r with h | h | ⟨j,l,e⟩
  · exact ⟨_,_,.refl,.inl h⟩
  · exact ⟨_,_,.refl,.inr h⟩
  · obtain ⟨_,_,t,p⟩ := stopped e
    exact ⟨_,_,.more t,p⟩
termination_by i

inductive View (c : Data) (k : Nat) (M : Closed) : Body → Prop where
  | visible {v : Body} {N : Closed} :
      Red M N → View c k M (v ·ₗ (a ·ₗ w N))
  | pending {b : T (Option (Option Empty))} :
      Red (stage c k (entry c k) (item c (k+1) M ·ₗ a)) (ren closeName b) →
      View c k M (lam b)

theorem visible {v : Body} (d : Below (v ·ₗ (a ·ₗ w M)) U) : View c k M U := by
  cases d with
  | app _ h =>
    obtain ⟨_,r,s⟩ := factor h
    cases r with
    | step j => cases j with | left j => cases j
    | refl =>
      cases s with
      | app e t =>
        cases e
        obtain ⟨_,k,rfl⟩ := unrename _ t
        exact .visible k

/-- Covers all finite reductions, even under the pending binder. -/
theorem stageCases (h : Red (stage c k M R) Z) :
    ∃ N U v t, Travel c k M R N U ∧ Z = v ·ₗ t ∧ View c k N v ∧ Red U t := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  obtain ⟨_,_,t,u⟩ := stopped d
  rcases u with ⟨v,rfl⟩ | rfl
  · cases r with | app l g => exact ⟨_,_,_,_,t,rfl,visible l,g⟩
  · cases r with
    | app l g =>
      cases l with
      | lam z =>
        refine ⟨_,_,_,_,t,rfl,.pending ?_,g⟩
        rw [←openRow]
        exact z.map (fun e => e.rename closeName)

theorem noLam {b : T (Option (Option Empty))} (h : Red (stage c k M R) (lam b)) :
    False := by
  obtain ⟨_,_,_,_,_,e,_⟩ := stageCases h
  cases e

theorem nonempty (h : Red (item c (k+1) M ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Red (item c (k+1) M) v ∧ Red R t := by
  generalize e : item c (k+1) M = u at h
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

theorem gCases (h : Red (gAt c k) Z) :
    (∃ v t b, Z = v ·ₗ t ∧ Red v (lam b)) ∨
    Red (item c (k+1) (twice c k) ·ₗ gAt c k) Z := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  rcases cut (reachG c) d with ⟨u,rfl,_,l⟩ | ⟨_,_,t⟩
  · cases r with
    | app j _ =>
      obtain ⟨_,x,y⟩ := j.red.confluent l.red
      obtain ⟨_,rfl,_⟩ := Shorten.binder y
      exact .inl ⟨_,_,_,rfl,x⟩
  · right
    have eq := (WeakHead.Head.root (x := w (index c k))).det (finalG c k)
    rw [eq] at t
    have z : ∀ {A : Type} {m n : T A} {i}, Trace i m n → Red m n := by
      intro _ _ _ _ tr
      induction tr with
      | refl => exact .refl
      | step a _ ih => exact .step a.par ih
    exact (z t).trans r.red

end FrontierResearch.Stages
