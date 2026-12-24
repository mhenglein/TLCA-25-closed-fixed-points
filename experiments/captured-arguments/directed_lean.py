"""Lean stdin tests for directed certificates and specialization under binders."""
print(r"""import FrontierResearch.Equations
import FrontierResearch.ZeroReturn.Search
import FrontierResearch.FiniteReturn.Wait
import FrontierResearch.FastestPoint.Development
open FrontierResearch FrontierResearch.T
open FrontierResearch.FastestPoint.Development FrontierResearch.Directed.Budget
set_option autoImplicit false
namespace StreamCheck
local infixl:70 " ·ₗ " => T.app

abbrev Row := T Unit
def layers : Nat → Row → Row
  | 0, p => p
  | k+1, p => var () ·ₗ layers k p

variable {x y z t : Row} {i j k m n r : Nat}
theorem commute (i j : Nat) (x : Row) :
    layers i (layers j x) = layers j (layers i x) := by
  have aux (a b : Nat) : layers a (layers b x) = layers (b+a) x := by
    induction a with
    | zero => rfl
    | succ a ih => rw [layers, ih, ← Nat.add_assoc, layers]
  rw [aux,aux,Nat.add_comm]

theorem next (h : Red x y) : Red (dev x) (dev y) := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact .step (finish (finish e)) ih

def wave : Nat → Row → Row
  | 0, x => x
  | m+1, x => wave m (dev x)

theorem more (m : Nat) (h : Red x y) : Red (wave m x) (wave m y) := by
  induction m generalizing x y with
  | zero => exact h
  | succ m ih => exact ih (next h)

theorem cover (h : Rounds i x y) : Red y (wave i x) := by
  induction h with
  | done => exact .refl
  | more e _ ih =>
    apply Red.trans ih
    apply more
    exact .step (finish e) .refl

theorem continued (p : Par (var () ·ₗ x) y) :
    ∃ t, y = var () ·ₗ t ∧ Par x t := by
  cases p with
  | app a b => cases a; exact ⟨_,rfl,b⟩

theorem after (h : Red (var () ·ₗ x) y) :
    ∃ t, y = var () ·ₗ t ∧ Red x t := by
  generalize eq : var () ·ₗ x = z at h
  induction h generalizing x with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step a _ ih =>
    cases eq
    obtain ⟨_,rfl,p⟩ := continued a
    obtain ⟨_,e,q⟩ := ih rfl
    exact ⟨_,e,.step p q⟩

theorem expose (h : Red (layers k x) y) :
    ∃ t, y = layers k t ∧ Red x t := by
  induction k generalizing y with
  | zero => exact ⟨_,rfl,h⟩
  | succ k ih =>
    obtain ⟨_,rfl,a⟩ := after h
    obtain ⟨_,rfl,d⟩ := ih a
    exact ⟨_,rfl,d⟩

theorem one (x : Row) (k : Nat) : dev (layers k x) = layers k (dev x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (app (var ())) ih

theorem give (k : Nat) (h : layers k x = layers k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (app.inj h).2

-- Same pruning of the infinite unary path. A head already in the syntax
-- is kept. The use of these two closure properties is explicit.
structure Prune (L : Row → Row → Prop) : Prop where
  full : ∀ {u v}, L u v → L (dev u) (dev v)
  peeled : ∀ {u v k}, L (layers k u) v → ∃ z, v = layers k z ∧ L u z

def Cert (L : Row → Row → Prop) (r : Nat) (x : Row) :=
  ∃ y, Red x (layers r y) ∧ L x y

variable {L : Row → Row → Prop}
theorem advanced (a : Prune L) (c : Cert L r x) (m : Nat) :
    Cert L r (wave m x) := by
  induction m generalizing x with
  | zero => exact c
  | succ m ih =>
    apply ih
    obtain ⟨q,p,e⟩ := c
    exact ⟨dev q, by simpa only [one] using next p,a.full e⟩

theorem peel (a : Prune L) (c : Cert L r (layers k x)) :
    Cert L r x := by
  obtain ⟨y,t,e⟩ := c
  obtain ⟨z,rfl,g⟩ := a.peeled e
  rw [commute] at t
  obtain ⟨w,h,d⟩ := expose t
  rw [← give _ h] at d
  exact ⟨_,d,g⟩

-- Take a unary tail of any beta-equivalent representative.
theorem tail (a : Prune L) (c : Cert L r x)
    (e : Beta x (layers k t)) : ∃ v, Red t v ∧ Cert L r v := by
  obtain ⟨w,l,u⟩ := churchRosser.mp e
  obtain ⟨i,p⟩ := count l
  have q := advanced a c i
  obtain ⟨v,b,d⟩ := expose (u.trans (cover p))
  rw [b] at q
  exact ⟨_,d,peel a q⟩

theorem direct (c : Red x (layers r x)) (e : Beta x (layers k t)) :
    ∃ v, Red t v ∧ Red v (layers r v) := by
  have a : Prune Eq := ⟨fun h => congrArg dev h,
    fun h => ⟨_,h.symm,rfl⟩⟩
  obtain ⟨v,d,w,p,rfl⟩ := tail a (r := r) ⟨_,c,rfl⟩ e
  exact ⟨_,d,p⟩


section Support
-- X and Y stand for the positions visited on a segment of P or Q.
-- A complete visit set at an output number is a predicate on addresses.
variable {A : Type} {X Y : Nat → (A → Prop) → Prop}
  {R : A → A → Prop} {E : A → Prop}

def inside (u v : A → Prop) := ∀ a, u a → v a
def image (R : A → A → Prop) (u : A → Prop) := fun a => ∃ b, u b ∧ R b a

-- Records kept by a particular reduction P → f^r Q.
structure Words (X Y : Nat → (A → Prop) → Prop) (r : Nat)
    (R : A → A → Prop) (E : A → Prop) : Prop where
  pos : 0 < r
  single : ∀ {i u v}, X i u → X i v → u = v
  agree : ∀ {i u}, X i u → inside u E → Y i u
  initial : ∀ i, i < r → ∃ u, X i u ∧ inside u E
  lift : ∀ {i u}, Y i u → X (i+r) (image R u)
  closed : ∀ {a b}, E a → R a b → E b

theorem unfolds (d : Words X Y r R E) (k : Nat) :
    ∃ u, X k u ∧ Y k u ∧ inside u E := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < r
    · obtain ⟨u,e,t⟩ := d.initial _ h
      exact ⟨_,e,d.agree e t,t⟩
    · have := d.pos
      obtain ⟨u,_,v,t⟩ := ih (k-r) (by omega)
      have e := d.lift v
      rw [Nat.sub_add_cancel (by omega)] at e
      have z : inside (image R u) E := by
        rintro a ⟨b,hb,c⟩
        exact d.closed (t b hb) c
      exact ⟨_,e,d.agree e z,z⟩

def Hits (X : Nat → (A → Prop) → Prop) (a : A) :=
  ∃ i u, X i u ∧ u a

inductive Reach (X : Nat → (A → Prop) → Prop) (r : Nat)
    (R : A → A → Prop) : A → Prop where
  | base {i u a} : i < r → X i u → u a → Reach X r R a
  | next {a b} : Reach X r R a → R a b → Reach X r R b

theorem hitsInside (d : Words X Y r R E) {k u} (e : X k u) : inside u E := by
  obtain ⟨v,h,_,t⟩ := unfolds d k
  rw [d.single e h]
  exact t

theorem exactVisit (d : Words X Y r R E) (a : A) :
    Hits X a ↔ Reach X r R a := by
  constructor
  · rintro ⟨k,u,p,h⟩
    induction k using Nat.strongRecOn generalizing a u with
    | ind k ih =>
      by_cases t : k < r
      · exact .base t p h
      have := d.pos
      obtain ⟨v,q,z,_⟩ := unfolds d (k-r)
      have w := d.lift z
      rw [Nat.sub_add_cancel (by omega)] at w
      rw [d.single p w] at h
      obtain ⟨b,hb,c⟩ := h
      exact .next (ih (k-r) (by omega) b v q hb) c
  · intro k
    induction k with
    | base _ h t => exact ⟨_,_,h,t⟩
    | next _ h ih =>
      obtain ⟨i,u,p,t⟩ := ih
      exact ⟨_,_,d.lift (d.agree p (hitsInside d p)),_,t,h⟩

-- A finite sample through n is exhaustive as soon as it is closed.
def Sample (X : Nat → (A → Prop) → Prop) (n : Nat) (a : A) :=
  ∃ i u, i < n ∧ X i u ∧ u a

theorem cutoff (d : Words X Y r R E) (nr : r ≤ n)
    (h : ∀ a b, Sample X n a → R a b → Sample X n b) :
    ∀ a, Hits X a ↔ Sample X n a := by
  intro a
  constructor
  · intro t
    have b := (exactVisit d a).mp t
    clear t
    induction b with
    | base lt e p => exact ⟨_,_,Nat.lt_of_lt_of_le lt nr,e,p⟩
    | next _ e ih => exact h _ _ ih e
  · rintro ⟨_,_,_,e,p⟩
    exact ⟨_,_,e,p⟩
end Support

section Inline
def put (p : Row) {A : Type} (u : T A) := sub (fun _ => u) p

-- f marks the unary head, w an omitted subtree. Nothing is assumed
-- about the expansion of w. Other names include surrounding binders.
inductive Pack (p : Row) : {A : Type} → A → A → T A → T A → Prop
 | letter {A : Type} {f w i : A} : i ≠ f → Pack p f w (var i) (var i)
 | any {A : Type} {f w : A} {u : T A} : Pack p f w (var w) u
 | bind {A : Type} {f w : A} {b c : T (Option A)} :
    Pack p (some f) (some w) b c → Pack p f w (lam b) (lam c)
 | pair {A : Type} {f w : A} {s t u v : T A} :
    Pack p f w s u → Pack p f w t v → Pack p f w (s ·ₗ t) (u ·ₗ v)
 | box {A : Type} {f w : A} {t v : T A} :
    Pack p f w t v → Pack p f w (var f ·ₗ t) (put p v)

variable {A B : Type} {f w : A} {g b : B} {m n l u v : T A} {p q : Row}

theorem Pack.rename (h : Pack p f w m n) (a : A → B)
    (i : ∀ x y, a x = a y → x = y) : Pack p (a f) (a w) (ren a m) (ren a n) := by
  induction h generalizing B with
  | letter k => exact .letter (fun e => k (i _ _ e))
  | any => exact .any
  | bind _ ih =>
    apply Pack.bind
    apply ih (Option.map a)
    intro x y e
    cases x <;> cases y <;> simp at e ⊢
    exact i _ _ e
  | pair _ _ ih jh => exact .pair (ih a i) (jh a i)
  | box _ ih =>
    simp only [ren,put,renSub]
    exact .box (ih a i)

theorem Pack.change (h : Pack p f w m n) (s t : A → T B)
    (sf : s f = var g) (sw : s w = var b)
    (st : ∀ i, i ≠ f → Pack p g b (s i) (t i)) :
    Pack p g b (sub s m) (sub t n) := by
  induction h generalizing B with
  | letter k => exact st _ k
  | any => rw [sub,sw]; exact .any
  | bind _ ih =>
    apply Pack.bind
    apply ih (up s) (up t)
    · rw [up,sf]; rfl
    · rw [up,sw]; rfl
    · intro j e
      cases j with
      | none => exact .letter (by simp)
      | some x =>
        have u := st x (fun d => e (congrArg some d))
        exact u.rename some (fun _ _ => Option.some.inj)
  | pair _ _ ih jh => exact .pair (ih s t sf sw st) (jh s t sf sw st)
  | box _ ih =>
    simp only [sub,sf,put,subSub]
    exact .box (ih s t sf sw st)

theorem Pack.applyBody {s t : T (Option A)} (h : Pack p (some f) (some w) s t)
    (a : Pack p f w m n) : Pack p f w (sub (plug m) s) (sub (plug n) t) := by
  apply h.change (plug m) (plug n) (g := f) (b := w) rfl rfl
  intro j e
  cases j with
  | none => exact a
  | some x => exact .letter (fun k => e (congrArg some k))

-- Neither an opaque operand nor an entire displayed unary call may
-- be the operator of an application in the retained syntax.
def Stays (f w : A) (t : T A) : Prop :=
  t ≠ var w ∧ ∀ x, t ≠ var f ·ₗ x

def Safe : {A : Type} → A → A → T A → Prop
  | _, _, _, var _ => True
  | _, f, w, lam t => Safe (some f) (some w) t
  | _, f, w, app s t => Stays f w s ∧ Safe f w s ∧ Safe f w t

theorem Pack.shape (h : Pack p f w m n) (e : Stays f w m) :
    (∃ y, n = lam y) → ∃ x, m = lam x := by
  intro u
  cases h with
  | letter k => obtain ⟨_,a⟩ := u; cases a
  | any => exact False.elim (e.1 rfl)
  | bind _ => exact ⟨_,rfl⟩
  | pair _ _ => obtain ⟨_,a⟩ := u; cases a
  | box _ => exact False.elim (e.2 _ rfl)

theorem beforeApp {m n : T A} (no : ¬ ∃ x, m = lam x) :
    dev (m ·ₗ n) = dev m ·ₗ dev n := by
  cases m with
  | var => rfl
  | app => rfl
  | lam _ => exact False.elim (no ⟨_,rfl⟩)

def Layer (p q : Row) : Prop :=
  ∀ {A : Type} (u : T A), Red (dev (put p u)) (put q (dev u))

theorem putRed (p : Row) (h : Red u v) : Red (put p u) (put p v) :=
  Red.map (f := put p) (fun d => (Par.refl _).subst (fun _ => d)) h

theorem Pack.unbind {s : T (Option A)} (h : Pack p f w (lam s) n) :
    ∃ t, n = lam t ∧ Pack p (some f) (some w) s t := by
  cases h with
  | bind e => exact ⟨_,rfl,e⟩

theorem Pack.full (d : Layer p q) (h : Pack p f w m n) (e : Safe f w m) :
    ∃ t, Red (dev n) t ∧ Pack q f w (dev m) t := by
  induction h with
  | letter k => exact ⟨_,.refl,.letter k⟩
  | any => exact ⟨_,.refl,.any⟩
  | bind _ ih =>
    obtain ⟨_,r,s⟩ := ih e
    exact ⟨_,.lam r,.bind s⟩
  | @box A f w t v _ ih =>
    obtain ⟨_,r,s⟩ := ih e.2.2
    exact ⟨_,(d v).trans (putRed q r),.box s⟩
  | @pair A f w s t u v l r ih jh =>
    obtain ⟨a,ra,pa⟩ := ih e.2.1
    obtain ⟨b,rb,pb⟩ := jh e.2.2
    by_cases test : ∃ y, s = lam y
    · obtain ⟨y,rfl⟩ := test
      obtain ⟨z,rfl,_⟩ := l.unbind
      obtain ⟨z',rfl,hz⟩ := pa.unbind
      obtain ⟨_,p⟩ := count ra
      obtain ⟨_,e',hz'⟩ := binder p
      cases T.lam.inj e'
      have l1 := Red.map (f := sub (plug (dev v))) (fun h => h.contract (.refl _)) (erase hz')
      have l2 := Red.map (f := fun t => sub (plug t) z') (fun h => (Par.refl _).contract h) rb
      have er := l1.trans l2
      exact ⟨_,er,hz.applyBody pb⟩
    · rw [beforeApp (fun t => test (l.shape e.1 t)),beforeApp test]
      exact ⟨_,ra.app rb,.pair pa pb⟩
end Inline

section Protected
variable {A B : Type} {w : A} {m : T A} {p q : Row}
def shield : {A : Type} → A → T A → Prop
 | _, _, var _ => True
 | _, w, lam t => shield (some w) t
 | _, w, app a b => a ≠ var w ∧ shield w a ∧ shield w b

def risks (s : A → T B) (w : A) := ∀ x y, s x = lam y → x = w
theorem risks.upward {s : A → T B} (h : risks s w) : risks (up s) (some w) := by
  intro x y e
  cases x with
  | none => cases e
  | some i =>
    rw [up] at e
    generalize i0 : s i = t at e
    cases t with
    | var => cases e
    | app => cases e
    | lam _ => exact congrArg some (h _ _ i0)

theorem raised (s : A → T B) :
    (fun x => dev (up s x)) = up (fun x => dev (s x)) := by
  funext x
  cases x with
  | none => rfl
  | some i => rw [up,up,devRen]

theorem safeSub {s : A → T B} (a : shield w m) (h : risks s w) :
    dev (sub s m) = sub (fun x => dev (s x)) (dev m) := by
  induction m generalizing B with
  | var => rfl
  | lam _ ih =>
    rw [sub,dev,dev,sub,ih a h.upward,raised]
  | app u v ih jh =>
    have l := ih a.2.1 h
    have r := jh a.2.2 h
    cases u with
    | var x =>
      have bad : ¬ ∃ y, s x = lam y := by
        rintro ⟨z,t⟩
        exact a.1 (congrArg var (h _ _ t))
      rw [sub,sub,beforeApp bad,r]
      rfl
    | app u' t =>
      exact (congrArg (fun d => app d (dev (sub s v))) l).trans
        (congrArg (app _) r)
    | lam b =>
      rw [sub,dev,dev,sub] at l
      rw [sub,sub,dev,dev,contractSub,r,T.lam.inj l]

theorem protectedLayer (ok : shield () p) (path : Red (dev p) q) : Layer p q := by
  intro A u
  have e : risks (fun _ : Unit => u) () := by intro x _ _; cases x; rfl
  rw [put,safeSub ok e]
  exact path.map (f := sub (fun _ => dev u)) (fun a => a.subst fun _ => .refl _)
end Protected

section Endpoint
def eta (x : Row) : Row := sub (fun _ => lam (var (some ()) ·ₗ var none)) x
theorem insertLayer (x : Row) (k : Nat) :
    Par (eta (layers k x)) (layers k (eta x)) := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    exact Par.root (.refl (var (some ()) ·ₗ var none)) ih

theorem etaProof (h : Red x (layers r y)) : Red (eta x) (layers r (eta y)) :=
  (Red.map (f := eta) (fun p => p.subst (fun _ => .refl _)) h).trans
    (.step (insertLayer _ _) .refl)
end Endpoint

section Consequences
-- A menu is closed under taking one predecessor up to equality.
-- Installing each successor at the anchor is enough even on orbits
-- without any period.
variable {D : Type} {U : D → D} {C : D → Prop} {a : D}

theorem collapse (cover : ∀ x, C x → ∃ y, C y ∧ x = U y)
    (link : ∀ y, C y → U y = a) (x : D) (h : C x) : x = a := by
  obtain ⟨y,q,e⟩ := cover x h
  exact e.trans (link _ q)

-- Unlisted values along the path must either visit smaller-age
-- data or certify all the used sites by a common finite cutoff.
def Has (U : D → D) : Nat → D → Prop
 | 0, _ => True
 | k+1, x => ∃ y, x = U y ∧ Has U k y

structure Run (U : D → D) (C : D → Prop) (limit k : Nat)
    (stream : Nat → D) (ok : Nat → Prop) : Prop where
  preserved : ∀ x, C x → C (U x)
  read : ∀ i y, stream i = U y → ¬ C (stream i) →
    (ok i ∧ y = stream (i+1)) ∨ (∀ n, Has U n y → n ≤ limit)
  exhaust : (∀ i, i < k → ok i) → C (stream 0)

variable {stream : Nat → D} {ok : Nat → Prop}

theorem advance (d : Run U C m k stream ok)
    (n : Nat) (away : ¬ C (stream 0)) (deep : Has U n (stream 0)) :
    ∀ i, m+i < n → ¬ C (stream i) ∧ Has U (n-i) (stream i) ∧ (∀ j, j < i → ok j) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨away,deep,fun _ h => by omega⟩
  | succ i ih =>
    intro r
    obtain ⟨bad,v,all⟩ := ih (by omega)
    rw [show n-i = n-(i+1)+1 by omega] at v
    obtain ⟨y,e,t⟩ := v
    rcases d.read _ _ e bad with step | jump
    · obtain ⟨test,rfl⟩ := step
      refine ⟨fun u => bad (e.symm ▸ d.preserved _ u),t,?_⟩
      intro j hj
      by_cases b : j = i
      · exact b.symm ▸ test
      · exact all _ (by omega)
    · have := jump _ t
      omega

theorem cost (d : Run U C m k stream ok) (away : ¬ C (stream 0))
    (deep : Has U n (stream 0)) : n ≤ m+k := by
  apply Classical.byContradiction
  intro e
  have a := advance d n away deep k (by omega)
  exact away (d.exhaust a.2.2)
end Consequences
#print axioms next
#print axioms cover
#print axioms advanced
#print axioms peel
#print axioms tail
#print axioms direct
#print axioms unfolds
#print axioms exactVisit
#print axioms cutoff
#print axioms Pack.change
#print axioms Pack.applyBody
#print axioms Pack.full
#print axioms safeSub
#print axioms protectedLayer
#print axioms insertLayer
#print axioms etaProof
#print axioms collapse
#print axioms advance
#print axioms cost
end StreamCheck

namespace Pulse
open RawChange.Ground Equations
open Data (D)
open Interpret (iota)
open Factor (I K)
open Injective (it itAdd itCongr box fst snd fstBox sndBox)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {i j m n : Nat}
variable {w u v x y s t f h a b : Closed} {p : Rel}

def Protect (p : Rel) (w : Closed) :=
  ∀ y a b : Closed, p a b → ¬ Extend w y a b

-- Demand a zero in the single-equation protection theorem.
theorem genericZero (d : Detects p) : ∃ w, Zero w ∧ Protect p w := by
  obtain ⟨P,⟨g,u,test⟩,st,no,has⟩ := d
  have wrong (x y : Closed) (e : Beta x y) : ¬ Checked g (x ·ₗ y) := by
    rintro ⟨i,s,j,h⟩
    obtain ⟨a,b,r,q⟩ := Equations.sound x y i s
    rw [r] at h
    exact no a b (Equations.collapse e q) ((test _).mpr ⟨_,h⟩)
  have a : ZeroReturn.Search.Avoid (fun x => ∃ i, Checked g (x ·ₗ Interpret.term i)) :=
    ⟨_,checkedSearch u,wrong,fun _ h => h⟩
  obtain ⟨w,z,r⟩ := ZeroReturn.Search.zeroMiss a
  refine ⟨w,z,?_⟩
  intro y a b ab eq
  obtain ⟨d,k⟩ := Interpret.covers y
  obtain ⟨i,s,x,y,t,l,m⟩ := Equations.complete (Equations.replace k.symm eq)
  obtain ⟨j,e⟩ := (test _).mp (st l.symm m.symm (has a b ab))
  exact r ⟨d,i,s,j,by rw [t]; exact e⟩

-- The two-argument version of G suffices.
def delay (v : Closed) := const (lam (var none ·ₗ ren some v))
def guard := const (const iota)
def trigger (v : Closed) :=
  lam (var none ·ₗ ren some (delay v) ·ₗ ren some guard)
theorem triggerAt (v x : Closed) :
    Beta (trigger v ·ₗ x) (x ·ₗ delay v ·ₗ guard) := by
  apply Beta.root.trans
  rw [sub,sub,cancel,cancel]
  exact .refl
theorem supply (v x y : Closed) : Beta (delay v ·ₗ x ·ₗ y) (y ·ₗ v) := by
  apply (Beta.app (constApply _ _) .refl).trans
  apply Beta.root.trans
  rw [sub,cancel]
  exact .refl
theorem key (v : Closed) : Beta (trigger v ·ₗ trigger v) iota := by
  apply (triggerAt v _).trans
  apply (Beta.app (triggerAt v _) .refl).trans
  apply (Beta.app (supply v _ _) .refl).trans
  exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)
theorem slot (v : Closed) :
    Beta (trigger v ·ₗ (trigger v ·ₗ trigger v)) v := by
  apply (Beta.app .refl (key v)).trans
  apply (triggerAt v _).trans
  apply (Beta.app (Interpret.useIota _) .refl).trans
  apply (Beta.app (supply v _ _) .refl).trans
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

abbrev Small (w : Closed) := Extend w (w ·ₗ w)
theorem anchor (pr : Protect p w) (e : p a b) : ¬ Small w a b := by
  intro h
  apply pr I a b e
  refine least (generated _) ?_ h
  rintro x y ⟨l,r⟩
  subst x
  subst y
  have q : Extend w I w I := .add ⟨rfl,rfl⟩
  exact .chain q (.chain (.base (identFixed I).symm) (.flip (.apply q q)))

def make (w : Closed) : D → Closed
  | .z => w ·ₗ w
  | .p l r => make w l ·ₗ make w r
def compileAt (w t : Closed) := make w (Interpret.encode (Factor.compile t))

theorem made (w v : Closed) (d : D) :
    Extend w (trigger v) (make w d) (Interpret.term d) := by
  induction d with
  | z =>
    have q : Extend w (trigger v) w (trigger v) := .add ⟨rfl,rfl⟩
    exact .chain (.apply q q) (.base (key v))
  | p _ _ i j => exact .apply i j

theorem realize (w v t : Closed) :
    Extend w (trigger v) (compileAt w t) t :=
  .chain (made _ _ _) (.base ((Interpret.encodeSound _).trans (Factor.compileSound t)))

theorem timesTwo (a : Small w x w) (b : Small w y w) : Small w (x ·ₗ y) w :=
  .chain (.apply a b) (.flip (.add ⟨rfl,rfl⟩))

theorem folded (w t : Closed) : Small w (compileAt w t) w := by
  unfold compileAt
  generalize Interpret.encode (Factor.compile t) = d
  induction d with
  | z => exact .flip (.add ⟨rfl,rfl⟩)
  | p _ _ i j => exact timesTwo i j

def rest (w : Closed) : Nat → Closed
  | 0 => w ·ₗ (w ·ₗ w)
  | i+1 => rest w i ·ₗ compileAt w (const I)
def block (w : Closed) (i : Nat) := rest w i ·ₗ compileAt w K
def state (w : Closed) (i : Nat) := block w i ·ₗ compileAt w K
def payload (w : Closed) (i : Nat) := block w i ·ₗ compileAt w (const I)
def input (w : Closed) (i : Nat) := payload w i ·ₗ point w
def tailV (v : Closed) : Nat → Closed
  | 0 => v
  | i+1 => snd (tailV v i)
def atV (v : Closed) (i : Nat) := fst (tailV v i)

theorem tailSmall (w : Closed) (i : Nat) : Small w (rest w i) w := by
  induction i with
  | zero =>
    have r : Small w w w := .base .refl
    exact timesTwo r (timesTwo r r)
  | succ i ih => exact timesTwo ih (folded _ _)

theorem small (w : Closed) (i : Nat) :
    Small w (state w i) w ∧ Small w (input w i) (point w) := by
  have a : Small w (block w i) w := timesTwo (tailSmall w i) (folded _ _)
  exact ⟨timesTwo a (folded _ _),
    .chain (.apply (timesTwo a (folded _ _)) (.base .refl)) (.base (pointFixed w))⟩

theorem readRest (w v : Closed) (i : Nat) :
    Extend w (trigger v) (rest w i) (tailV v i) := by
  induction i with
  | zero =>
    have q : Extend w (trigger v) w (trigger v) := .add ⟨rfl,rfl⟩
    exact .chain (.apply q (.apply q q)) (.base (slot v))
  | succ i ih => exact .apply ih (realize _ _ _)

theorem readPair (w : Closed) (e : Beta (atV v i) (box s (const x))) :
    Extend w (trigger v) (state w i) s ∧ Extend w (trigger v) (input w i) x := by
  have l : Extend w (trigger v) (block w i) (box s (const x)) :=
    .chain (.apply (readRest _ _ _) (realize _ _ _)) (.base e)
  exact ⟨.chain (.apply l (realize _ _ _)) (.base (fstBox _ _)),
    .chain (.apply (.chain (.apply l (realize _ _ _)) (.base (sndBox _ _))) (.base .refl))
      (.base (constApply _ _))⟩

theorem pass (a v : Closed) (i : Nat) :
    Beta (tailV (box a v) (i+1)) (tailV v i) := by
  induction i with
  | zero => exact sndBox _ _
  | succ _ ih => exact .app ih .refl

def build (g : Nat → Closed) : Nat → Closed
  | 0 => I
  | i+1 => box (g 0) (build (fun k => g (k+1)) i)

theorem get (g : Nat → Closed) {i n : Nat} (lt : i < n) :
    Beta (atV (build g n) i) (g i) := by
  induction n generalizing i g with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact fstBox _ _
    | succ i =>
      exact (Beta.app (pass _ _ _) .refl).trans (ih (fun j => g (j+1)) (by omega))

theorem pick (w s x t y : Closed) (ne : i ≠ j) :
    ∃ v, Extend w (trigger v) (state w i) s ∧ Extend w (trigger v) (input w i) x ∧
      Extend w (trigger v) (state w j) t ∧ Extend w (trigger v) (input w j) y := by
  let g := fun l => if l = i then box s (const x) else box t (const y)
  have l := get g (n := i+j+1) (i := i) (by omega)
  have r := get g (n := i+j+1) (i := j) (by omega)
  rw [show g i = box s (const x) by simp [g]] at l
  rw [show g j = box t (const y) by simp [g,Ne.symm ne]] at r
  exact ⟨_,(readPair w l).1,(readPair w l).2,readPair w r⟩

def Law (f h : Closed) := ∀ s x : Closed, Beta (f ·ₗ (h ·ₗ s ·ₗ (s ·ₗ x))) (h ·ₗ s ·ₗ x)
def row (w h : Closed) (i k : Nat) :=
  h ·ₗ state w i ·ₗ it (state w i) k (input w i)
def centre (w h : Closed) := h ·ₗ w ·ₗ point w

theorem undo (law : Law f h) (s x : Closed) (m : Nat) :
    Beta (it f m (h ·ₗ s ·ₗ it s m x)) (h ·ₗ s ·ₗ x) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    rw [Nat.add_comm m 1,itAdd,Nat.add_comm 1 m]
    exact (itCongr .refl _ (law _ _)).trans ih

theorem raised {r : Rel} (q : Theory r) (f : Closed) (m : Nat)
    (e : r a b) : r (it f m a) (it f m b) := by
  induction m with
  | zero => exact e
  | succ _ ih => exact context q _ ih

theorem selected (law : Law f h) (m : Nat) (e : Extend w y (state w i) s)
    (k : Extend w y (input w i) (it s m x)) :
    Extend w y (it f m (row w h i 0)) (h ·ₗ s ·ₗ x) :=
  .chain (raised (generated _) _ _ (.apply (.apply (.base .refl) e) k)) (.base (undo law _ _ _))

theorem completeRow (law : Law f h) (w : Closed) :
    Fixed f (centre w h) ∧
    (∀ i k, Beta (f ·ₗ row w h i (k+1)) (row w h i k)) ∧
    (∀ i k, Small w (row w h i k) (centre w h)) := by
  refine ⟨(Beta.app .refl (Beta.app .refl (pointFixed w).symm)).trans (law _ _),
    fun i k => law _ _,?_⟩
  intro i k
  obtain ⟨e,r⟩ := small w i
  refine Gen.apply (Gen.apply (.base .refl) e) ?_
  induction k with
  | zero => exact r
  | succ k ih => exact .chain (.apply e ih) (.base (pointFixed w))

theorem disjoint (pr : Protect p w) (law : Law f h)
    (d : p (h ·ₗ s ·ₗ x) (h ·ₗ t ·ₗ y)) (ne : i ≠ j) (m n : Nat) :
    ¬ Beta (it f m (row w h i 0)) (it f n (row w h j 0)) := by
  intro e
  obtain ⟨v,g,q,u,l⟩ := pick w s (it s m x) t (it t n y) ne
  exact pr (trigger v) _ _ d
    (.chain (.flip (selected law m g q)) (.chain (.base e) (selected law n u l)))

-- Any one protected failure of the period-r identity excludes that
-- period after any finite number of forward steps on each row.
theorem noReturn (pr : Protect p w) (law : Law f h) {r : Nat}
    (d : p (h ·ₗ s ·ₗ x) (it f r (h ·ₗ s ·ₗ x))) (i m : Nat) :
    ¬ Beta (it f m (row w h i 0)) (it f r (it f m (row w h i 0))) := by
  intro e
  obtain ⟨v,g,q,_⟩ := pick w s (it s m x) I I (Nat.ne_of_lt (Nat.lt_succ_self i))
  have l := selected law m g q
  exact pr (trigger v) _ _ d
    (.chain (.flip l) (.chain (.base e) (raised (generated _) _ _ l)))

theorem proper (pr : Protect p w) (law : Law f h)
    (d : p (h ·ₗ s ·ₗ x) (h ·ₗ t ·ₗ y)) : ¬ Beta w (w ·ₗ w) := by
  intro eq
  have h := (completeRow law w).2.2
  exact disjoint pr law d (by decide : 0 ≠ 1) 0 0
    (Equations.collapse eq (.chain (h 0 0) (.flip (h 1 0))))

-- Actual beta terms and the one generated equation. The range promise
-- is only a beta-unequal adjacent pair at a single closed input.
theorem moving (law : Law f h)
    (d : ¬ Beta (h ·ₗ s ·ₗ x) (f ·ₗ (h ·ₗ s ·ₗ x))) :
    ∃ w, Zero w ∧ Zero (w ·ₗ w) ∧ ¬ Beta w (w ·ₗ w) ∧
      Fixed f (centre w h) ∧
      (∀ i k, Beta (f ·ₗ row w h i (k+1)) (row w h i k)) ∧
      (∀ i k, Small w (row w h i k) (centre w h)) ∧
      (∀ i j, i ≠ j → ∀ m n, ¬ Beta (it f m (row w h i 0)) (it f n (row w h j 0))) ∧
      (∀ i m, ¬ Fixed f (it f m (row w h i 0))) := by
  let a := h ·ₗ s ·ₗ x
  let b := f ·ₗ a
  let l := [(a,b)]
  have z := pairsTest l (by intro u r; simp [l] at r; subst u; exact d)
  obtain ⟨w,g,pr⟩ := genericZero z
  obtain ⟨fp,path,small⟩ := completeRow law w
  have pair : (a,b) ∈ l := by simp [l]
  have c : ∀ i j, i ≠ j → ∀ m n, ¬ Beta (it f m (row w h i 0)) (it f n (row w h j 0)) := by
    intro i j ne m n e
    obtain ⟨v,ai,xi,aj,xj⟩ := pick w s (it s (m+1) x) s (it s n x) ne
    have start := selected law (m+1) ai xi
    have other := raised (generated _) f 1 (selected law n aj xj)
    exact pr (trigger v) _ _ pair (.chain (.flip start) (.chain (.base (.app .refl e)) other))
  refine ⟨w,g,FiniteReturn.Wait.zeroApp g w,?_,fp,path,small,c,?_⟩
  · intro eq
    exact c 0 1 (by decide) 0 0 (Equations.collapse eq (.chain (small 0 0) (.flip (small 1 0))))
  · intro i m e
    exact noReturn pr law (r := 1) (s := s) (x := x) pair i m e.symm

-- When all outputs are fixed, the same localized rows witness
-- Infinite in the exact sense of the repository.
theorem fixedRange (law : Law f h) (st : ∀ s x : Closed, Fixed f (h ·ₗ s ·ₗ x))
    (d : ¬ Beta (h ·ₗ s ·ₗ x) (h ·ₗ t ·ₗ y)) :
    Infinite f ∧ ∃ w, Zero w ∧ Zero (w ·ₗ w) ∧ ¬ Beta w (w ·ₗ w) ∧
      Fixed f (centre w h) ∧ (∀ i, Small w (row w h i 0) (centre w h)) ∧
      (∀ i j, Beta (row w h i 0) (row w h j 0) → i = j) := by
  let l := [(h ·ₗ s ·ₗ x,h ·ₗ t ·ₗ y)]
  have z := pairsTest l (by intro u r; simp [l] at r; subst u; exact d)
  obtain ⟨w,g,pr⟩ := genericZero z
  obtain ⟨fp,_,small⟩ := completeRow law w
  have pair : (h ·ₗ s ·ₗ x,h ·ₗ t ·ₗ y) ∈ l := by simp [l]
  have inj : ∀ i j, Beta (row w h i 0) (row w h j 0) → i = j := by
    intro i j e
    exact Classical.byContradiction (fun ne => disjoint pr law pair ne 0 0 e)
  exact ⟨⟨fun i => row w h i 0,fun _ => st _ _,inj⟩,
    w,g,FiniteReturn.Wait.zeroApp g w,proper pr law pair,fp,fun _ => small _ _,inj⟩

#print axioms genericZero
#print axioms key
#print axioms slot
#print axioms anchor
#print axioms small
#print axioms pick
#print axioms undo
#print axioms completeRow
#print axioms disjoint
#print axioms noReturn
#print axioms proper
#print axioms moving
#print axioms fixedRange
end Pulse
""")
