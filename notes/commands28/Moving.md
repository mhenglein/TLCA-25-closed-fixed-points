# A moving threshold on one side of a fixed-point proof · Lean input

28 December 2026 · [Reproduction](price-replay.md)

See [the argument](price.md) and [the scope of the independent tests](../../reviews/commands28/price.md).

SHA-256 `b91c2345f59929c92fad1480d0e8c1d09a39cc80fe4f6ea48a453ab0cf16316d`

```lean
import FrontierResearch.Directed.Separate
import FrontierResearch.Links
/- Parallel steps with two effort levels. At level false only applications
   with a two-binder operand may fire. Even the unapplied body is unrestricted
   in an ordinary (true) round. Built on the local calculus. See the replay
   note for the adaptation of the Directed and WeakHead arguments. -/
namespace FrontierResearch.Meter28
open T
set_option autoImplicit false
variable {A B : Type} {m n p q : T A} {b : Bool}

def Gate (b : Bool) (n : T A) := b = true ∨ ∃ u, n = lam (lam u)

theorem Gate.rename (g : Gate b n) (r : A → B) : Gate b (ren r n) := by
  rcases g with h | ⟨_,rfl⟩
  · exact .inl h
  · exact .inr ⟨_,rfl⟩

theorem Gate.subst (g : Gate b n) (s : A → T B) : Gate b (sub s n) := by
  rcases g with h | ⟨_,rfl⟩
  · exact .inl h
  · exact .inr ⟨_,rfl⟩

theorem Gate.keep (g : Gate b n) (d : Par n p) : Gate b p := by
  rcases g with h | ⟨_,rfl⟩
  · exact .inl h
  · cases d with
    | lam e => cases e; exact .inr ⟨_,rfl⟩

inductive Pulse (b : Bool) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Pulse b (var x) (var x)
  | app {A : Type} {m n p q : T A} : Pulse b m p → Pulse b n q → Pulse b (app m n) (app p q)
  | lam {A : Type} {m n : T (Option A)} : Pulse b m n → Pulse b (lam m) (lam n)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      Gate b n → Pulse b m p → Pulse b n q → Pulse b (app (lam m) n) (sub (plug q) p)



theorem Pulse.refl (m : T A) : Pulse b m m := by
  induction m with
  | var x => exact .var x
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Pulse.rename (h : Pulse b m n) (r : A → B) : Pulse b (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l t => exact .app (l _) (t _)
  | lam _ b => exact .lam (b _)
  | root g _ _ l t =>
    rw [contractRen]
    exact .root (g.rename _) (l _) (t _)

theorem upPulse {s t : A → T B} (h : ∀ x, Pulse b (s x) (t x)) :
    ∀ x, Pulse b (up s x) (up t x)
  | none => .var _
  | some x => (h x).rename some

theorem Pulse.subst (h : Pulse b m n) {s t : A → T B} (hs : ∀ x, Pulse b (s x) (t x)) :
    Pulse b (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact hs _
  | app _ _ l r => exact .app (l hs) (r hs)
  | lam _ b => exact .lam (b (upPulse hs))
  | root g _ _ l r =>
    rw [contractSub]
    exact .root (g.subst _) (l (upPulse hs)) (r hs)

theorem Pulse.contract {a c : T (Option A)} (h : Pulse b a c) (k : Pulse b m n) :
    Pulse b (sub (plug m) a) (sub (plug n) c) := by
  apply h.subst
  intro x
  cases x with
  | none => exact k
  | some => exact .var _

theorem Pulse.forget (h : Pulse b m n) : Par m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root _ _ _ l r => exact .root l r

theorem paid (h : Par m n) : Pulse true m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root _ _ l r => exact .root (.inl rfl) l r

theorem Pulse.diamond (h : Pulse b m n) (k : Par m p) : ∃ q, Par n q ∧ Pulse b p q := by
  induction h with
  | var => cases k; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases k with
    | lam b =>
      obtain ⟨_, l, r⟩ := ih b
      exact ⟨_, .lam l, .lam r⟩
  | app hleft _ il ir =>
    cases k with
    | app a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, .app l r, .app l' r'⟩
    | root a b =>
      cases hleft
      obtain ⟨_, l, l'⟩ := il (.lam a)
      obtain ⟨_, r, r'⟩ := ir b
      cases l' with
      | lam u =>
        cases l with
        | lam v => exact ⟨_, .root v r, u.contract r'⟩
  | root g _ _ il ir =>
    cases k with
    | app a b =>
      cases a with
      | lam u =>
        obtain ⟨_, l, l'⟩ := il u
        obtain ⟨_, r, r'⟩ := ir b
        exact ⟨_, l.contract r, .root (g.keep b) l' r'⟩
    | root a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, l.contract r, l'.contract r'⟩

theorem strip (k : Pulse b m p) (h : Red m n) : ∃ t, Pulse b n t ∧ Red p t := by
  induction h generalizing p with
  | refl => exact ⟨_, k, .refl⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := k.diamond a
    obtain ⟨_,l,r⟩ := ih v
    exact ⟨_,l,.step u r⟩


open WeakHead (mass zeroMass fee feeSub plugMass feeSum renMass push Head Path)
variable {ℓ : Bool} {i j : Nat}

inductive Meter (ℓ : Bool) : {A : Type} → T A → T A → Nat → Prop where
  | var {A : Type} (x : A) : Meter ℓ (var x) (var x) 0
  | app {A : Type} {m n p q : T A} {i j : Nat} :
      Meter ℓ m p i → Meter ℓ n q j → Meter ℓ (app m n) (app p q) (i+j)
  | lam {A : Type} {m p : T (Option A)} {i : Nat} :
      Meter ℓ m p i → Meter ℓ (lam m) (lam p) i
  | root {A : Type} {m p : T (Option A)} {n q : T A} {i j : Nat} :
      Gate ℓ n → Meter ℓ m p i → Meter ℓ n q j →
        Meter ℓ (app (lam m) n) (sub (plug q) p) (i + mass (fee j) p + 1)

theorem Meter.erase (h : Meter ℓ m n i) : Pulse ℓ m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b
  | root g _ _ l r => exact .root g l r

theorem measure (h : Pulse ℓ m n) : ∃ i, Meter ℓ m n i := by
  induction h with
  | var => exact ⟨_,.var _⟩
  | app _ _ l r =>
    obtain ⟨_,a⟩ := l
    obtain ⟨_,b⟩ := r
    exact ⟨_,.app a b⟩
  | lam _ b =>
    obtain ⟨_,a⟩ := b
    exact ⟨_,.lam a⟩
  | root g _ _ l r =>
    obtain ⟨_,a⟩ := l
    obtain ⟨_,b⟩ := r
    exact ⟨_,.root g a b⟩

theorem Meter.rename (h : Meter ℓ m n i) (f : A → B) : Meter ℓ (ren f m) (ren f n) i := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ b => exact .lam (b _)
  | @root A m p n q i j g _ _ l r =>
    rw [contractRen]
    have e := Meter.root (g.rename f) (l (Option.map f)) (r f)
    rw [renMass] at e
    have a : (fun x => fee j (Option.map f x)) = (fee j : Option A → Nat) := by
      funext x; cases x <;> rfl
    rw [a] at e
    exact e

theorem Meter.subst (h : Meter ℓ m n i) {s t : A → T B} {w : A → Nat}
    (k : ∀ x, Meter ℓ (s x) (t x) (w x)) :
    Meter ℓ (sub s m) (sub t n) (i + mass w n) := by
  have lift : ∀ {A B : Type} {s t : A → T B} {w : A → Nat},
      (∀ x, Meter ℓ (s x) (t x) (w x)) →
      ∀ x, Meter ℓ (up s x) (up t x) (push w x) := by
    intro _ _ _ _ _ d x
    cases x with
    | none => exact .var _
    | some x => exact (d x).rename some
  induction h generalizing B with
  | var => rw [Nat.zero_add]; exact k _
  | @app A m n p q i j _ _ l r =>
    rw [mass,show i+j+(mass w p+mass w q) = i+mass w p+(j+mass w q) by omega]
    exact .app (l k) (r k)
  | lam _ l => exact .lam (l (lift k))
  | @root A m p n q i j g _ _ l r =>
    have d := Meter.root (g.subst s) (l (lift k)) (r k)
    rw [feeSub,feeSum] at d
    rw [contractSub,plugMass]
    rw [show i + mass (fee j) p + 1 + (mass (fee (mass w q)) p + mass (push w) p) =
      i + mass (push w) p + (mass (fee j) p + mass (fee (mass w q)) p) + 1 by omega]
    exact d

theorem Meter.contract {a b : T (Option A)} (l : Meter ℓ a b i) (r : Meter ℓ m n j) :
    Meter ℓ (sub (plug m) a) (sub (plug n) b) (i + mass (fee j) b) := by
  apply l.subst
  intro x
  cases x with
  | none => exact r
  | some => exact .var _

inductive InnerPulse (ℓ : Bool) : T A → T A → Prop where
  | var (x : A) : InnerPulse ℓ (var x) (var x)
  | lam {a b : T (Option A)} : Pulse ℓ a b → InnerPulse ℓ (lam a) (lam b)
  | app {m n p q : T A} : InnerPulse ℓ m p → Pulse ℓ n q → InnerPulse ℓ (app m n) (app p q)

theorem Meter.split (h : Meter ℓ m n i) :
    InnerPulse ℓ m n ∨ ∃ t k, i = k+1 ∧ Head m t ∧ Meter ℓ t n k := by
  induction h with
  | var => exact .inl (.var _)
  | lam h => exact .inl (.lam h.erase)
  | @app A m n p q i j _ r ih _ =>
    rcases ih with h | ⟨t,k,rfl,e,g⟩
    · exact .inl (.app h r.erase)
    · exact .inr ⟨_,k+j,by omega,.left e,.app g r⟩
  | root _ l r => exact .inr ⟨_,_,rfl,.root,l.contract r⟩

theorem Meter.factor (h : Meter ℓ m n i) : ∃ t, Path m t ∧ InnerPulse ℓ t n := by
  induction i generalizing m with
  | zero =>
    rcases h.split with g | ⟨_,_,e,_⟩
    · exact ⟨_,.refl,g⟩
    · cases e
  | succ i ih =>
    rcases h.split with g | ⟨_,k,e,f,r⟩
    · exact ⟨_,.refl,g⟩
    · cases Nat.succ.inj e
      obtain ⟨_,p,u⟩ := ih r
      exact ⟨_,.step f p,u⟩

theorem split (h : Pulse ℓ m n) : ∃ t, Path m t ∧ InnerPulse ℓ t n := by
  obtain ⟨_,d⟩ := measure h
  exact d.factor

theorem InnerPulse.cross (h : InnerPulse ℓ m n) (k : WeakHead.Head n p) :
    ∃ t, WeakHead.Head m t ∧ Pulse ℓ t p := by
  induction h generalizing p with
  | var => cases k
  | lam => cases k
  | app g r ih =>
    cases k with
    | root => cases g with | lam l => exact ⟨_,.root,l.contract r⟩
    | left f =>
      obtain ⟨_,a,b⟩ := ih f
      exact ⟨_,.left a,.app b r⟩

theorem InnerPulse.postpone (h : InnerPulse ℓ m n) (k : WeakHead.Path n p) :
    ∃ t, WeakHead.Path m t ∧ InnerPulse ℓ t p := by
  induction k generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step e _ ih =>
    obtain ⟨_,a,b⟩ := h.cross e
    obtain ⟨_,g,d⟩ := split b
    obtain ⟨_,r,s⟩ := ih d
    exact ⟨_,.step a (g.trans r),s⟩


inductive Steps (R : Bool → T A → T A → Prop) : Nat → T A → T A → Prop where
  | done {m : T A} : Steps R 0 m m
  | more {ℓ : Bool} {i : Nat} {m n p : T A} : R ℓ m n → Steps R i n p → Steps R (i+ℓ.toNat) m p

abbrev Rounds (i : Nat) (m n : T A) := Steps (fun ℓ => @Pulse ℓ A) i m n
abbrev Inner (i : Nat) (m n : T A) := Steps InnerPulse i m n

theorem erase (h : Rounds i m n) : Red m n := by
  induction h with
  | done => exact .refl
  | more a _ ih => exact .step a.forget ih

theorem count (h : Red m n) : ∃ i, Rounds i m n := by
  induction h with
  | refl => exact ⟨0,.done⟩
  | step a _ ih =>
    obtain ⟨_,d⟩ := ih
    exact ⟨_,.more (paid a) d⟩

theorem append (h : Rounds i m n) (k : Rounds j n p) : Rounds (i+j) m p := by
  induction h with
  | done => simpa using k
  | more a _ ih => rw [Nat.add_right_comm]; exact .more a (ih k)

theorem pad (h : Rounds i m n) (l : i ≤ j) : Rounds j m n := by
  induction l with
  | refl => exact h
  | step _ ih => exact .more (Pulse.refl (b := true) _) ih

theorem map (f : T A → T B) (g : ∀ {ℓ x y}, Pulse ℓ x y → Pulse ℓ (f x) (f y))
    (h : Rounds i m n) : Rounds i (f m) (f n) := by
  induction h with
  | done => exact .done
  | more a _ ih => exact .more (g a) ih

/-- Strip one column at a time. The far horizontal side still has length i. -/
theorem rectangle (h : Rounds i m n) (k : Red m p) :
    ∃ t, Rounds i p t ∧ Red n t := by
  induction h generalizing p with
  | done => exact ⟨_,.done,k⟩
  | more a _ ih =>
    obtain ⟨_,u,v⟩ := strip a k
    obtain ⟨_,b,c⟩ := ih v
    exact ⟨_,.more u b,c⟩

def Compare (i : Nat) (m n : T A) := ∃ t, Rounds i m t ∧ Red n t

theorem Compare.left (h : Compare i m n) (d : Red m p) : Compare i p n := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,u,v⟩ := rectangle r d
  exact ⟨_,u,s.trans v⟩

theorem Compare.right (h : Compare i m n) (d : Compare j n p) :
    Compare (i+j) m p := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,u,v⟩ := d
  obtain ⟨_,a,b⟩ := rectangle u s
  exact ⟨_,append r a,v.trans b⟩

theorem Compare.sound (h : Compare i m n) : Beta m n := by
  obtain ⟨_,a,b⟩ := h
  exact (erase a).sound.trans b.sound.symm

theorem compareIff : Beta m n ↔ ∃ i, Compare i m n := by
  constructor
  · intro b
    obtain ⟨_,p,q⟩ := churchRosser.mp b
    obtain ⟨i,t⟩ := count p
    exact ⟨i,_,t,q⟩
  · rintro ⟨_,h⟩
    exact h.sound

theorem factor (h : Rounds i m n) : ∃ t, Path m t ∧ Inner i t n := by
  induction h with
  | done => exact ⟨_,.refl,.done⟩
  | more a _ ih =>
    obtain ⟨_,p,q⟩ := split a
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,t,u⟩ := q.postpone r
    exact ⟨_,p.trans t,.more u s⟩

theorem innerApp (h : Inner i (app m n) p) :
    ∃ u v, p = app u v ∧ Inner i m u ∧ Rounds i n v := by
  generalize eq : app m n = x at h
  induction h generalizing m n with
  | done => cases eq; exact ⟨_,_,rfl,.done,.done⟩
  | more a _ ih =>
    cases eq
    cases a with
    | app l r =>
      obtain ⟨_,_,e,p,q⟩ := ih rfl
      exact ⟨_,_,e,.more l p,.more r q⟩

theorem innerLam {a : T (Option A)} (h : Inner i (lam a) p) :
    ∃ b, p = lam b ∧ Rounds i a b := by
  generalize eq : lam a = x at h
  induction h generalizing a with
  | done => cases eq; exact ⟨_,rfl,.done⟩
  | more t _ ih =>
    cases eq
    cases t with
    | lam l =>
      obtain ⟨_,e,v⟩ := ih rfl
      exact ⟨_,e,.more l v⟩

theorem binder {a : T (Option A)} (h : Rounds i (lam a) p) :
    ∃ b, p = lam b ∧ Rounds i a b := by
  obtain ⟨_,l,r⟩ := factor h
  cases l with
  | refl => exact innerLam r
  | step e => cases e

theorem inertApp (h : Rounds i (app m n) p)
    (inert : ∀ {b}, Red m (lam b) → False) :
    ∃ u v, p = app u v ∧ Rounds i m u ∧ Rounds i n v := by
  generalize eq : app m n = x at h
  induction h generalizing m n with
  | done => cases eq; exact ⟨_,_,rfl,.done,.done⟩
  | more a _ ih =>
    cases eq
    cases a with
    | root => exact (inert .refl).elim
    | app l r =>
      obtain ⟨_,_,e,t,u⟩ := ih (fun d => inert (.step l.forget d)) rfl
      exact ⟨_,_,e,.more l t,.more r u⟩



namespace MeterProject
open T Stages Recurrence
open Payload (Has onLeft)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {k i : Nat} {X Y M N : Closed} {R S U V Z : Body}

def End (c : Data) (M : Closed) := ∃ k, M = entry c k ∨ M = twice c k
def Source (c : Data) (Y M : Closed) := M = Y ∨ End c M
def Found (c : Data) (i : Nat) (X Y : Closed) :=
  ∃ M, Source c Y M ∧ Compare i X M

inductive Stored (c : Data) (Y : Closed) (k : Nat) : Body → Prop where
  | nil : Stored c Y k (gAt c k)
  | name : Stored c Y k a
  | cons {M : Closed} {R : Body} :
      Source c Y M → Stored c Y k R → Stored c Y k (item c (k+1) M ·ₗ R)

theorem moved (t : Travel c k M R N S) (h : Source c Y M) (d : Stored c Y k R) :
    Source c Y N ∧ Stored c Y k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (.inr ⟨_,.inl rfl⟩) (.cons h d)

/-- The visible argument still has its original source, and a pending
    binder still has the selected occurrence in its first tail item. -/
inductive Seen (c : Data) (k i : Nat) (M : Closed) : Body → Prop where
  | visible {v t : Body} : Rounds i (a ·ₗ w M) t → Seen c k i M (v ·ₗ t)
  | pending {b : T (Option (Option Empty))} :
      Rounds i (stage c k (entry c k) (item c (k+1) M ·ₗ a)) (ren closeName b) →
      Seen c k i M (lam b)

theorem stopBudget (h : Rounds i (stage c k M R) Z) :
    ∃ N S v t, Travel c k M R N S ∧ Z = v ·ₗ t ∧ Seen c k i N v ∧ Rounds i S t := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,e⟩ := Stages.count p
  obtain ⟨_,_,u,s⟩ := stopped e
  rcases s with ⟨_,rfl⟩ | rfl
  · obtain ⟨_,_,rfl,l,t⟩ := innerApp r
    obtain ⟨_,_,rfl,_,z⟩ := innerApp l
    exact ⟨_,_,_,_,u,rfl,.visible z,t⟩
  · obtain ⟨_,_,rfl,l,t⟩ := innerApp r
    obtain ⟨_,rfl,z⟩ := innerLam l
    refine ⟨_,_,_,_,u,rfl,.pending ?_,t⟩
    rw [←openRow]
    exact map (ren closeName) (fun d => d.rename closeName) z

def AtStage (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → Source c Y N → Stored c Y k S →
    Rounds i (stage c k M R) Z → Red (stage c k N S) Z → Found c i X Y

def AtTail (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ {k R S}, Has c X k R → Stored c Y k S → Rounds i R Z → Red S Z → Found c i X Y

def Before (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ z, nodes z < nodes Z → AtStage c i X Y z ∧ AtTail c i X Y z

theorem current (ih : Before c i X Y (V ·ₗ U)) (s : Source c Y N)
    (l : Seen c k i X V) (r : View c k N V) : Found c i X Y := by
  generalize eq : V = v at r
  cases l with
  | @visible f t p =>
    cases r with
    | @visible g m q =>
      cases (app.inj eq).2
      have inert : ∀ {b}, Red a (lam b) → False := by
        intro b e
        have d : Rigid a := by intro _ j; cases j; rfl
        cases d.eq e
      obtain ⟨_,_,w1,_,d⟩ := inertApp p inert
      cases (app.inj w1).2
      have z := map (sub (plug ident)) (fun h => h.subst (fun _ => .refl _)) d
      rw [w,w,cancel,cancel] at z
      exact ⟨N,s,m,z,q⟩
    | pending => cases eq
  | @pending b p =>
    cases r with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      exact (ih _ lt).1 (.inr .first) (.inr ⟨_,.inl rfl⟩) (.cons s .name) p q

theorem stageStep (ih : Before c i X Y Z) : AtStage c i X Y Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,l,rfl,b,d⟩ := stopBudget r
  obtain ⟨_,_,_,_,f,e,a1,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨src,tail⟩ := moved f g t
  rcases onLeft l h with rfl | z
  · exact current ih src b a1
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih _ lt).2 z tail d a2

/-- Only the right side needs to expand a terminal G. -/
theorem expose (l : Red (item c (k+1) M ·ₗ R) Z) (d : Stored c Y k S) (r : Red S Z) :
    ∃ N U, Source c Y N ∧ Stored c Y k U ∧ Red (item c (k+1) N ·ₗ U) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := nonempty l
  cases d with
  | name =>
    have z : Rigid a := by intro _ g; cases g; rfl
    cases z.eq r
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,.inr ⟨k,.inr rfl⟩,.nil,later⟩

theorem itemStep (ih : Before c i X Y Z) (h : M = X ∨ Has c X k R)
    (d : Stored c Y k S) (l : Rounds i (item c (k+1) M ·ₗ R) Z)
    (r : Red S Z) : Found c i X Y := by
  obtain ⟨_,_,g,t,u⟩ := expose (erase l) d r
  obtain ⟨v,b,rfl,p,q⟩ := inertApp l (fun z => noLam z)
  obtain ⟨_,_,e,f,w1⟩ := nonempty u
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases h with rfl | h
  · have lt : nodes v < nodes (v ·ₗ b) := by rw [nodes]; omega
    exact (ih _ lt).1 (.inl rfl) g .nil p f
  · have lt : nodes b < nodes (v ·ₗ b) := by rw [nodes]; omega
    exact (ih _ lt).2 h t q w1

theorem tailStep (ih : Before c i X Y Z) : AtTail c i X Y Z := by
  intro k R S h d l r
  cases h with
  | first => exact itemStep ih (.inl rfl) d l r
  | later z => exact itemStep ih (.inr z) d l r

theorem descend (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :
    AtStage c i X Y Z ∧ AtTail c i X Y Z := by
  have ih : Before c i X Y Z := by
    intro z lt
    exact descend c i X Y z
  exact ⟨stageStep ih,tailStep ih⟩
termination_by nodes Z

/-- No off-list hypothesis. The witness is literally Y or an endpoint. -/
theorem project (h : Compare i (Shorten.out (body c) X) (Shorten.out (body c) Y)) :
    Found c i X Y := by
  obtain ⟨_,l,r⟩ := h
  rw [outBody] at l r
  obtain ⟨u,rfl,p⟩ := binder l
  obtain ⟨_,e,q⟩ := Shorten.binder r
  cases lam.inj e
  exact (descend c i X Y u).1 (.inl rfl) (.inl rfl) .nil p q

end MeterProject


namespace Slow
open Directed.Delay T Factor
local infixl:70 " ·ₗ " => T.app
variable {i h : Nat} {m n p : Closed}

def Locked (m n : Closed) := Tick m n ∧ ∀ {p}, Pulse false m p → p = m

theorem Locked.arg (a : Locked m n) (b : normal p = true) : Locked (m ·ₗ p) (n ·ₗ p) := by
  refine ⟨a.1.arg b, ?_⟩
  intro t d
  cases d with
  | app l r => rw [a.2 l,normalRigid b r.forget]
  | root => cases a.1.1

theorem Locked.spine (a : Locked m n) (h : Nat) : Locked (chain h m) (chain h n) := by
  induction h generalizing m n with
  | zero => exact a
  | succ k ih => exact ih (a.arg (p := Factor.I) rfl)

theorem lock (a : normal m = true) : Locked (lam (ren some m) ·ₗ Factor.I) m := by
  refine ⟨tick a,?_⟩
  intro p h
  cases h with
  | app l r =>
    have t : normal (lam (ren some m)) = true := by
      rw [normal,BohmSeed.normalRen,a]
    rw [normalRigid t l.forget,normalRigid (m := Factor.I) rfl r.forget]
  | root g =>
    rcases g with h | ⟨_,h⟩
    · contradiction
    · cases h

theorem Locked.spend {u : T (Option Empty)} (a : Locked m n)
    (d : Rounds i m (lam u)) : ∃ j, i = j+1 ∧ Rounds j n (lam u) := by
  generalize eq : lam u = last at d
  induction d with
  | done =>
    cases eq
    cases a.1.1
  | @more ℓ k v w t e d ih =>
    cases ℓ
    · obtain rfl := a.2 e
      exact ih a eq
    · rcases a.1.2 _ e.forget with rfl | rfl
      · obtain ⟨j,l,g⟩ := ih a eq
        exact ⟨k,rfl,pad g (by omega)⟩
      · cases eq
        exact ⟨k,rfl,d⟩
theorem cost {u : T (Option Empty)} (h : Nat) (a : normal m = true)
    (b : normal n = true) (c : normal p = true)
    (d : Rounds i (chain h (suspend h m) ·ₗ n ·ₗ p) (lam u)) :
    ∃ j, i = j+h ∧ Rounds j (m ·ₗ n ·ₗ p) (lam u) := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,d⟩
  | succ k ih =>
    rw [chain,suspend] at d
    have step := (((lock (suspendNormal k a)).spine k).arg b).arg c
    obtain ⟨j,e,t⟩ := step.spend d
    obtain ⟨l,g,q⟩ := ih t
    exact ⟨l,by omega,q⟩

theorem spent {u : T (Option Empty)} {F : Closed} (d : Rounds i (Directed.Delay.point h F) (lam u)) :
    ∃ j, i = j+h ∧ Rounds j (half h ·ₗ seed h ·ₗ Directed.Delay.code F) (lam u) :=
  cost h (halfNormal h) (seedNormal h) (codeNormal F) d

end Slow


namespace Separation
open T Stages MeterProject
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {i b : Nat} {B : Closed → Prop} {X Y : Closed}

/-- Include the literal ends. Only fixed members need a bounded comparison. -/
structure Covers (c : Data) (B : Closed → Prop) (b : Nat) : Prop where
  ends : ∀ Z, End c Z → B Z
  step : ∀ Z, B Z → Fixed (classifier c) Z →
    ∃ U, B U ∧ Compare b Z (Shorten.out (body c) U)

def fresh (c : Data) (b : Nat) := Directed.Delay.point (b+1) (classifier c)

theorem cheaper (h : Covers c B b) (y : B Y) (p : Compare i (fresh c b) Y) :
    ∃ j Z, j < i ∧ B Z ∧ Compare j (fresh c b) Z := by
  have f := Payload.fixedOfBeta (Directed.Delay.fixed (b+1) (classifier c)) p.sound
  obtain ⟨U,u,d⟩ := h.step Y y f
  obtain ⟨t,r,s⟩ := p.right d
  rw [outBody] at s
  obtain ⟨v,rfl,_⟩ := Shorten.binder s
  obtain ⟨j,e,l⟩ := Slow.spent r
  have q : Compare j _ (Shorten.out (body c) U) :=
    ⟨_,l,by rw [outBody]; exact s⟩
  have a : Red _ (Shorten.out (body c) (fresh c b)) :=
    (Directed.Delay.restart (b+1) (classifier c)).trans Generator.fire
  obtain ⟨Z,src,g⟩ := project (q.left a)
  refine ⟨j,Z,by omega,?_,g⟩
  rcases src with rfl | z
  · exact u
  · exact h.ends Z z

theorem avoid (h : Covers c B b) {i : Nat} {Y : Closed} (y : B Y) (p : Compare i (fresh c b) Y) : False := by
  obtain ⟨j,Z,lt,z,d⟩ := cheaper h y p
  exact avoid h z d
termination_by i

theorem outside (h : Covers c B b) (y : B Y) : ¬ Beta (fresh c b) Y := by
  intro e
  obtain ⟨_,d⟩ := compareIff.mp e
  exact avoid h y d

theorem enlarge (h : Covers c B b) (x : Fixed (classifier c) X) :
    ∃ k, Covers c (fun Y => B Y ∨ Y = X) k := by
  have e : Beta X (Shorten.out (body c) X) := x.symm.trans Beta.root
  obtain ⟨k,d⟩ := compareIff.mp e
  refine ⟨b+k,fun Z z => .inl (h.ends Z z),?_⟩
  intro Z z g
  rcases z with z | rfl
  · obtain ⟨U,u,t,l,r⟩ := h.step Z z g
    exact ⟨U,.inl u,t,pad l (by omega),r⟩
  · obtain ⟨t,l,r⟩ := d
    exact ⟨_,.inr rfl,t,pad l (by omega),r⟩

structure Family (c : Data) where
  mem : Closed → Prop
  bound : Nat
  ok : Covers c mem bound

def take (s : Family c) := fresh c s.bound

theorem takeFixed (s : Family c) : Fixed (classifier c) (take s) :=
  Directed.Delay.fixed _ _

noncomputable def next (s : Family c) : Family c :=
  let h := enlarge s.ok (takeFixed s)
  ⟨_,Classical.choose h,Classical.choose_spec h⟩

noncomputable def grow (s : Family c) : Nat → Family c
  | 0 => s
  | j+1 => next (grow s j)

theorem keeps (s : Family c) {j : Nat} (l : i ≤ j)
    (x : (grow s i).mem X) : (grow s j).mem X := by
  induction l with
  | refl => exact x
  | step _ ih => exact Or.inl ih

theorem earlier (s : Family c) {j : Nat} (l : i < j) :
    ¬ Beta (take (grow s j)) (take (grow s i)) :=
  outside (grow s j).ok (keeps s (i := i+1) l (Or.inr rfl))

/-- A whole sequence outside all the original competitor classes. -/
theorem escape (h : Covers c B b) :
    ∃ f : Nat → Closed, (∀ i, Fixed (classifier c) (f i)) ∧
      (∀ i j, Beta (f i) (f j) → i = j) ∧
      ∀ i Y, B Y → ¬ Beta (f i) Y := by
  let s : Family c := ⟨B,b,h⟩
  refine ⟨fun i => take (grow s i),fun i => takeFixed _,?_,?_⟩
  · intro i j e
    by_cases l : i < j
    · exact (earlier s l e.symm).elim
    by_cases g : j < i
    · exact (earlier s g e).elim
    omega
  · intro i Y y
    exact outside (grow s i).ok (keeps s (Nat.zero_le i) y)

theorem infinite (h : Covers c B b) : Infinite (classifier c) := by
  obtain ⟨f,p,q,_⟩ := escape h
  exact ⟨f,p,q⟩

end Separation

#print axioms MeterProject.project
#print axioms Slow.spent
#print axioms Separation.escape
end FrontierResearch.Meter28

namespace FrontierResearch.Meter28.Threshold
open T Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y : Closed} {c : Data} {k : Nat}

def receipt (F : Closed) (k : Nat) (x : Closed) := Compare k x (F ·ₗ x)

def classAt (F : Closed) (k : Nat) (x : Closed) :=
  ∃ y, Beta x y ∧ receipt F k y

def fullAt (F : Closed) (k : Nat) (x : Closed) :=
  ∃ y, Beta x y ∧ Directed.Budget.Compare k y (F ·ₗ y)

theorem liftFull {i : Nat} (a : Directed.Budget.Rounds i x y) : Rounds i x y := by
  induction a with
  | done => exact .done
  | more d _ ih => exact .more (paid d) ih

theorem atMost (h : fullAt F k x) : classAt F k x := by
  obtain ⟨y,e,w,a,d⟩ := h
  exact ⟨y,e,w,liftFull a,d⟩

theorem anchor (F : Closed) (k : Nat) : fullAt F (k+1) (point F) := by
  refine ⟨_,.refl,_,?_,Red.refl⟩
  have d : Par (point F) (F ·ₗ point F) := by
    unfold point
    have e : Par (app (delta F) (delta F))
        (sub (plug (delta F)) (ren some F ·ₗ (var none ·ₗ var none))) :=
      .root (.refl _) (.refl _)
    simp only [sub,plug,cancel] at e
    exact e
  exact Directed.Budget.pad (i := 1) (.more d .done) (by omega)

def fast (c : Data) (k : Nat) (x : Closed) := receipt (classifier c) (k+1) x

theorem fastBase (c : Data) (k : Nat) : fast c k (point (classifier c)) := by
  have d : Par (point (classifier c)) (classifier c ·ₗ point (classifier c)) := by
    unfold point
    let F := classifier c
    have e : Par (app (delta F) (delta F))
        (sub (plug (delta F)) (ren some F ·ₗ (var none ·ₗ var none))) :=
      .root (.refl _) (.refl _)
    simp only [sub,plug,cancel] at e
    exact e
  exact ⟨_,pad (i := 1) (.more (ℓ := true) (paid d) .done) (by omega),.refl⟩

/-- Each address is discharged by an actual fast source and the baseline.
    Coverage of all short receipts is imposed separately in printed. -/
structure Print (c : Data) (k : Nat) : Prop where
  left : ∀ i, ∃ y, Compare 0 (entry c i) y ∧ fast c k y
  right : ∀ i, Compare 0 (twice c i) (point (classifier c))

variable (d : Print c k)
include d

theorem raw (i : Nat) : Beta (entry c i) (point (classifier c)) := by
  obtain ⟨_,e,g⟩ := d.left i
  have r := (d.right i).sound
  have S : Beta (classifier c ·ₗ entry c i) (entry c i) :=
    (Beta.app .refl e.sound).trans (Beta.trans (Compare.sound g).symm e.sound.symm)
  exact S.symm.trans ((Links.realize c i).trans
    ((Beta.app .refl r).trans (pointFixed _)))

theorem cancels : ∀ x y, Beta (classifier c ·ₗ x) (classifier c ·ₗ y) → Beta x y :=
  (Links.injectiveIff c).mpr fun i => (raw d i).trans (d.right i).sound.symm

def members (c : Data) (k : Nat) (y : Closed) :=
  MeterProject.End c y ∨ fast c k y

theorem cover : Separation.Covers c (members c k) (k+2) := by
  refine ⟨fun _ h => .inl h,?_⟩
  intro z h _
  have g : ∃ t, Compare 0 z t ∧ fast c k t := by
    rcases h with ⟨i,rfl | rfl⟩ | h
    · exact d.left i
    · exact ⟨_,d.right i,fastBase _ _⟩
    · exact ⟨z,⟨_,.done,.refl⟩,h⟩
  obtain ⟨t,a,b⟩ := g
  have one : Compare 1 (classifier c ·ₗ t) (Shorten.out (body c) t) :=
    ⟨_,.more (ℓ := true) (paid (.root (.refl _) (.refl _))) .done,.refl⟩
  refine ⟨t,.inr b,?_⟩
  simpa only [Nat.zero_add] using (a.right b).right one

theorem many : ∃ f : Nat → Closed, (∀ i, Fixed (classifier c) (f i)) ∧
    (∀ i j, Beta (f i) (f j) → i = j) ∧
    ∀ i, ¬ classAt (classifier c) (k+1) (f i) := by
  obtain ⟨f,m,g,b⟩ := Separation.escape (cover d)
  refine ⟨f,m,g,?_⟩
  rintro i ⟨y,e,h⟩
  exact b i y (.inr h) e

def printed (c : Data) (k : Nat) :=
  ∀ y, fast c k y → ∃ i, Beta y (entry c i)

theorem exactMixed (a : printed c k) (x : Closed) :
    classAt (classifier c) (k+1) x ↔ Beta x (point (classifier c)) := by
  constructor
  · rintro ⟨y,g,h⟩
    obtain ⟨i,e⟩ := a y h
    exact g.trans (e.trans (raw d i))
  · intro h
    exact ⟨_,h,fastBase _ _⟩

theorem exactFull (a : printed c k) (x : Closed) :
    fullAt (classifier c) (k+1) x ↔ Beta x (point (classifier c)) := by
  constructor
  · exact fun h => (exactMixed d a x).mp (atMost h)
  · intro h
    obtain ⟨_,u,v⟩ := anchor (classifier c) k
    exact ⟨_,h.trans u,v⟩

end FrontierResearch.Meter28.Threshold
#print axioms FrontierResearch.Meter28.Threshold.cancels
#print axioms FrontierResearch.Meter28.Threshold.many
#print axioms FrontierResearch.Meter28.Threshold.exactMixed
#print axioms FrontierResearch.Meter28.Threshold.exactFull

namespace FrontierResearch.Meter28.Threshold
open T Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Data} {s : Nat → Nat} {k i : Nat} {x : Closed}

/-- Each entry has a receipt at some advertised stage. Every possible receipt
    at every stage is represented, with no bound on the address or its proof. -/
structure Docket (c : Data) (s : Nat → Nat) : Prop where
  left : ∀ i, ∃ t y, Compare 0 (entry c i) y ∧ fast c (s t) y
  right : ∀ i, Compare 0 (twice c i) (point (classifier c))
  all : ∀ t y, fast c (s t) y → ∃ i, Beta y (entry c i)

def several (F : Closed) (k : Nat) :=
  ∃ x y, classAt F k x ∧ classAt F k y ∧ ¬ Beta x y

def infinite (F : Closed) :=
  ∃ f : Nat → Closed, (∀ i, Fixed F (f i)) ∧ ∀ i j, Beta (f i) (f j) → i = j

def alone (F : Closed) := ∀ x, Fixed F x → Beta x (point F)

theorem top (s : Nat → Nat) (k : Nat) (a : ∀ t, s t ≤ k) :
    ∃ r, ∀ t, s t ≤ s r := by
  induction k with
  | zero => exact ⟨0,fun t => Nat.le_trans (a t) (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases h : ∃ t, s t = k+1
    · obtain ⟨r,e⟩ := h
      exact ⟨r,by rw [e]; exact a⟩
    · exact ih fun t => by have := a t; have : s t ≠ k+1 := fun e => h ⟨t,e⟩; omega

theorem raiseCost {F : Closed} (e : receipt F i x) (h : i ≤ k) : receipt F k x := by
  obtain ⟨_,u,v⟩ := e
  exact ⟨_,pad u h,v⟩

variable (d : Docket c s)
include d

theorem driver (u : ∀ t, s t ≤ k) : Print c k := by
  refine ⟨fun i => ?_,d.right⟩
  obtain ⟨t,y,g,w⟩ := d.left i
  exact ⟨y,g,raiseCost w (Nat.succ_le_succ (u t))⟩

theorem rawStage (i : Nat) : Beta (entry c i) (point (classifier c)) := by
  obtain ⟨_,_,e,g⟩ := d.left i
  have r := (d.right i).sound
  have S : Beta (classifier c ·ₗ entry c i) (entry c i) :=
    (Beta.app .refl e.sound).trans (Beta.trans (Compare.sound g).symm e.sound.symm)
  exact S.symm.trans ((Links.realize c i).trans
    ((Beta.app .refl r).trans (pointFixed _)))

theorem cancelStage : ∀ x y, Beta (classifier c ·ₗ x) (classifier c ·ₗ y) → Beta x y :=
  (Links.injectiveIff c).mpr fun i => (rawStage d i).trans (d.right i).sound.symm

theorem collapse (h : classAt (classifier c) i x) (u : i ≤ s k + 1) :
    Beta x (point (classifier c)) := by
  obtain ⟨y,g,w⟩ := h
  obtain ⟨j,e⟩ := d.all k y (raiseCost w u)
  exact g.trans (e.trans (rawStage d j))

theorem greater (g : several (classifier c) i) (r : Nat) : s r + 1 < i := by
  obtain ⟨x,y,u,v,a⟩ := g
  exact Nat.lt_of_not_ge fun w => a ((collapse d u w).trans (collapse d v w).symm)

theorem bounded (u : ∀ t, s t ≤ k) : infinite (classifier c) := by
  obtain ⟨f,h,e,_⟩ := many (driver d u)
  exact ⟨f,h,e⟩

theorem unbounded (u : ∀ n, ∃ t, n ≤ s t) : alone (classifier c) := by
  intro x h
  obtain ⟨i,g⟩ := compareIff.mp (Beta.symm h)
  obtain ⟨r,v⟩ := u i
  exact collapse d ⟨_,.refl,g⟩ (Nat.le_succ_of_le v)

theorem switch : (infinite (classifier c) ↔ ∃ k, ∀ t, s t ≤ k) ∧
    (alone (classifier c) ↔ ∀ n, ∃ t, n ≤ s t) := by
  have clash : infinite (classifier c) → alone (classifier c) → False := by
    rintro ⟨f,u,v⟩ g
    have := v 0 1 ((g _ (u _)).trans (g _ (u _)).symm)
    omega
  by_cases h : ∃ k, ∀ t, s t ≤ k
  · obtain ⟨k,w⟩ := h
    have i := bounded d w
    refine ⟨⟨fun _ => ⟨_,w⟩,fun _ => i⟩,⟨fun a => (clash i a).elim,unbounded d⟩⟩
  · have u : ∀ n, ∃ t, n ≤ s t := by
      intro n
      by_cases g : ∃ t, n ≤ s t
      · exact g
      · exact (h ⟨n,fun t => Nat.le_of_not_ge fun v => g ⟨t,v⟩⟩).elim
    have a := unbounded d u
    exact ⟨⟨fun i => (clash i a).elim,fun b => (h b).elim⟩,⟨fun _ => u,fun _ => a⟩⟩

end FrontierResearch.Meter28.Threshold
#print axioms FrontierResearch.Meter28.Threshold.cancelStage
#print axioms FrontierResearch.Meter28.Threshold.switch
#print axioms FrontierResearch.Meter28.Threshold.greater

namespace FrontierResearch.Meter28.Threshold
open T Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Data} {s : Nat → Nat} {k i : Nat} {F x : Closed}

theorem canAsk (h : infinite F) : ∃ k, several F k := by
  obtain ⟨f,w,v⟩ := h
  obtain ⟨i,u⟩ := compareIff.mp (Beta.symm (w 0))
  obtain ⟨j,y⟩ := compareIff.mp (Beta.symm (w 1))
  refine ⟨i+j,f 0,f 1,⟨_,.refl,raiseCost u (by omega)⟩,⟨_,.refl,raiseCost y (by omega)⟩,?_⟩
  intro e
  have := v 0 1 e
  omega

theorem standardAsk (h : infinite F) :
    ∃ k x y, fullAt F k x ∧ fullAt F k y ∧ ¬ Beta x y := by
  obtain ⟨f,w,v⟩ := h
  obtain ⟨i,q,u,r⟩ := Directed.Budget.compareIff.mp (Beta.symm (w 0))
  obtain ⟨j,p,y,e⟩ := Directed.Budget.compareIff.mp (Beta.symm (w 1))
  refine ⟨i+j,f 0,f 1,⟨_,.refl,q,Directed.Budget.pad u (by omega),r⟩,
    ⟨_,.refl,p,Directed.Budget.pad y (by omega),e⟩,?_⟩
  intro a
  have := v 0 1 a
  omega

theorem maxExact (d : Docket c s) (u : ∀ t, s t ≤ k) :
    ∃ r, (∀ t, s t ≤ s r) ∧ (∀ x, classAt (classifier c) (s r+1) x ↔
      Beta x (point (classifier c))) ∧ (∀ x, fullAt (classifier c) (s r+1) x ↔
      Beta x (point (classifier c))) := by
  obtain ⟨r,v⟩ := top s k u
  exact ⟨r,v,exactMixed (driver d v) (d.all r),exactFull (driver d v) (d.all r)⟩

/-- A witness at t is visible by some stage. Other behavior is irrelevant,
    provided there is a uniform (not necessarily computable) ceiling. -/
theorem oneQuery {H : Nat → Prop} (d : Docket c s)
    (u : ∃ m, ∀ t, s t ≤ m)
    (v : ∀ t, H t → ∃ j, t ≤ s j)
    (a : (∀ x y, Beta (classifier c ·ₗ x) (classifier c ·ₗ y) → Beta x y) →
       infinite (classifier c) → several (classifier c) i) :
    (∃ t, H t) ↔ ∃ t, t < i ∧ H t := by
  obtain ⟨m,w⟩ := u
  have b := a (cancelStage d) (bounded d w)
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨r,z⟩ := v t h
    have := greater d b r
    exact ⟨t,by omega,h⟩
  · rintro ⟨t,_,h⟩
    exact ⟨t,h⟩

end FrontierResearch.Meter28.Threshold
#print axioms FrontierResearch.Meter28.Threshold.standardAsk
#print axioms FrontierResearch.Meter28.Threshold.canAsk
#print axioms FrontierResearch.Meter28.Threshold.maxExact
#print axioms FrontierResearch.Meter28.Threshold.oneQuery

namespace FrontierResearch.Meter28.Deliver
open T Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C : Type} {m n p q : T A}

def Zero (m n : T A) := Rounds 0 m n

theorem Zero.refl (m : T A) : Zero m m := Steps.done

theorem Zero.trans (u : Zero m n) (v : Zero n p) : Zero m p :=
  append (i := 0) (j := 0) u v

theorem Zero.app (u : Zero m n) (v : Zero p q) : Zero (m ·ₗ p) (n ·ₗ q) :=
  Zero.trans (map (fun x => x ·ₗ p) (fun u => .app u (.refl _)) u)
    (map (fun y => n ·ₗ y) (fun v => .app (.refl _) v) v)

theorem Zero.lam {a b : T (Option A)} (u : Zero a b) : Zero (lam a) (lam b) :=
  map T.lam (fun u => .lam u) u

theorem Zero.rename (u : Zero m n) (r : A → B) : Zero (ren r m) (ren r n) :=
  map (ren r) (fun u => u.rename r) u

theorem Zero.root (a : T (Option A)) (u : T (Option (Option A))) :
    Zero (T.lam a ·ₗ T.lam (T.lam u)) (sub (plug (T.lam (T.lam u))) a) :=
  Steps.more (ℓ := false) (i := 0) (Pulse.root (.inr ⟨_,rfl⟩) (.refl _) (.refl _)) .done

def pi : T A := lam (lam (var (some none)))
def box (m : T A) := lam (lam (ren some (ren some m)))
def un (m : T A) := m ·ₗ pi ·ₗ pi

theorem rBox (m : T A) (f : A → B) : ren f (box m) = box (ren f m) := by
  simp only [box,ren,renRen]
  rfl

theorem sBox (m : T A) (f : A → T B) : sub f (box m) = box (sub f m) := by
  simp only [box,sub,subRen,renSub]
  rfl

theorem Zero.boxes (u : Zero m n) : Zero (box m) (box n) :=
  .lam (.lam ((u.rename some).rename some))

theorem openBox (x : T A) : Zero (un (box x)) x := by
  have g : Zero (box x ·ₗ pi) (lam (ren some x)) := by
    refine (Zero.root _ _).trans ?_
    simp only [sub,subRen,up,plug]
    rw [← renSub,subId]
    exact .refl _
  refine (g.app (.refl _)).trans ((Zero.root _ _).trans ?_)
  rw [cancel]
  exact .refl _

def tr {A : Type} : T A → T A
  | var x => un (var x)
  | lam m => lam (tr m)
  | app m n => tr m ·ₗ box (tr n)

theorem rTr (m : T A) (r : A → B) : ren r (tr m) = tr (ren r m) := by
  induction m generalizing B with
  | var => rfl
  | lam _ h => simp only [ren,tr,h]
  | app _ _ h g => simp only [ren,tr,rBox,h,g]

theorem sTr (m : T A) (s t : A → T B) (h : ∀ x, Zero (un (s x)) (tr (t x))) :
    Zero (sub s (tr m)) (tr (sub t m)) := by
  induction m generalizing B with
  | var x => exact h x
  | app _ _ l r =>
    simp only [tr,sub,sBox]
    exact .app (l _ _ h) (r _ _ h).boxes
  | lam m l =>
    simp only [tr,sub]
    apply Zero.lam
    apply l
    rintro (_|x)
    · exact .refl _
    · have a := (h x).rename some
      rw [rTr] at a
      exact a

theorem trOne (u : Par m n) : Zero (tr m) (tr n) := by
  induction u with
  | var => exact .refl _
  | app _ _ u v => exact .app u v.boxes
  | lam _ u => exact .lam u
  | @root A a b x y _ _ u v =>
    refine (Zero.app (Zero.lam u) v.boxes).trans ((Zero.root _ _).trans ?_)
    apply sTr
    rintro (_|z)
    · exact openBox _
    · exact .refl _

theorem run (u : Red m n) : Zero (tr m) (tr n) := by
  induction u with
  | refl => exact .refl _
  | step a _ b => exact (trOne a).trans b

end FrontierResearch.Meter28.Deliver
#print axioms FrontierResearch.Meter28.Deliver.run

namespace FrontierResearch.Meter28.Deliver
open T Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C : Type} {m n p q : T A}

def both (x y : T A) : Option (Option A) → T A
  | none => box y
  | some none => box x
  | some (some z) => var z

theorem feed (b : T (Option (Option A))) (x y : T A) :
    Zero (lam (lam b) ·ₗ box x ·ₗ box y) (sub (both x y) b) := by
  refine ((Zero.root _ _).app (.refl _)).trans ?_
  rw [sub]
  refine (Zero.root _ _).trans ?_
  rw [subSub]
  have g : (fun a => sub (plug (box y)) (up (plug (box x)) a)) = both x y := by
    funext a
    rcases a with _|(_|z)
    · rfl
    · simp only [up,cancel]; rfl
    · rfl
  rw [← g]
  exact .refl _

def ar : T A := lam (lam (un (var (some none)) ·ₗ un (var none)))
def br : T A := lam (lam (un (var (some none)) ·ₗ box (var none)))

theorem arUse (x y : T A) : Zero (ar ·ₗ box x ·ₗ box y) (x ·ₗ y) :=
  (feed _ _ _).trans (.app (openBox _) (openBox _))

def ext (s : B → T C) : Option B → T (Option C)
  | none => box (var none)
  | some z => ren some (s z)

theorem brUse (s : B → T C) (b : T (Option B)) :
    Zero (br ·ₗ box (lam (sub (up s) b))) (lam (sub (ext s) b)) := by
  refine (Zero.root _ _).trans ?_
  apply Zero.lam
  change Zero (un (ren some (box (lam (sub (up s) b)))) ·ₗ box (var none)) _
  rw [rBox]
  refine ((openBox _).app (.refl _)).trans ?_
  rw [ren]
  refine (Zero.root _ _).trans ?_
  rw [subRen,subSub]
  have g : (fun z => sub (fun a => plug (box (var none)) (Option.map some a)) (up s z)) =
      ext s := by
    funext z
    cases z with
    | none => rfl
    | some i =>
      simp only [up,subRen,Option.map,plug]
      change sub (fun x => ren some (var x)) (s i) = _
      rw [← renSub,subId]
      rfl
  rw [← g]
  exact .refl _

def pack {A B : Type} (e : A → B) (a b : B) : T A → T B
  | var x => var (e x)
  | app m n => var a ·ₗ pack e a b m ·ₗ pack e a b n
  | lam m => var b ·ₗ lam (pack (Option.map e) (some a) (some b) m)

def encode (m : T A) :=
  lam (lam (pack (fun x => some (some x)) (some none) none m))

theorem restore (m : T A) (e : A → B) (a b : B) (r : A → C) (s : B → T C)
    (u : s a = box ar) (v : s b = box br)
    (w : ∀ x, Zero (un (s (e x))) (var (r x))) :
    Zero (sub s (tr (pack e a b m))) (ren r m) := by
  induction m generalizing B C with
  | var x => exact w x
  | app m n l g =>
    simp only [pack,tr,sub,sBox,ren]
    refine (((show Zero (sub s (un (var a))) ar from ?_).app
      (l e a b r s u v w).boxes).app (g e a b r s u v w).boxes).trans (arUse _ _)
    change Zero (un (s a)) ar
    rw [u]
    exact openBox _
  | lam m l =>
    simp only [pack,tr,sub,sBox,ren]
    refine ((show Zero (sub s (un (var b))) br from ?_).app (.refl _)).trans
      ((brUse _ _).trans (.lam (l _ _ _ _ _ ?_ ?_ ?_)))
    · change Zero (un (s b)) br
      rw [v]
      exact openBox _
    · rw [ext,u,rBox]; rfl
    · rw [ext,v,rBox]; rfl
    · rintro (_|x)
      · exact openBox _
      · exact (w x).rename some

theorem rIdent (m : T A) : ren id m = m := by
  induction m with
  | var => rfl
  | app _ _ l g => rw [ren,l,g]
  | @lam A m l =>
    have h : Option.map (@id A) = id := by funext x; cases x <;> rfl
    rw [ren,h,l]

theorem read (m : Closed) :
    Zero (tr (encode m) ·ₗ box ar ·ₗ box br) m := by
  refine (feed _ _ _).trans ?_
  have h := restore m (fun x => some (some x)) (some none) none id (both ar br)
    rfl rfl (fun x => nomatch x)
  rw [rIdent] at h
  exact h

end FrontierResearch.Meter28.Deliver
#print axioms FrontierResearch.Meter28.Deliver.read

namespace FrontierResearch.Meter28.Deliver
open T Stages Threshold
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {J x y : Closed} {i : Nat} {s : Nat → Nat}

def inc : Closed := lam (lam (lam (var none ·ₗ var (some (some none)))))
def sc : Nat → Closed
  | 0 => pi
  | i+1 => lam (lam (var none ·ₗ ren some (ren some (sc i))))

def incr : Closed := lam (ren some (tr inc) ·ₗ box (var none))
def next : Closed := lam (ren some incr ·ₗ (ren some incr ·ₗ var none))
def job (J : Closed) : Closed :=
  lam (ren some (tr J) ·ₗ box (var none) ·ₗ ren some (box ar) ·ₗ ren some (box br))

def actual (J : Closed) : Data := ⟨job J,next,incr,tr (sc 0)⟩

theorem advance (h : Zero x (tr (sc i))) :
    Zero (incr ·ₗ x) (tr (sc (i+1))) := by
  have g : Red (inc ·ₗ sc i) (sc (i+1)) := .step (.root (.refl _) (.refl _)) .refl
  have w : ∃ t, tr (sc i) = lam (lam t) := by cases i <;> exact ⟨_,rfl⟩
  refine ((Zero.refl incr).app h).trans ?_
  have o : Zero (incr ·ₗ tr (sc i)) (tr (inc ·ₗ sc i)) := by
    change Zero _ (tr inc ·ₗ box (tr (sc i)))
    obtain ⟨t,d⟩ := w
    rw [d]
    refine (Zero.root _ _).trans ?_
    simp only [sub,cancel,sBox,plug]
    exact .refl _
  exact o.trans (run g)

theorem twiceNext (h : Zero x (tr (sc i))) :
    Zero (next ·ₗ x) (tr (sc (i+2))) := by
  have w : ∃ t, tr (sc i) = lam (lam t) := by cases i <;> exact ⟨_,rfl⟩
  refine ((Zero.refl next).app h).trans ?_
  have o : Zero (next ·ₗ tr (sc i)) (incr ·ₗ (incr ·ₗ tr (sc i))) := by
    obtain ⟨t,d⟩ := w
    rw [d]
    refine (Zero.root _ _).trans ?_
    simp only [sub,cancel,plug]
    exact .refl _
  exact o.trans (advance (advance (.refl _)))

theorem literal (i : Nat) (J : Closed) : Zero (index (actual J) i) (tr (sc (2*i))) := by
  induction i with
  | zero => exact .refl _
  | succ i h =>
    rw [Nat.mul_succ]
    exact twiceNext h

theorem perform (h : Zero x (tr (sc i))) (g : Red (J ·ₗ sc i) (encode y)) :
    Zero (job J ·ₗ x) y := by
  refine ((Zero.refl _).app h).trans ?_
  have o : Zero (job J ·ₗ tr (sc i)) (tr (J ·ₗ sc i) ·ₗ box ar ·ₗ box br) := by
    change Zero _ (tr J ·ₗ box (tr (sc i)) ·ₗ box ar ·ₗ box br)
    have w : ∃ t, tr (sc i) = lam (lam t) := by cases i <;> exact ⟨_,rfl⟩
    obtain ⟨t,d⟩ := w
    rw [d]
    refine (Zero.root _ _).trans ?_
    simp only [sub,cancel,sBox,plug]
    exact .refl _
  exact o.trans ((((run g).app (.refl _)).app (.refl _)).trans (read y))

theorem left (u : Red (J ·ₗ sc (2*i)) (encode y)) : Zero (entry (actual J) i) y :=
  perform (literal i J) u

theorem right (u : Red (J ·ₗ sc (2*i+1)) (encode y)) : Zero (twice (actual J) i) y :=
  perform (advance (literal i J)) u

/-- Only ordinary forward reduction to normal *codes* is assumed.
    No delivery cost bound or choice of residual is required. -/
structure Compiled (J : Closed) (s : Nat → Nat) : Prop where
  jobs : ∀ i, ∃ t y, Red (J ·ₗ sc (2*i)) (encode y) ∧ fast (actual J) (s t) y
  odd : ∀ i, Red (J ·ₗ sc (2*i+1)) (encode (point (classifier (actual J))))
  every : ∀ t y, fast (actual J) (s t) y → ∃ i, Red (J ·ₗ sc (2*i)) (encode y)

theorem install (h : Compiled J s) : Docket (actual J) s := by
  refine ⟨fun i => ?_,fun i => ⟨_,right (h.odd i),.refl⟩,fun t y w => ?_⟩
  · obtain ⟨t,y,b,g⟩ := h.jobs i
    exact ⟨t,y,⟨_,left b,.refl⟩,g⟩
  · obtain ⟨i,u⟩ := h.every t y w
    exact ⟨i,(erase (left u)).sound.symm⟩

end FrontierResearch.Meter28.Deliver
#print axioms FrontierResearch.Meter28.Deliver.left
#print axioms FrontierResearch.Meter28.Deliver.right
#print axioms FrontierResearch.Meter28.Deliver.install

namespace FrontierResearch.Meter28.Deliver
open T Stages Threshold
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {K : Closed} {code : Closed → Nat} {s : Nat → Nat}
  {L : Data → Nat → Closed}

def applyText (code : Closed → Nat) (x : Closed) := x ·ₗ sc (code x)
def installAt (code : Closed → Nat) (x : Closed) := actual (applyText code x)

/-- A numerical table can be formed for any supplied, possibly unused c. -/
structure Table (L : Data → Nat → Closed) (s : Nat → Nat) : Prop where
  valid : ∀ c i, ∃ t, fast c (s t) (L c i)
  covers : ∀ c t y, fast c (s t) y → ∃ i, L c i = y

/-- K computes normal codes for the table at any supplied source text x.
    The code of K is not an input to its construction. -/
structure Worker (code : Closed → Nat) (L : Data → Nat → Closed) (K : Closed) : Prop where
  even : ∀ x i, Red (K ·ₗ sc (code x) ·ₗ sc (2*i)) (encode (L (installAt code x) i))
  odd : ∀ x i, Red (K ·ₗ sc (code x) ·ₗ sc (2*i+1))
    (encode (point (classifier (installAt code x))))

theorem start (q : Table L s) (h : Worker code L K) :
    Compiled (applyText code K) s := by
  refine ⟨fun i => ?_,h.odd K,fun t y w => ?_⟩
  · obtain ⟨t,g⟩ := q.valid (installAt code K) i
    exact ⟨t,_,h.even K i,g⟩
  · obtain ⟨i,rfl⟩ := q.covers _ _ _ w
    exact ⟨i,h.even K i⟩

theorem spectrum (q : Table L s) (h : Worker code L K) :
    let F := classifier (installAt code K)
    (∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y) ∧
    (infinite F ↔ ∃ k, ∀ t, s t ≤ k) ∧
    (alone F ↔ ∀ n, ∃ t, n ≤ s t) ∧
    (∀ i, several F i → ∀ r, s r + 1 < i) := by
  have d := install (start q h)
  exact ⟨cancelStage d,(switch d).1,(switch d).2,fun _ => greater d⟩

theorem wall : ¬ Gate false (lam (var none) : Closed) := by
  rintro (e|⟨_,e⟩) <;> cases e

end FrontierResearch.Meter28.Deliver
#print axioms FrontierResearch.Meter28.Deliver.start
#print axioms FrontierResearch.Meter28.Deliver.spectrum
#print axioms FrontierResearch.Meter28.Deliver.wall
```
