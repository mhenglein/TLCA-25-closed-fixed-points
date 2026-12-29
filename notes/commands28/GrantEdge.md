# One missing tag gives a closed injection · Lean input

28 December 2026 · [Reproduction](absence-replay.md)

Prepend both imports and Positive1 as specified in the [runner](../../experiments/commands28/absencechecks.py). See [scope](absence.md) and [hostile tests](../../reviews/commands28/absence.md).

SHA-256 `689e7f74c5366d44d30e7c8165380cddb5fb2cc37f17be62ee584a92432eeed9`

```lean
namespace FrontierResearch.Trap28
open T Meter28.Deliver
set_option autoImplicit false
variable {A B : Type} {m n p q : T A} {b : Bool}

class Target where
  half : Closed

variable [e : Target]

def Paired (m n : T A) :=
  ∃ σ : A → Closed, Beta (sub σ m) e.half ∧ Beta (sub σ n) e.half

def Gate (b : Bool) (m n : T A) := b = true ∨ ¬ Paired m n

theorem Gate.rename (g : Gate b m n) (r : A → B) : Gate b (ren r m) (ren r n) := by
  rcases g with h|h
  · exact .inl h
  refine .inr ?_
  rintro ⟨σ,l,u⟩
  rw [subRen] at l u
  exact h ⟨_,l,u⟩

theorem Gate.subst (g : Gate b m n) (s : A → T B) : Gate b (sub s m) (sub s n) := by
  rcases g with h|h
  · exact .inl h
  refine .inr ?_
  rintro ⟨σ,l,u⟩
  rw [subSub] at l u
  exact h ⟨_,l,u⟩

theorem Gate.keep (g : Gate b m n) (d : Par m p) (t : Par n q) : Gate b p q := by
  rcases g with h|h
  · exact .inl h
  refine .inr ?_
  rintro ⟨σ,l,u⟩
  have c (z : A) := Par.refl (σ z)
  exact h ⟨σ,(d.subst c).sound.trans l,(t.subst c).sound.trans u⟩


inductive Pulse (b : Bool) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Pulse b (var x) (var x)
  | app {A : Type} {m n p q : T A} : Pulse b m p → Pulse b n q → Pulse b (app m n) (app p q)
  | lam {A : Type} {m n : T (Option A)} : Pulse b m n → Pulse b (lam m) (lam n)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      Gate b (lam m) n → Pulse b m p → Pulse b n q → Pulse b (app (lam m) n) (sub (plug q) p)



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
        exact ⟨_, l.contract r, .root (g.keep (.lam u) b) l' r'⟩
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
      Gate ℓ (lam m) n → Meter ℓ m p i → Meter ℓ n q j →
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

abbrev Rounds (i : Nat) (m n : T A) := Steps (fun ℓ => @Pulse _ ℓ A) i m n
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

omit e in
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

/- Only the right side needs to expand a terminal G. -/
omit e in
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


end FrontierResearch.Trap28
#print axioms FrontierResearch.Trap28.MeterProject.project

namespace FrontierResearch.Trap28.Call
open T Meter28.Deliver Meter28.Exact Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {t u m n p F x y z : Closed}

def choose : Closed := lam (lam (lam (lam (var (some (some (some none)))))))
def S : Closed := box choose
def D (F : Closed) := box (fuel F)
def body (F t : Closed) : T (Option Empty) :=
  let v : T (Option Empty) := var none
  v ·ₗ ren some S ·ₗ ren some (box t) ·ₗ ren some (D F)
    ·ₗ ren some (box ar) ·ₗ ren some (box br) ·ₗ (v ·ₗ v)
def W (F t : Closed) := lam (body F t)
def G (F x t : Closed) :=
  x ·ₗ S ·ₗ box t ·ₗ D F ·ₗ box ar ·ₗ box br
def X (F t : Closed) := W F t ·ₗ W F t

theorem supply (F t x : Closed) :
    sub (plug x) (body F t) = G F x t ·ₗ (x ·ₗ x) := by
  simp only [body,sub,plug,cancel,G]

theorem out (F t x : Closed) : Par (W F t ·ₗ x) (G F x t ·ₗ (x ·ₗ x)) := by
  rw [←supply]
  exact .root (.refl _) (.refl _)

theorem oneBox {x y : T A} (d : Par (box x) y) :
    ∃ z, Par x z ∧ y = box z := by
  cases d with
  | lam d =>
    cases d with
    | lam a =>
      obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep _ a
      obtain ⟨_,v,rfl⟩ := Recurrence.unrenameStep _ u
      exact ⟨_,v,rfl⟩

theorem half (h : Par (W F t) m) : ∃ t', Par t t' ∧ m = W F t' := by
  unfold W body at h
  dsimp only at h
  cases h with
  | lam h =>
    cases h with
    | app h g =>
      cases h with
      | app h e =>
        cases h with
        | app h d =>
          cases h with
          | app h c =>
            cases h with
            | app h b =>
              cases h with
              | app h a =>
                cases h
                have dc : Factor.normal (ren some (D F)) = true := by
                  rw [BohmSeed.normalRen,D,nBox,nFuel]
                cases normalRigid (by rfl : normal (ren some S) = true) a
                cases normalRigid dc c
                cases normalRigid (by rfl : normal (ren some (box ar) : T (Option Empty)) = true) d
                cases normalRigid (by rfl : normal (ren some (box br) : T (Option Empty)) = true) e
                cases normalRigid (by rfl : normal (var none ·ₗ var none : T (Option Empty)) = true) g
                obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep _ b
                obtain ⟨_,v,rfl⟩ := oneBox u
                exact ⟨_,v,rfl⟩

theorem halves (h : Red (W F t) m) : ∃ t', Red t t' ∧ m = W F t' := by
  generalize he : W F t = p at h
  induction h generalizing t with
  | refl => exact ⟨_,.refl,he.symm⟩
  | step a _ ih =>
    subst he
    obtain ⟨_,u,rfl⟩ := half a
    obtain ⟨_,v,rfl⟩ := ih rfl
    exact ⟨_,.step u v,rfl⟩

theorem renOne {m n : T A} (h : ren some m = ren some n) : m = n := by
  have g := congrArg (sub (plug I)) h
  simpa only [cancel] using g

theorem inject (h : W F t = W F u) : t = u := by
  unfold W body at h
  dsimp only at h
  have e := (app.inj (app.inj (app.inj (app.inj (app.inj (lam.inj h)).1).1).1).1).2
  exact renOne (renOne (lam.inj (lam.inj (renOne e))))

theorem detects (h : Beta (W F t) (W F u)) : Beta t u := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  obtain ⟨_,l,rfl⟩ := halves a
  obtain ⟨_,r,e⟩ := halves b
  cases inject e
  exact l.sound.trans r.sound.symm

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.halves
#print axioms FrontierResearch.Trap28.Call.detects

namespace FrontierResearch.Trap28.Call
open T Meter28.Deliver Meter28.Exact Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {t u m n p F x y z : Closed} {i : Nat}

theorem splitBox (x : Closed) {a : T (Option (Option Empty))} :
    Zero (box x ·ₗ lam (lam a)) (lam (ren some x)) := by
  refine (Zero.root _ _).trans ?_
  simp only [sub,subRen,up,plug]
  rw [←renSub,subId]
  exact Zero.refl _

theorem release (x : Closed) {a b : T (Option (Option Empty))} :
    Zero (box x ·ₗ lam (lam a) ·ₗ lam (lam b)) x := by
  refine ((splitBox x).app (.refl _)).trans ?_
  refine (Zero.root _ _).trans ?_
  rw [cancel]
  exact Zero.refl _

theorem openS (F u : Closed) :
    Zero (W F u ·ₗ S) (G F S u ·ₗ (S ·ₗ S)) := by
  rw [←supply]
  exact Zero.root _ _

theorem take (F u : Closed) :
    Zero (W F u ·ₗ S) (D F) := by
  refine (openS F u).trans ?_
  unfold G S
  refine (((((release choose).app (.refl _)).app (.refl _)).app (.refl _)).app
    (splitBox choose)).trans ?_
  have h : Zero (choose ·ₗ D F) (lam (ren some (box (D F)))) := by
    refine (Zero.root _ _).trans ?_
    simp only [sub,up,plug,D,box,ren,renRen]
    exact .refl _
  refine (((h.app (.refl _)).app (.refl _)).app (.refl _)).trans ?_
  refine (((Zero.root _ _).app (.refl _)).app (.refl _)).trans ?_
  rw [cancel]
  exact release _

theorem readG (F t u : Closed) : Zero (G F (W F u) t) F := by
  have g : Zero (W F u ·ₗ S ·ₗ box t ·ₗ D F) (fuel F) :=
    (((take F u).app (.refl _)).app (.refl _)).trans (release _)
  exact ((g.app (.refl _)).app (.refl _)).trans (read F)

theorem opens (F t : Closed) : Red (X F t) (F ·ₗ X F t) :=
  .step (out _ _ _) ((Meter28.erase (readG F t t)).app .refl)

theorem fixed (F t : Closed) : Fixed F (X F t) := (opens F t).sound.symm

@[instance_reducible] def protect (F t : Closed) : Target := ⟨W F t⟩

theorem oneBinder {a : T (Option (Option Empty))} :
    ¬ Beta (lam (lam a)) (W F t) := by
  intro h
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  obtain ⟨_,_,rfl⟩ := halves v
  obtain ⟨_,e,g⟩ := Shorten.binder u
  obtain ⟨_,d,_⟩ := Shorten.binder g
  rw [d] at e
  cases e

theorem gateMap {b : Bool} {v w : T A} (h : Meter28.Gate b w) :
    @Gate A (protect F t) b v w := by
  rcases h with d|⟨a,rfl⟩
  · exact .inl d
  refine .inr ?_
  rintro ⟨σ,_,u⟩
  exact oneBinder (F := F) (t := t) u

theorem pulseMap {b : Bool} {v w : T A} (d : Meter28.Pulse b v w) :
    @Pulse (protect F t) b A v w := by
  letI := protect F t
  induction d with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ h => exact .lam h
  | root g _ _ l r => exact .root (gateMap g) l r

theorem turns {v w : T A} (d : Meter28.Rounds i v w) :
    @Rounds A (protect F t) i v w := by
  letI := protect F t
  induction d with
  | done => exact .done
  | more l _ h => exact .more (pulseMap l) h

theorem onClosed (σ : Empty → Closed) (v : Closed) : sub σ v = v := by
  have q : σ = var := by funext a; cases a
  rw [q,subId]

theorem unblocked (h : ¬ Beta u t) :
    @Gate Empty (protect F t) false (W F u) (W F u) := by
  refine .inr ?_
  rintro ⟨σ,g,_⟩
  rw [onClosed] at g
  exact h (detects g)

theorem freeOther (h : ¬ Beta u t) :
    @Rounds Empty (protect F t) 0 (X F u) (F ·ₗ X F u) := by
  letI := protect F t
  have a : Pulse false (X F u) (G F (W F u) u ·ₗ X F u) := by
    unfold X
    rw [←supply]
    exact .root (unblocked h) (.refl _) (.refl _)
  exact .more (ℓ := false) (i := 0) a (turns ((readG F u u).app (.refl _)))

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.readG
#print axioms FrontierResearch.Trap28.Call.fixed
#print axioms FrontierResearch.Trap28.Call.freeOther

namespace FrontierResearch.Trap28.Call
open T MeterProject Stages Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {t u m n p F x y z : Closed} {i : Nat} {c : Stages.Data}
  {B : Closed → Prop}

structure Frame (F : Closed) (B : Closed → Prop) : Prop where
  stop : ∀ {y t u}, Red (F ·ₗ y) (W F t ·ₗ W F u) → False
  project : ∀ {x y i} [_g : Target], Compare i (F ·ₗ x) (F ·ₗ y) →
    ∃ z, (z = y ∨ B z) ∧ Compare i x z

theorem plain (c : Stages.Data) : Frame (classifier c) (End c) := by
  constructor
  · intro y t u d
    rcases Shorten.expose (n := Shorten.out (Stages.body c) y) .root d with h|h
    · cases h with
      | app a _ =>
        cases a with
        | lam v =>
          obtain ⟨_,e,_⟩ := Shorten.binder v
          cases e
    · rw [outBody] at h
      obtain ⟨_,e,_⟩ := Shorten.binder h
      cases e
  · intro x y i g d
    apply MeterProject.project
    obtain ⟨z,l,r⟩ := d.left (show Red _ (Shorten.out (Stages.body c) x) from Generator.fire)
    have h := erase l
    rw [outBody] at h
    obtain ⟨_,rfl,_⟩ := Shorten.binder h
    rcases Shorten.expose (n := Shorten.out (Stages.body c) y) .root r with v|v
    · cases v
    exact ⟨_,l,v⟩

def coat (m : Closed) : Closed :=
  lam (ren some omegaTerm ·ₗ (ren some m ·ₗ var none))

theorem openCoat (m x : Closed) :
    sub (plug x) (ren some omegaTerm ·ₗ (ren some m ·ₗ var none)) =
      omegaTerm ·ₗ (m ·ₗ x) := by
  simp only [sub,cancel,plug]

theorem coatStep : Red (coat m ·ₗ x) (omegaTerm ·ₗ (m ·ₗ x)) := by
  rw [←openCoat]
  exact Generator.fire

theorem omegaEnd [g : Target] {v w : T A} {r : Empty → A}
    (d : Rounds i (ren r omegaTerm ·ₗ v) w) :
    ∃ z, w = ren r omegaTerm ·ₗ z ∧ Rounds i v z := by
  have stable {q : T A} (h : Red (ren r omegaTerm) q) : q = ren r omegaTerm := by
    obtain ⟨_,u,rfl⟩ := Recurrence.unrename _ h
    rw [omegaControl.2.1 _ u]
  have no {a : T (Option A)} (l : Red (ren r omegaTerm) (lam a)) : False := by
    cases stable l
  obtain ⟨_,_,rfl,l,u⟩ := inertApp d no
  rw [stable (erase l)]
  exact ⟨_,rfl,u⟩

theorem omegaLeft [g : Target] {v w : Closed} (d : Rounds i (omegaTerm ·ₗ v) w) :
    ∃ z, w = omegaTerm ·ₗ z ∧ Rounds i v z := by
  have no {a : T (Option Empty)} (l : Red omegaTerm (lam a)) : False := by
    cases omegaControl.2.1 _ l
  obtain ⟨_,_,rfl,l,u⟩ := inertApp d no
  rw [omegaControl.2.1 _ (erase l)]
  exact ⟨_,rfl,u⟩

theorem omegaRight (d : Red (omegaTerm ·ₗ x) y) :
    ∃ z, y = omegaTerm ·ₗ z ∧ Red x z := by
  letI : Target := ⟨I⟩
  obtain ⟨_,w⟩ := count d
  obtain ⟨_,rfl,r⟩ := omegaLeft w
  exact ⟨_,rfl,erase r⟩

theorem rigid (c : Stages.Data) : Frame (coat (classifier c)) (End c) := by
  constructor
  · intro y t u d
    rcases Shorten.expose (m := coat (classifier c) ·ₗ y) .root d with h|h
    · cases h with
      | app a _ =>
        cases a with
        | lam v =>
          letI : Target := ⟨I⟩
          obtain ⟨_,r⟩ := count v
          obtain ⟨_,e,_⟩ := omegaEnd r
          cases e
    · rw [openCoat] at h
      obtain ⟨_,e,_⟩ := omegaRight h
      cases e
  · intro x y i g d
    obtain ⟨z,l,r⟩ := d.left coatStep
    obtain ⟨_,rfl,h⟩ := omegaLeft l
    rcases Shorten.expose (m := coat (classifier c) ·ₗ y) .root r with v|v
    · cases v with
      | app a _ => cases a
    rw [openCoat] at v
    obtain ⟨_,e,b⟩ := omegaRight v
    cases (app.inj e).2
    exact (plain c).project ⟨_,h,b⟩

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.plain
#print axioms FrontierResearch.Trap28.Call.rigid

namespace FrontierResearch.Trap28.Call
open T MeterProject
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {t u m n p F x y z : Closed} {i : Nat} {b : Bool}
    {B : Closed → Prop}

theorem changed (a : Beta u t) : Beta (W F u) (W F t) := by
  have q := Beta.lam (Beta.lam (Factor.weaken (Factor.weaken a some) some))
  exact .lam (.app (.app (.app (.app (.app .refl (Factor.weaken q some)) .refl) .refl) .refl) .refl)

theorem toll (a : Beta m t) (d : Beta n t)
    (g : @Gate Empty (protect F t) b (W F m) (W F n)) : b = true := by
  rcases g with h|h
  · exact h
  exact (h ⟨var,by rw [subId]; exact changed a,by rw [subId]; exact changed d⟩).elim

theorem peel (f : Frame F B) (a : Beta m t) (d : Beta n t)
    (v : @Rounds Empty (protect F t) i (W F m ·ₗ W F n) z)
    (r : Red (F ·ₗ y) z) :
    ∃ k w, k < i ∧ Beta w t ∧ @Compare Empty (protect F t) k (F ·ₗ X F w) (F ·ₗ y) := by
  letI := protect F t
  generalize he : W F m ·ₗ W F n = q at v
  induction v generalizing m n with
  | done =>
    cases he
    exact (f.stop r).elim
  | @more ℓ k _ _ _ l q ih =>
    cases he
    cases l with
    | app g h =>
      obtain ⟨_,s,rfl⟩ := half g.forget
      obtain ⟨_,w,rfl⟩ := half h.forget
      obtain ⟨j,u,lt,e,c⟩ := ih (s.sound.symm.trans a) (w.sound.symm.trans d) r rfl
      exact ⟨j,u,by omega,e,c⟩
    | root g h b =>
      cases toll a d g
      obtain ⟨m',_,heq⟩ := half (F := F) (t := m) (.lam h.forget)
      obtain ⟨n',w,rfl⟩ := half b.forget
      cases lam.inj heq
      rw [supply] at q
      have right : Compare k (G F (W F n') m' ·ₗ X F n') (F ·ₗ y) := ⟨_,q,r⟩
      exact ⟨k,n',by simp,w.sound.symm.trans d,right.left ((Meter28.erase (readG _ _ _)).app .refl)⟩

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.peel

namespace FrontierResearch.Trap28.Call
open T MeterProject
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {t u m n p F x y z : Closed} {i : Nat} {B : Closed → Prop}

theorem same (h : Beta u t) : Beta (X F u) (X F t) :=
  .app (changed h) (changed h)

def easy (F t y : Closed) := @Compare Empty (protect F t) 0 y (F ·ₗ y)

theorem delivery (d : @Rounds Empty (protect F t) 0 m n) (h : easy F t n) :
    easy F t m := by
  letI := protect F t
  obtain ⟨_,u,v⟩ := h
  exact ⟨_,append d u,((Red.refl.app (erase d))).trans v⟩

theorem other (h : ¬ Beta u t) : easy F t (X F u) :=
  ⟨_,freeOther h,.refl⟩

/-- Only the actual contacted class, and only its literal endpoints. -/
def Local (F : Closed) (B : Closed → Prop) (t : Closed) :=
  ∀ y, B y → Beta (X F t) y → easy F t y

theorem cheaper (f : Frame F B) (a : Local F B t)
    (w : Beta u t)
    (d : @Compare Empty (protect F t) i (X F u) y) (h : easy F t y) :
    ∃ k v z, k < i ∧ Beta v t ∧
      @Compare Empty (protect F t) k (X F v) z ∧ easy F t z := by
  letI := protect F t
  obtain ⟨_,l,r⟩ := d.right h
  obtain ⟨k,v,g,e,q⟩ := peel f w w l r
  obtain ⟨z,s,p⟩ := f.project q
  refine ⟨k,v,z,by omega,e,p,?_⟩
  rcases s with rfl|b
  · exact h
  exact a z b ((same e).symm.trans p.sound)

theorem avoid (f : Frame F B) (a : Local F B t)
    (w : Beta u t)
    (d : @Compare Empty (protect F t) i (X F u) y) (h : easy F t y) : False := by
  induction i using Nat.strongRecOn generalizing u y with
  | ind _ ih =>
    obtain ⟨k,v,z,lt,e,p,g⟩ := cheaper f a w d h
    exact ih k lt e p g

theorem hard (f : Frame F B) (a : Local F B t)
    (w : Beta (X F t) y) : ¬ easy F t y := by
  letI := protect F t
  obtain ⟨_,d⟩ := compareIff.mp w
  exact avoid f a .refl d

theorem distinct (f : Frame F B) (a : Local F B t)
    (w : Beta (X F t) (X F u)) : Beta t u := by
  apply Classical.byContradiction
  intro v
  exact hard f a w (other (fun e => v e.symm))

theorem absent (f : Frame F B) (a : Local F B t) (h : B y) :
    ¬ Beta (X F t) y := fun w => hard f a w (a y h w)

theorem localIff (f : Frame F B) :
    Local F B t ↔ ∀ y, B y → ¬ Beta (X F t) y :=
  ⟨fun a _ h => absent f a h, fun h y b w => (h y b w).elim⟩

theorem collision (f : Frame F B) (e : ¬ Beta t u)
    (w : Beta (X F t) (X F u)) :
    ∃ y, B y ∧ Beta (X F t) y ∧ ¬ easy F t y := by
  apply Classical.byContradiction
  intro d
  apply e
  apply distinct f _ w
  intro y h g
  exact Classical.byContradiction (fun j => d ⟨y,h,g,j⟩)

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.hard
#print axioms FrontierResearch.Trap28.Call.localIff
#print axioms FrontierResearch.Trap28.Call.collision

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
open FrontierResearch.Data FrontierResearch.Data.D
open LiteralCoverage.Diagonal (entryCode twiceCode entryCode_correct twiceCode_correct)
open Meter28.Deliver (ar br box)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u : Closed} {c : Stages.Data} {B : Closed → Prop}

def HalfCode (F : Closed) (d : Data.D) : Data.D :=
  let v := p z z
  let a := p (p v (syntaxOf S)) (p z (p z d))
  let b := p (p (p a (syntaxOf (D F))) (syntaxOf (box ar))) (syntaxOf (box br))
  p z (p b (p v v))

theorem encUp0 (e : Option Empty → Data.D) (x : Closed) :
    enc e (ren some x) = syntaxOf x :=
  Moves.encRen Empty.elim e some (fun z => nomatch z) x

theorem codeBox (x : Closed) :
    syntaxOf (box x) = p z (p z (syntaxOf x)) := by
  unfold syntaxOf box
  rw [enc,enc,renRen]
  rw [Moves.encRen Empty.elim _ _ (fun z => nomatch z) x]

theorem halfCode (F t : Closed) : HalfCode F (syntaxOf t) = syntaxOf (W F t) := by
  change _ = enc Empty.elim (W F t)
  unfold W body
  simp only [enc,encUp0,codeBox,liftD]
  rfl

theorem buildHalf (F : Closed) : Build (HalfCode F) := by
  unfold HalfCode
  exact .pair (.fixed _) (.pair
    (.pair (.pair (.pair (.pair (.fixed _) (.pair (.fixed _) (.pair (.fixed _) .input)))
      (.fixed _)) (.fixed _)) (.fixed _)) (.fixed _))

def Hit (F : Closed) (B : Closed → Prop) (t : Closed) :=
  ∃ y, B y ∧ Beta (X F t) y

theorem hitSearch (F : Closed) (c : Stages.Data) :
    Histories.Search (Hit F (End c)) := by
  let choose := fun d a => pick a (entryCode c d) (twiceCode c d)
  let check := fun d s => comparison.verify (p (p (p (HalfCode F d) (HalfCode F d))
    (choose (l (l s)) (r (l s)))) (r s))
  have hi : Build (fun d : Data.D => LiteralCoverage.Diagonal.indexCode c d) :=
    (powerBuild (syntaxOf c.s)).two .input (.fixed _)
  have he : Build (fun d : Data.D => entryCode c d) := .pair (.fixed _) hi
  have ht : Build (fun d : Data.D => twiceCode c d) :=
    .pair (.fixed _) (.pair (.fixed _) hi)
  have h : Build (fun d : Data.D => choose (l d) (r d)) :=
    .casesD (.right .input) (he.after (.left .input)) (ht.after (.left .input))
  have g : Build (fun d : Data.D => HalfCode F (l d)) := (buildHalf F).after (.left .input)
  refine ⟨check,comparison.build.after (.pair (.pair (.pair g g)
    (h.after (.left (.right .input)))) (.right (.right .input))),?_⟩
  intro t
  constructor
  · rintro ⟨_,⟨k,rfl|rfl⟩,e⟩
    · obtain ⟨s,a⟩ := (comparison.correct _ _).mp e
      refine ⟨p (p (unary k) z) s,?_⟩
      simp only [check,l,r,choose,pick,entryCode_correct,depthUnary,halfCode]
      exact a
    · obtain ⟨s,a⟩ := (comparison.correct _ _).mp e
      refine ⟨p (p (unary k) (p z z)) s,?_⟩
      simp only [check,l,r,choose,pick,twiceCode_correct,depthUnary,halfCode]
      exact a
  · rintro ⟨s,a⟩
    unfold check choose at a
    rw [halfCode] at a
    cases e : r (l s) with
    | z =>
      rw [e,pick,entryCode_correct] at a
      exact ⟨_,⟨_,.inl rfl⟩,(comparison.correct _ _).mpr ⟨_,a⟩⟩
    | p x y =>
      rw [e,pick,twiceCode_correct] at a
      exact ⟨_,⟨_,.inr rfl⟩,(comparison.correct _ _).mpr ⟨_,a⟩⟩

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.hitSearch

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
open FrontierResearch.Data FrontierResearch.Data.D
open Meter28.Deliver (ar br box sBox rBox)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {B P : Closed → Prop}

def factory (F : Closed) : Closed :=
  let v : T (Option (Option Empty)) := var none
  let a := fun x : Closed => ren some (ren some x)
  lam (lam (v ·ₗ a S ·ₗ ren some (box (var none)) ·ₗ a (D F)
    ·ₗ a (box ar) ·ₗ a (box br) ·ₗ (v ·ₗ v)))

theorem make (F t : Closed) : Red (factory F ·ₗ t) (W F t) := by
  refine Generator.fire.trans ?_
  simp only [W,body,sub,subRen,up,plug]
  simp only [←renSub,subId,sBox,sub,rBox]
  exact .refl

def build (F g : Closed) : Closed :=
  let v := ren some (factory F) ·ₗ (ren some g ·ₗ var none)
  lam (v ·ₗ v)

theorem made (F g x : Closed) : Red (build F g ·ₗ x) (X F (g ·ₗ x)) := by
  refine Generator.fire.trans ?_
  simp only [sub,cancel,plug]
  exact (make _ _).app (make _ _)

def Sat (P : Closed → Prop) := ∀ {x y}, Beta x y → P x → P y

theorem hitSat (F : Closed) (B : Closed → Prop) : Sat (Hit F B) := by
  rintro t u e ⟨y,h,w⟩
  exact ⟨y,h,(same e).symm.trans w⟩

theorem argumentSearch (s : Histories.Search P) (a : Sat P) :
    Histories.Search (fun g => ∃ x : Closed, P (g ·ₗ x)) := by
  obtain ⟨f,h,c⟩ := s
  refine ⟨fun x d => f (p x (syntaxOf (Interpret.term (l d)))) (r d),
    h.two (.pair (.left .input) (Interpret.codeBuild.after (.left (.right .input))))
      (.right (.right .input)),?_⟩
  intro g
  constructor
  · rintro ⟨x,u⟩
    obtain ⟨d,w⟩ := Interpret.covers x
    obtain ⟨s,v⟩ := (c _).mp (a (Beta.app .refl w.symm) u)
    exact ⟨p d s,v⟩
  · rintro ⟨d,v⟩
    exact ⟨Interpret.term (l d),(c _).mpr ⟨r d,v⟩⟩

theorem room (s : Histories.Search P) (a : Sat P) (h : ¬ P t) :
    ∃ g, Zero g ∧ ∀ x : Closed, ¬ P (g ·ₗ x) := by
  have b : ZeroReturn.Search.Avoid (fun g => ∃ x : Closed, P (g ·ₗ x)) := by
    refine ZeroReturn.Search.avoidable (argumentSearch s a) (const t) ?_
    rintro g e ⟨x,v⟩
    exact h (a ((Beta.app e .refl).trans (constApply _ _)) v)
  obtain ⟨g,z,m⟩ := ZeroReturn.Search.zeroMiss b
  exact ⟨g,z,fun x k => m ⟨x,k⟩⟩

structure Outside (F : Closed) (B : Closed → Prop) (q : Closed) : Prop where
  fixed : ∀ x : Closed, Fixed F (q ·ₗ x)
  outside : ∀ x y, B y → ¬ Beta (q ·ₗ x) y
  exact : ∀ x y : Closed, Beta (q ·ₗ x) (q ·ₗ y) ↔ Beta x y

theorem roomMap (f : Frame F B) (h : Zero g)
    (w : ∀ x, Local F B (g ·ₗ x)) : Outside F B (build F g) := by
  constructor
  · intro x
    exact Payload.fixedOfBeta (fixed F _) (made F g x).sound.symm
  · intro x y b e
    exact absent f (w x) b ((made _ _ _).sound.symm.trans e)
  intro x y
  constructor
  · intro e
    have d := distinct f (w x) ((made _ _ _).sound.symm.trans (e.trans (made _ _ _).sound))
    exact (ZeroReturn.Sequence.cancelBoth h h d).2
  exact fun e => .app .refl e

theorem many (a : Outside F B u) : Infinite F := by
  refine ⟨fun i => u ·ₗ witness i,fun _ => a.fixed _,?_⟩
  intro i j e
  exact witnessDistinct _ _ ((a.exact _ _).mp e)

theorem off (f : Frame F (End c)) (d : ¬ Hit F (End c) t) :
    ∃ q, Outside F (End c) q := by
  obtain ⟨g,h,w⟩ := room (hitSearch F c) (hitSat F _) d
  exact ⟨_,roomMap f h (fun x => (localIff f).mpr (fun y b e => w x ⟨y,b,e⟩))⟩

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.room
#print axioms FrontierResearch.Trap28.Call.off

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {B P : Closed → Prop}

def Trouble (F : Closed) (B : Closed → Prop) (t : Closed) :=
  ∃ y, B y ∧ Beta (X F t) y ∧ ¬ easy F t y

theorem troubleIff (f : Frame F B) : Trouble F B t ↔ Hit F B t := by
  constructor
  · rintro ⟨y,h,g,_⟩
    exact ⟨_,h,g⟩
  rintro ⟨y,h,g⟩
  apply Classical.byContradiction
  intro b
  have a : Local F B t :=
    fun z s d => Classical.byContradiction (fun n => b ⟨z,s,d,n⟩)
  exact absent f a h g

theorem convert (f : Frame F (End c)) (d : Local F (End c) t) :
    ∃ q, Outside F (End c) q := by
  apply off (t := t) f
  rintro ⟨y,h,u⟩
  exact absent f d h u

theorem alternative (f : Frame F (End c)) :
    (∃ q, Outside F (End c) q) ∨ ∀ t, Trouble F (End c) t := by
  by_cases a : ∀ t, Trouble F (End c) t
  · exact .inr a
  obtain ⟨t,h⟩ := Classical.not_forall.mp a
  exact .inl (off (t := t) f (fun w => h ((troubleIff f).mpr w)))

theorem required (f : Frame F (End c)) (a : ¬ Infinite F) (t : Closed) :
    Trouble F (End c) t := by
  rcases alternative f with ⟨_,b⟩|b
  · exact (a (many b)).elim
  exact b t

theorem triggers (f : Frame F (End c)) (a : ¬ Infinite F) (t : Closed) :
    ∃ y, End c y ∧ Fixed F y ∧ Beta (X F t) y ∧
      ∀ z, @Rounds Empty (protect F t) 0 y z → ¬ easy F t z := by
  obtain ⟨y,h,e,d⟩ := required f a t
  exact ⟨y,h,Payload.fixedOfBeta (fixed _ _) e,e,fun _ r w => d (delivery r w)⟩

theorem both (c : Stages.Data) (F : Closed)
    (a : F = classifier c ∨ F = coat (classifier c)) :
    (∃ q, Outside F (End c) q) ∨
      ∀ t, ∃ y, End c y ∧ Beta (X F t) y ∧ ¬ easy F t y := by
  rcases a with rfl|rfl
  · exact alternative (plain c)
  · exact alternative (rigid c)

theorem twoHeads (c : Stages.Data) (F : Closed)
    (a : F = classifier c ∨ F = coat (classifier c))
    (h : Local F (End c) t) :
    Infinite F ∧ (∃ q, Outside F (End c) q) ∧
    ∀ y, Beta (X F t) y → ¬ easy F t y := by
  have f : Frame F (End c) := by
    rcases a with rfl|rfl
    · exact plain c
    · exact rigid c
  obtain ⟨q,g⟩ := convert f h
  exact ⟨many g,⟨q,g⟩,fun _ => hard f h⟩

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.troubleIff
#print axioms FrontierResearch.Trap28.Call.convert
#print axioms FrontierResearch.Trap28.Call.required
#print axioms FrontierResearch.Trap28.Call.triggers
#print axioms FrontierResearch.Trap28.Call.both
#print axioms FrontierResearch.Trap28.Call.twoHeads

namespace FrontierResearch.Trap28.Call
open T MeterProject Histories
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y t u g : Closed} {c : Stages.Data} {B P : Closed → Prop}

theorem apartNotSearch (t : Closed) :
    ¬ Histories.Search (fun u => ¬ Beta u t) := by
  intro s
  have a : Sat (fun u => ¬ Beta u t) := fun h b d => b (h.trans d)
  obtain ⟨g,z,h⟩ := room s a (t := t) (fun d => d .refl)
  have e (x : Closed) : Beta (g ·ₗ x) t := Classical.byContradiction (h x)
  exact Nat.zero_ne_one (witnessDistinct _ _
    (ZeroReturn.Sequence.cancelBoth z z ((e (witness 0)).trans (e (witness 1)).symm)).2)

def allow (F t u : Closed) :=
  @Gate Empty (protect F t) false (W F u) (W F u)

theorem exactAllow (F t u : Closed) : allow F t u ↔ ¬ Beta u t := by
  refine ⟨fun h d => ?_,fun d => unblocked d⟩
  cases toll d d h

theorem noExactRule (F t : Closed) : ¬ Histories.Search (allow F t) := by
  have e : allow F t = fun u => ¬ Beta u t := funext (fun u => propext (exactAllow _ _ u))
  rw [e]
  exact apartNotSearch t

theorem manyRejections (s : Histories.Search P) (a : Sat P) (h : ¬ P t) :
    ∃ g : Closed, OpenLabels.Wait.Zero g ∧
      (∀ x : Closed, ¬ P (g ·ₗ x)) ∧
      (∀ x y : Closed, Beta (g ·ₗ x) (g ·ₗ y) ↔ Beta x y) := by
  obtain ⟨g,z,v⟩ := room s a h
  exact ⟨g,z,v,fun _ _ => ⟨fun d => (ZeroReturn.Sequence.cancelBoth z z d).2,
    fun d => .app .refl d⟩⟩

theorem offStrong (f : Frame F (End c)) (d : ¬ Hit F (End c) t) :
    ∃ g : Closed, OpenLabels.Wait.Zero g ∧ Outside F (End c) (build F g) ∧
      ∀ x y, Beta (build F g ·ₗ x) y → ¬ easy F (g ·ₗ x) y := by
  obtain ⟨g,z,w⟩ := room (hitSearch F c) (hitSat F _) d
  have a (x) : Local F (End c) (g ·ₗ x) :=
    (localIff f).mpr (fun y b e => w x ⟨y,b,e⟩)
  exact ⟨g,z,roomMap f z a,fun x _ e => hard f (a x) ((made _ _ _).sound.symm.trans e)⟩

end FrontierResearch.Trap28.Call
#print axioms FrontierResearch.Trap28.Call.noExactRule
#print axioms FrontierResearch.Trap28.Call.manyRejections
#print axioms FrontierResearch.Trap28.Call.offStrong
```
