# Ordinary proof prices with many classes at each height · Lean input

28 December 2026 · [Reproduction](discount-replay.md)

Append this block to the complete Positive1 from [the previous replay](ladder-replay.md). See [scope](discount.md) and [hostile tests](../../reviews/commands28/discount.md).

SHA-256 `338ad4974f5af11233c41d00da400321d9112e0eecd164fedd2b9ba7e2462acc`

```lean
namespace FrontierResearch.Discount28
open T Meter28.Deliver
set_option autoImplicit false
variable {A B : Type} {m n p q : T A} {b : Bool}

class Promo where
  pick : Closed
  rigid : Factor.normal pick = true

variable [e : Promo]

def Gate (b : Bool) (n : T A) :=
  b = true ∨ n = pi ∨ (∃ x, n = box x) ∨ n = ren Empty.elim e.pick

theorem Gate.rename (g : Gate b n) (r : A → B) : Gate b (ren r n) := by
  rcases g with h | rfl | ⟨_,rfl⟩ | rfl
  · exact .inl h
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨_,rBox _ _⟩))
  · refine .inr (.inr (.inr ?_))
    rw [renRen]
    congr 1
    funext x
    cases x

theorem Gate.subst (g : Gate b n) (s : A → T B) : Gate b (sub s n) := by
  rcases g with h | rfl | ⟨_,rfl⟩ | rfl
  · exact .inl h
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl ⟨_,sBox _ _⟩))
  · refine .inr (.inr (.inr ?_))
    rw [subRen]
    have h : (fun x : Empty => s (Empty.elim x)) =
        (fun x => ren (Empty.elim : Empty → B) (var x)) := by
      funext x; cases x
    rw [h,← renSub,subId]

theorem Gate.keep (g : Gate b n) (d : Par n p) : Gate b p := by
  rcases g with h | rfl | ⟨x,rfl⟩ | rfl
  · exact .inl h
  · exact .inr (.inl (Factor.normalRigid (m := pi) rfl d))
  · cases d with
    | lam a =>
      cases a with
      | lam a =>
        obtain ⟨_,u,rfl⟩ := Recurrence.unrenameStep _ a
        obtain ⟨_,_,rfl⟩ := Recurrence.unrenameStep _ u
        exact .inr (.inr (.inl ⟨_,rfl⟩))
  · have u : Factor.normal (ren (Empty.elim : Empty → A) e.pick) = true :=
      (BohmSeed.normalRen _ _).trans e.rigid
    exact .inr (.inr (.inr (Factor.normalRigid u d)))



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


end FrontierResearch.Discount28
#print axioms FrontierResearch.Discount28.MeterProject.project

namespace FrontierResearch.Discount28.Copy
open T Stages Meter28.Deliver
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C : Type} {m n p q : T A} [e : Promo]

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

theorem Zero.root (a : T (Option A)) (u : T A) :
    Zero (T.lam a ·ₗ box u) (sub (plug (box u)) a) :=
  Steps.more (ℓ := false) (i := 0)
    (Pulse.root (.inr (.inr (.inl ⟨_,rfl⟩))) (.refl _) (.refl _)) .done

theorem Zero.proj (a : T (Option A)) :
    Zero (T.lam a ·ₗ pi) (sub (plug pi) a) :=
  Steps.more (ℓ := false) (i := 0)
    (Pulse.root (.inr (.inl rfl)) (.refl _) (.refl _)) .done

theorem Zero.boxes (u : Zero m n) : Zero (box m) (box n) :=
  .lam (.lam ((u.rename some).rename some))

theorem openBox (x : T A) : Zero (un (box x)) x := by
  have g : Zero (box x ·ₗ pi) (lam (ren some x)) := by
    refine (Zero.proj _).trans ?_
    simp only [sub,subRen,up,plug]
    rw [← renSub,subId]
    exact .refl _
  refine (g.app (.refl _)).trans ((Zero.proj _).trans ?_)
  rw [cancel]
  exact .refl _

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

theorem arUse (x y : T A) : Zero (ar ·ₗ box x ·ₗ box y) (x ·ₗ y) :=
  (feed _ _ _).trans (.app (openBox _) (openBox _))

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

theorem read (m : Closed) :
    Zero (tr (encode m) ·ₗ box ar ·ₗ box br) m := by
  refine (feed _ _ _).trans ?_
  have h := restore m (fun x => some (some x)) (some none) none id (both ar br)
    rfl rfl (fun x => nomatch x)
  rw [rIdent] at h
  exact h

end FrontierResearch.Discount28.Copy
#print axioms FrontierResearch.Discount28.Copy.run
#print axioms FrontierResearch.Discount28.Copy.read

namespace FrontierResearch.Discount28.Copy
open T Stages Meter28.Deliver
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {J x y : Closed} {i : Nat}

def arg (i : Nat) := box (tr (sc i))
def upOne : Closed := lam (box (ren some (tr inc) ·ₗ var none))
def upTwo : Closed := lam (ren some upOne ·ₗ (ren some upOne ·ₗ var none))
def dispatch (J : Closed) : Closed :=
  lam (ren some (tr J) ·ₗ var none ·ₗ ren some (box ar) ·ₗ ren some (box br))
def data (J : Closed) : Data := ⟨dispatch J,upTwo,upOne,arg 0⟩

variable [e : Promo]

theorem advance (h : Zero x (arg i)) : Zero (upOne ·ₗ x) (arg (i+1)) := by
  have g : Red (inc ·ₗ sc i) (sc (i+1)) := .step (.root (.refl _) (.refl _)) .refl
  refine ((Zero.refl upOne).app h).trans ((Zero.root _ _).trans ?_)
  rw [sBox,sub,cancel,sub,plug]
  exact (run g).boxes

theorem jump (h : Zero x (arg i)) : Zero (upTwo ·ₗ x) (arg (i+2)) := by
  refine ((Zero.refl upTwo).app h).trans ((Zero.root _ _).trans ?_)
  simp only [sub,cancel,plug]
  exact advance (advance (.refl _))

theorem indexPath (i : Nat) (J : Closed) : Zero (index (data J) i) (arg (2*i)) := by
  induction i with
  | zero => exact .refl _
  | succ i h =>
    rw [Nat.mul_succ]
    exact jump h

theorem print (h : Zero x (arg i)) (g : Red (J ·ₗ sc i) (encode y)) :
    Zero (dispatch J ·ₗ x) y := by
  refine ((Zero.refl _).app h).trans ((Zero.root _ _).trans ?_)
  simp only [sub,cancel,plug]
  exact (((run g).app (.refl _)).app (.refl _)).trans (read y)

theorem leftJob (u : Red (J ·ₗ sc (2*i)) (encode y)) : Zero (entry (data J) i) y :=
  print (indexPath i J) u

theorem rightJob (u : Red (J ·ₗ sc (2*i+1)) (encode y)) : Zero (twice (data J) i) y :=
  print (advance (indexPath i J)) u

end FrontierResearch.Discount28.Copy
#print axioms FrontierResearch.Discount28.Copy.leftJob
#print axioms FrontierResearch.Discount28.Copy.rightJob

namespace FrontierResearch.Discount28.Clock
open T Stages Meter28.Deliver Meter28.Exact Directed.Delay Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F X Y : Closed} {i j k : Nat}

def tag (i : Nat) := suspend i I
def choose : Closed := lam (lam (lam (lam (var (some (some (some none)))))))
def sel (k : Nat) := suspend k (box choose)
def signal (k i : Nat) (F v : Closed) :=
  chain k v ·ₗ sel k ·ₗ tag i ·ₗ box (fuel F) ·ₗ box ar ·ₗ box br

def drive (k i : Nat) (F : Closed) : Closed :=
  let v : T (Option Empty) := var none
  lam (chain k v ·ₗ ren some (sel k) ·ₗ ren some (tag i) ·ₗ ren some (box (fuel F))
    ·ₗ ren some (box ar) ·ₗ ren some (box br) ·ₗ (chain k v ·ₗ v))

theorem openDrive (k i : Nat) (F x : Closed) :
    Par (drive k i F ·ₗ x) (signal k i F x ·ₗ (chain k x ·ₗ x)) := by
  unfold drive signal
  dsimp only
  have fire (m : T (Option Empty)) : Par (lam m ·ₗ x) (sub (plug x) m) :=
    .root (.refl _) (.refl _)
  let v : T (Option Empty) := var none
  have g := fire (chain k v ·ₗ ren some (sel k) ·ₗ ren some (tag i) ·ₗ ren some (box (fuel F))
    ·ₗ ren some (box ar) ·ₗ ren some (box br) ·ₗ (chain k v ·ₗ v))
  simp only [v,sub,plug,subChain,cancel] at g
  exact g

theorem normalTag (i : Nat) : normal (tag i) = true := suspendNormal i rfl
theorem normalSel (k : Nat) : normal (sel k) = true := suspendNormal k rfl

theorem driveNormal (k i : Nat) (F : Closed) : normal (drive k i F) = true := by
  obtain ⟨a,b⟩ := neutral k (var (none : Option Empty)) rfl rfl
  simp only [drive,normal,a,b,BohmSeed.normalRen,nBox,normalTag,normalSel,nFuel]
  rfl

theorem release (x y z : Closed) : Red (box x ·ₗ y ·ₗ z) x := by
  refine (Generator.fire.app .refl).trans ?_
  simp only [sub,subRen,up,plug]
  rw [←renSub,subId]
  refine Generator.fire.trans ?_
  rw [cancel]
  exact .refl

theorem select (a b d p q r : Closed) :
    Red (box choose ·ₗ a ·ₗ b ·ₗ d ·ₗ p ·ₗ q ·ₗ r) d := by
  refine ((((release _ _ _).app .refl).app .refl).app .refl |>.app .refl).trans ?_
  have h : Red (choose ·ₗ d) (lam (ren some (box d))) := by
    refine Generator.fire.trans ?_
    simp only [sub,up,plug,box,ren,renRen]
    exact .refl
  refine (((h.app .refl).app .refl).app .refl).trans ?_
  refine ((Generator.fire.app .refl).app .refl).trans ?_
  rw [cancel]
  exact release _ _ _

theorem takeCode (k i : Nat) (F : Closed) :
    Red (drive k i F ·ₗ sel k) (box (fuel F)) := by
  refine .step (openDrive _ _ _ _) ?_
  have u := Directed.Delay.strip k (box choose)
  exact (Red.app (.app (.app (.app (.app (.app u .refl) .refl) .refl) .refl) .refl)
    .refl).trans (select _ _ _ _ _ _)

theorem readSignal (a : Red (chain k X) (drive k i F)) :
    Red (signal k i F X) F := by
  have t := (a.app (.refl (m := sel k))).trans (takeCode k i F)
  have d := ((t.app (.refl (m := tag i))).app (.refl (m := box (fuel F)))).trans
    (release _ _ _)
  exact ((d.app .refl).app .refl).trans (Meter28.erase (read F))

open Recurrence in
theorem tagSize (i : Nat) : nodes (tag i) = 2+i := by
  unfold tag
  induction i with
  | zero => rfl
  | succ k h => rw [suspend,nodes,nodesRen,h]; omega

theorem driveInj (h : drive k i F = drive k j F) : i = j := by
  have t := (app.inj (app.inj (app.inj (app.inj (app.inj (lam.inj h)).1).1).1).1).2
  have u := congrArg (sub (plug I)) t
  rw [cancel,cancel] at u
  have g := congrArg Recurrence.nodes u
  rw [tagSize,tagSize] at g
  omega

end FrontierResearch.Discount28.Clock
#print axioms FrontierResearch.Discount28.Clock.readSignal
#print axioms FrontierResearch.Discount28.Clock.driveInj

namespace FrontierResearch.Discount28.Clock
open T Stages Meter28.Deliver Meter28.Exact Directed.Delay Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y : Closed} {i j k a b : Nat}

def two (x : Closed) := lam (var none ·ₗ ren some x)
def one (x : Closed) := lam (ren some x)

def layers : Nat → Nat
  | 0 => 0
  | 1 => 1
  | a+2 => layers a + 1

def add : Nat → Closed → Closed
  | 0, m => m
  | 1, m => one m
  | a+2, m => two (add a m)

def seedAt (a i : Nat) (F : Closed) := add a (drive (layers a) i F)
def delayed (a i : Nat) (F : Closed) := chain (layers a) (seedAt a i F) ·ₗ seedAt a i F
def view (a i : Nat) (F : Closed) := signal (layers a) i F (seedAt a i F)

theorem oneNormal (u : normal x = true) : normal (one x) = true := by
  rw [one,normal,BohmSeed.normalRen,u]

theorem twoNormal (u : normal x = true) : normal (two x) = true := by
  rw [two,normal,normal,BohmSeed.normalRen,u]
  rfl

theorem addNormal (a : Nat) (u : normal x = true) : normal (add a x) = true := by
  match a with
  | 0 => exact u
  | 1 => exact oneNormal u
  | a+2 => exact twoNormal (addNormal a u)

theorem seedNormalAt (a i : Nat) (F : Closed) : normal (seedAt a i F) = true :=
  addNormal _ (driveNormal _ _ _)

@[instance_reducible] def grant (a j : Nat) (F : Closed) : Promo where
  pick := seedAt a j F
  rigid := seedNormalAt a j F

theorem injOne (h : one x = one y) : x = y := by
  have t := congrArg (sub (plug I)) (lam.inj h)
  rwa [cancel,cancel] at t

theorem injTwo (h : two x = two y) : x = y := by
  have t := congrArg (sub (plug I)) (app.inj (lam.inj h)).2
  rwa [cancel,cancel] at t

theorem noDriveOne (k i : Nat) (F x : Closed) : drive k i F ≠ one x := by
  intro u
  have t (z : Closed) : signal k i F z ·ₗ (chain k z ·ₗ z) = x := by
    have d := congrArg (sub (plug z)) (lam.inj u)
    simp only [sub,plug,subChain,cancel] at d
    exact d
  have v := (app.inj (app.inj ((t I).trans (t (I ·ₗ I)).symm)).2).2
  cases v

theorem addTag (a b : Nat)
    (u : add a (drive k i F) = add b (drive k j F)) : i = j := by
  match a,b with
  | 0,0 => exact driveInj u
  | 0,1 => exact (noDriveOne _ _ _ _ u).elim
  | 1,0 => exact (noDriveOne _ _ _ _ u.symm).elim
  | 1,1 => exact driveInj (injOne u)
  | 0,_+2 => cases u
  | 1,_+2 => cases u
  | _+2,0 => cases u
  | _+2,1 => cases u
  | a+2,b+2 => exact addTag a b (injTwo u)

theorem notBox (a k i : Nat) (F x : Closed) : add a (drive k i F) ≠ box x := by
  intro h
  match a with
  | 0 => cases h
  | 1 =>
    have g : drive k i F = one x := injOne (y := one x) (by
      rw [add] at h
      rw [h]
      simp only [one,box,ren,renRen]
      rfl)
    exact noDriveOne _ _ _ _ g
  | _+2 => cases h

theorem notPi (a k i : Nat) (F : Closed) : add a (drive k i F) ≠ pi := by
  intro h
  match a with
  | 0 => cases h
  | 1 => cases h
  | _+2 => cases h

theorem notI (a k i : Nat) (F : Closed) : add a (drive k i F) ≠ I := by
  intro h
  match a with
  | 0 => cases h
  | 1 => cases h
  | _+2 => cases h

theorem closed (x : Closed) : ren Empty.elim x = x := by
  have t : (Empty.elim : Empty → Empty) = id := by funext z; cases z
  rw [t,rIdent]

theorem chargeI (a j : Nat) (F : Closed) : ¬ @Gate Empty (grant a j F) false I := by
  rintro (e|e|⟨_,e⟩|e)
  · cases e
  · cases e
  · cases e
  · rw [closed] at e
    exact notI _ _ _ _ e.symm

theorem chargeSeed (n a : Nat) (u : i ≠ j) (F : Closed) :
    ¬ @Gate Empty (grant a j F) false (add n (drive (layers a) i F)) := by
  rintro (e|e|⟨_,e⟩|e)
  · cases e
  · exact notPi _ _ _ _ e
  · exact notBox _ _ _ _ _ e
  · rw [closed] at e
    exact u (addTag n a e)

end FrontierResearch.Discount28.Clock
#print axioms FrontierResearch.Discount28.Clock.chargeI
#print axioms FrontierResearch.Discount28.Clock.chargeSeed

namespace FrontierResearch.Discount28.Clock
open T Meter28.Deliver Directed.Delay Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {m n p q z : Closed} {i j : Nat} [e : Promo]

structure Strict (m n : Closed) : Prop where
  tick : Tick m n
  move : Par m n
  lock : ∀ {p}, Pulse false m p → p = m

theorem Strict.arg (a : Strict m n) (b : normal p = true) : Strict (m ·ₗ p) (n ·ₗ p) := by
  refine ⟨a.tick.arg b,.app a.move (.refl _),?_⟩
  intro t d
  cases d with
  | app l r => rw [a.lock l,normalRigid b r.forget]
  | root => cases a.tick.1

theorem Strict.spine (a : Strict m n) (k : Nat) : Strict (chain k m) (chain k n) := by
  induction k generalizing m n with
  | zero => exact a
  | succ k ih => exact ih (a.arg (p := I) rfl)

theorem Strict.charge (a : Strict m n) (d : Rounds i m z) (u : z ≠ m) :
    ∃ j, i = j+1 ∧ Rounds j n z := by
  induction d generalizing n with
  | done => exact (u rfl).elim
  | @more ℓ k v w t f d ih =>
    cases ℓ
    · obtain rfl := a.lock f
      exact ih a u
    · rcases a.tick.2 _ f.forget with rfl | rfl
      · obtain ⟨j,l,g⟩ := ih a u
        exact ⟨k,rfl,pad g (by omega)⟩
      · exact ⟨k,rfl,d⟩

theorem strictRoot {a : T (Option Empty)} (b : normal a = true) (c : normal n = true)
    (u : ¬ Gate false n) :
    Strict (lam a ·ₗ n) (sub (plug n) a) := by
  refine ⟨⟨rfl,?_⟩,.root (.refl _) (.refl _),?_⟩
  · intro p v
    cases v with
    | app f g => left; rw [normalRigid (m := lam a) b f,normalRigid c g]
    | root f g => right; rw [normalRigid b f,normalRigid c g]
  · intro p v
    cases v with
    | app f g => rw [normalRigid (m := lam a) b f.forget,normalRigid c g.forget]
    | root h => exact (u h).elim

theorem single (a : normal m = true) (g : ¬ Gate false (I : Closed)) : Strict (one m ·ₗ I) m := by
  have t := strictRoot (a := ren some m) ((BohmSeed.normalRen _ _).trans a)
    (n := I) rfl g
  rw [cancel] at t
  exact t

theorem firstOfTwo (a : normal m = true) (g : ¬ Gate false (I : Closed)) :
    Strict (two m ·ₗ I) (I ·ₗ m) := by
  have t := strictRoot (a := var none ·ₗ ren some m) (twoNormal a) (n := I) rfl g
  simp only [sub,plug,cancel] at t
  exact t

theorem secondOfTwo (a : normal m = true) (g : ¬ Gate false m) :
    Strict (I ·ₗ m) m :=
  strictRoot (a := var none) rfl a g

inductive March : Nat → Closed → Closed → Prop where
  | same {m : Closed} : March 0 m m
  | more {i : Nat} {m n p : Closed} :
      Strict m n → March i n p → March (i+1) m p

theorem March.bill (d : March i m n) : Directed.Budget.Rounds i m n := by
  induction d with
  | same => exact .done
  | more a _ h => exact .more a.move h

theorem March.strip (d : March i m n) (u : normal p = true)
    (r : Rounds j (m ·ₗ p) z) (v : Meter28.Exact.Surface z) :
    ∃ k, j = k+i ∧ Rounds k (n ·ₗ p) z := by
  induction d generalizing j with
  | same => exact ⟨_,rfl,r⟩
  | @more k M N P d _ ih =>
    have w : z ≠ M ·ₗ p := by
      cases M with
      | var x => cases x
      | lam => cases d.tick.1
      | app => exact v _ _ _
    obtain ⟨l,a,t⟩ := (d.arg u).charge r w
    obtain ⟨b,f,c⟩ := ih t
    exact ⟨_,by omega,c⟩

theorem route (a : Nat) (d : normal m = true) (u : ¬ Gate false (I : Closed))
    (v : ∀ n, ¬ Gate false (add n m)) :
    March a (chain (layers a) (add a m)) m := by
  match a with
  | 0 => exact .same
  | 1 => exact .more (single d u) .same
  | k+2 =>
    rw [layers,add,chain]
    exact .more ((firstOfTwo (addNormal k d) u).spine (layers k))
      (.more ((secondOfTwo (addNormal k d) (v k)).spine (layers k)) (route k d u v))

end FrontierResearch.Discount28.Clock
#print axioms FrontierResearch.Discount28.Clock.route
#print axioms FrontierResearch.Discount28.Clock.March.strip

namespace FrontierResearch.Discount28.Clock
open T Meter28.Deliver Directed.Delay Factor Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F x y z : Closed} {i j k a b : Nat} {c : Stages.Data}

theorem order (u : i ≠ j) (a : Nat) (F : Closed) :
    @March (grant a j F) a (chain (layers a) (seedAt a i F)) (drive (layers a) i F) := by
  letI := grant a j F
  exact route a (driveNormal _ _ _) (chargeI a j F) (fun n => chargeSeed n a u F)

theorem power (a i : Nat) (F : Closed) :
    Directed.Budget.Rounds a (chain (layers a) (seedAt a i F)) (drive (layers a) i F) :=
  by
    letI := grant a (i+1) F
    exact (order (Nat.ne_of_lt (Nat.lt_succ_self i)) a F).bill

theorem signalOut (a i : Nat) (F : Closed) : Red (view a i F) F :=
  readSignal (Directed.Budget.erase (power a i F))

theorem start (a i : Nat) (F : Closed) :
    Directed.Budget.Rounds a (delayed a i F) (drive (layers a) i F ·ₗ seedAt a i F) :=
  Directed.Budget.map (fun x => x ·ₗ seedAt a i F) (fun u => .app u (.refl _)) (power a i F)

theorem ordinary (a i : Nat) (F : Closed) :
    Directed.Budget.Rounds (a+1) (delayed a i F) (view a i F ·ₗ delayed a i F) :=
  Directed.Budget.append (start a i F) (.more (openDrive _ _ _ _) .done)

theorem reaches (a i : Nat) (F : Closed) :
    Red (delayed a i F) (F ·ₗ delayed a i F) :=
  (Directed.Budget.erase (ordinary a i F)).trans ((signalOut _ _ _).app .refl)

theorem upper (a i : Nat) (F : Closed) :
    Meter28.Threshold.fullAt F (a+1) (delayed a i F) := by
  obtain ⟨z,u,h⟩ := Ladder28.cascade (signalOut a i F) (ordinary a i F)
  exact ⟨z,u,_,h,.refl⟩

theorem pending (v : Red (classifier c ·ₗ x) z) :
    z ≠ drive k i F ·ₗ y := by
  intro t
  cases t
  rcases Shorten.expose (n := Shorten.out (body c) x) .root v with u|u
  · cases u with
    | app f _ =>
      cases f with
      | lam d =>
        obtain ⟨_,w,_⟩ := Shorten.binder d
        cases w
  · rw [outBody] at u
    obtain ⟨_,w,_⟩ := Shorten.binder u
    cases w

theorem lastStep [e : Promo] (g : ¬ Gate false x) (t : normal x = true) :
    Strict (drive k i F ·ₗ x) (signal k i F x ·ₗ (chain k x ·ₗ x)) := by
  let v : T (Option Empty) := var none
  have d := strictRoot (a := chain k v ·ₗ ren some (sel k) ·ₗ ren some (tag i)
    ·ₗ ren some (box (Meter28.Exact.fuel F)) ·ₗ ren some (box ar)
    ·ₗ ren some (box br) ·ₗ (chain k v ·ₗ v)) (driveNormal k i F) t g
  simp only [v,sub,plug,subChain,cancel] at d
  exact d

theorem charged (u : i ≠ j) (d : @Rounds Empty (grant a j F) b (delayed a i F) z)
    (v : Red (classifier c ·ₗ x) z) :
    ∃ r, b = r+(a+1) ∧ @Rounds Empty (grant a j F) r (view a i F ·ₗ delayed a i F) z := by
  letI := grant a j F
  obtain ⟨l,h,t⟩ := (order u a F).strip (seedNormalAt a i F) d (Meter28.Exact.reached v)
  have f : Strict (drive (layers a) i F ·ₗ seedAt a i F)
      (view a i F ·ₗ delayed a i F) :=
    lastStep (chargeSeed a a u F) (seedNormalAt _ _ _)
  obtain ⟨r,o,g⟩ := f.charge t (pending v)
  exact ⟨r,by omega,g⟩

end FrontierResearch.Discount28.Clock
#print axioms FrontierResearch.Discount28.Clock.charged
#print axioms FrontierResearch.Discount28.Clock.upper

namespace FrontierResearch.Discount28.Clock
open T Meter28.Deliver Directed.Delay Factor Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G x y : Closed} {i j k a b : Nat} [e : Promo]

theorem convertOrd (h : Directed.Budget.Rounds i x y) : Rounds i x y := by
  induction h with
  | done => exact .done
  | more d _ ih => exact .more (paid d) ih

theorem shift (u : Par F G) (d : Rounds i x y) (l : 0 < i) :
    Rounds i (F ·ₗ x) (G ·ₗ y) := by
  induction d with
  | done => omega
  | @more ℓ k v w t f d ih =>
    cases ℓ
    · exact .more (ℓ := false) (.app (.refl _) f) (ih l)
    · exact .more (ℓ := true) (.app (paid u) f)
        (map (fun x => G ·ₗ x) (fun u => .app (.refl _) u) d)

theorem cascade (a : Red F G) (h : Rounds i x (F ·ₗ x)) (l : 0 < i) :
    ∃ z, Beta x z ∧ Rounds i z (G ·ₗ z) := by
  induction a generalizing x with
  | refl => exact ⟨_,.refl,h⟩
  | step t _ ih =>
    obtain ⟨z,f,d⟩ := ih (shift t h l)
    exact ⟨z,(erase h).sound.trans f,d⟩

theorem freeDrive (u : Gate false x) :
    Pulse false (drive k i F ·ₗ x) (signal k i F x ·ₗ (chain k x ·ₗ x)) := by
  let v : T (Option Empty) := var none
  have t (m : T (Option Empty)) : Pulse false (lam m ·ₗ x) (sub (plug x) m) :=
    .root u (.refl _) (.refl _)
  have g := t (chain k v ·ₗ ren some (sel k) ·ₗ ren some (tag i) ·ₗ
    ren some (box (Meter28.Exact.fuel F)) ·ₗ ren some (box ar)
    ·ₗ ren some (box br) ·ₗ (chain k v ·ₗ v))
  simp only [v,sub,plug,subChain,cancel] at g
  exact g

omit e in
theorem chosen (F : Closed) (j : Nat) (l : 0 < a) :
    ∃ z, Beta (delayed a j F) z ∧ @Rounds Empty (grant a j F) a z (F ·ₗ z) := by
  letI := grant a j F
  have u : Gate false (seedAt a j F) := .inr (.inr (.inr (closed _).symm))
  have p : Rounds 0 (drive (layers a) j F ·ₗ seedAt a j F)
      (view a j F ·ₗ delayed a j F) := .more (ℓ := false) (i := 0) (freeDrive u) .done
  exact cascade (signalOut a j F) (append (convertOrd (start a j F)) p) l

end FrontierResearch.Discount28.Clock
#print axioms FrontierResearch.Discount28.Clock.chosen

namespace FrontierResearch.Discount28.Scope
open T MeterProject Clock Stages Meter28.Threshold
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {i j k a b : Nat} {X Y : Closed}

def fast (c : Stages.Data) (a : Nat) (Y : Closed) :=
  Directed.Budget.Compare a Y (classifier c ·ₗ Y)

/-- This condition on the raw list is uniform in the supplemental discount. -/
def Printed (c : Stages.Data) (a : Nat) := ∀ Y, End c Y →
  ∃ U, (∀ e : Promo, @Compare Empty e 0 Y U) ∧ fast c a U

variable [e : Promo]

def pool (c : Stages.Data) (a : Nat) (Y : Closed) :=
  End c Y ∨ Compare a Y (classifier c ·ₗ Y)

theorem change (d : fast c a Y) : Compare a Y (classifier c ·ₗ Y) := by
  obtain ⟨_,u,v⟩ := d
  exact ⟨_,convertOrd u,v⟩

theorem cost (p : Printed c a) (u : pool c a Y) :
    ∃ U, pool c a U ∧ Compare a Y (classifier c ·ₗ U) := by
  rcases u with h|h
  · obtain ⟨U,v,t⟩ := p _ h
    exact ⟨_,.inr (change t),by simpa only [Nat.zero_add] using (v e).right (change t)⟩
  · exact ⟨Y,.inr h,h⟩

theorem both (p : Compare i (Shorten.out (body c) X) (classifier c ·ₗ Y)) :
    Compare i (Shorten.out (body c) X) (Shorten.out (body c) Y) := by
  obtain ⟨z,u,v⟩ := p
  have t := erase u
  rw [outBody] at t
  obtain ⟨_,rfl,_⟩ := Shorten.binder t
  rcases Shorten.expose (n := Shorten.out (body c) Y) .root v with a|a
  · cases a
  · exact ⟨_,u,a⟩

omit e in
theorem cheaper (p : Printed c a) (d : i ≠ j)
    (g : @pool (grant a j (classifier c)) c a Y)
    (w : @Compare Empty (grant a j (classifier c)) k (delayed a i (classifier c)) Y) :
    ∃ r Z, r < k ∧ @pool (grant a j (classifier c)) c a Z ∧
      @Compare Empty (grant a j (classifier c)) r (delayed a i (classifier c)) Z := by
  let C := classifier c
  letI := grant a j C
  obtain ⟨U,u,f⟩ := cost p g
  obtain ⟨z,m,n⟩ := w.right f
  obtain ⟨r,l,q⟩ := charged d m n
  have v : Compare r (view a i C ·ₗ delayed a i C) (C ·ₗ U) := ⟨_,q,n⟩
  have t : Red (view a i C ·ₗ delayed a i C) (Shorten.out (body c) (delayed a i C)) :=
    ((signalOut a i C).app .refl).trans Generator.fire
  obtain ⟨Z,h,b⟩ := project (both (v.left t))
  refine ⟨r,Z,by omega,?_,b⟩
  rcases h with rfl | o
  · exact u
  · exact .inl o

omit e in
theorem excludes (p : Printed c a) (d : i ≠ j)
    (g : @pool (grant a j (classifier c)) c a Y)
    (w : @Compare Empty (grant a j (classifier c)) k (delayed a i (classifier c)) Y) :
    False := by
  induction k using Nat.strongRecOn generalizing Y with
  | ind _ ih =>
    obtain ⟨r,Z,l,v,t⟩ := cheaper p d g w
    exact ih r l v t

omit e in
theorem floor (p : Printed c a) (i : Nat) :
    ¬ fullAt (classifier c) a (delayed a i (classifier c)) := by
  letI := grant a (i+1) (classifier c)
  rintro ⟨y,g,t,h,q⟩
  obtain ⟨_,u⟩ := compareIff.mp g
  exact excludes p (Nat.ne_of_lt (Nat.lt_succ_self i)) (.inr ⟨t,convertOrd h,q⟩) u

omit e in
theorem different (p : Printed c a) (l : 0 < a) (i j : Nat)
    (u : Beta (delayed a i (classifier c)) (delayed a j (classifier c))) : i = j := by
  letI := grant a j (classifier c)
  by_cases d : i = j
  · exact d
  obtain ⟨z,q,f⟩ := chosen (classifier c) j l
  obtain ⟨_,g⟩ := compareIff.mp (u.trans q)
  exact (excludes p d (.inr ⟨_,f,.refl⟩) g).elim

omit e in
theorem multitude (p : Printed c a) (l : 0 < a) :
    ∃ f : Nat → Closed, (∀ i, Fixed (classifier c) (f i)) ∧
      (∀ i j, Beta (f i) (f j) → i = j) ∧
      ∀ i, fullAt (classifier c) (a+1) (f i) ∧ ¬ fullAt (classifier c) a (f i) :=
  ⟨fun i => delayed a i (classifier c),fun i => (reaches _ i _).sound.symm,
   different p l,fun i => ⟨upper _ i _,floor p i⟩⟩

end FrontierResearch.Discount28.Scope
#print axioms FrontierResearch.Discount28.Scope.floor
#print axioms FrontierResearch.Discount28.Scope.different
#print axioms FrontierResearch.Discount28.Scope.multitude

namespace FrontierResearch.Discount28.Stream
open T MeterProject Stages Scope Meter28.Deliver Meter28.Threshold
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {i j k a b : Nat} {X Y J K : Closed}
  {code : Closed → Nat} {s : Nat → Nat} {L : Stages.Data → Nat → Closed}

def job (code : Closed → Nat) (x : Closed) := Copy.data (applyText code x)

structure Table (L : Stages.Data → Nat → Closed) (s : Nat → Nat) : Prop where
  valid : ∀ c i, ∃ t, Scope.fast c (s t + 1) (L c i)
  covers : ∀ c t y, Scope.fast c (s t + 1) y → ∃ i, L c i = y

structure Program (code : Closed → Nat) (L : Stages.Data → Nat → Closed) (K : Closed) : Prop where
  even : ∀ x i, Red (K ·ₗ sc (code x) ·ₗ sc (2*i)) (encode (L (job code x) i))
  odd : ∀ x i, Red (K ·ₗ sc (code x) ·ₗ sc (2*i+1))
    (encode (point (classifier (job code x))))

structure Docket (c : Stages.Data) (s : Nat → Nat) : Prop where
  left : ∀ i, ∃ t y, (∀ e : Promo, @Compare Empty e 0 (entry c i) y) ∧ Scope.fast c (s t + 1) y
  right : ∀ i, ∀ e : Promo, @Compare Empty e 0 (twice c i) (point (classifier c))
  all : ∀ t y, Scope.fast c (s t + 1) y → ∃ i, Beta y (entry c i)

@[instance_reducible] def token : Promo := ⟨Factor.I,rfl⟩

theorem install (q : Table L s) (h : Program code L K) :
    Docket (job code K) s := by
  refine ⟨fun i => ?_,fun i e => ?_,fun t y w => ?_⟩
  · obtain ⟨t,g⟩ := q.valid (job code K) i
    refine ⟨t,_,fun e => ?_,g⟩
    letI := e
    exact ⟨_,Copy.leftJob (h.even K i),.refl⟩
  · letI := e
    exact ⟨_,Copy.rightJob (h.odd K i),.refl⟩
  · obtain ⟨i,rfl⟩ := q.covers _ _ _ w
    letI := token
    exact ⟨i,(erase (Copy.leftJob (h.even K i))).sound.symm⟩

theorem base (c : Stages.Data) (a : Nat) :
    Scope.fast c (a+1) (point (classifier c)) := by
  let F := classifier c
  have g : Par (point F) (F ·ₗ point F) := by
    unfold point
    have d : Par (app (delta F) (delta F))
        (sub (plug (delta F)) (ren some F ·ₗ (var none ·ₗ var none))) :=
      .root (.refl _) (.refl _)
    simp only [sub,plug,cancel] at d
    exact d
  exact ⟨_,Directed.Budget.pad (i := 1) (.more g .done) (by omega),.refl⟩

variable (d : Docket c s)
include d

theorem raw (i : Nat) : Beta (entry c i) (point (classifier c)) := by
  letI := token
  obtain ⟨_,_,p,g⟩ := d.left i
  have e := (p token).sound
  have r := (d.right i token).sound
  have w : Beta (classifier c ·ₗ entry c i) (entry c i) :=
    (Beta.app .refl e).trans (Beta.trans (Directed.Budget.Compare.sound g).symm e.symm)
  exact w.symm.trans ((Links.realize c i).trans
    ((Beta.app .refl r).trans (pointFixed _)))

theorem cancels : ∀ x y, Beta (classifier c ·ₗ x) (classifier c ·ₗ y) → Beta x y := by
  letI := token
  exact (Links.injectiveIff c).mpr fun i => (raw d i).trans (d.right i token).sound.symm

theorem printed (u : ∀ r, s r + 1 ≤ a) : Printed c a := by
  rintro Y ⟨i,rfl|rfl⟩
  · obtain ⟨t,y,g,w,z,b⟩ := d.left i
    exact ⟨_,g,_,Directed.Budget.pad z (u t),b⟩
  · obtain ⟨w,z,b⟩ := base c (s 0)
    exact ⟨_,d.right i,_,Directed.Budget.pad z (u 0),b⟩

theorem same (h : fullAt (classifier c) a X) (v : a ≤ s i + 1) :
    Beta X (point (classifier c)) := by
  obtain ⟨y,e,w,t,g⟩ := h
  obtain ⟨j,r⟩ := d.all i y ⟨_,Directed.Budget.pad t v,g⟩
  exact e.trans (r.trans (raw d j))

theorem first (X : Closed) :
    fullAt (classifier c) 1 X ↔ Beta X (point (classifier c)) := by
  constructor
  · exact fun h => same d h (Nat.succ_le_succ (Nat.zero_le (s 0)))
  · intro h
    exact ⟨_,h,base c 0⟩

def exactAt (F : Closed) (a : Nat) (x : Closed) :=
  fullAt F (a+1) x ∧ ¬ fullAt F a x

theorem count (a : Nat) (l : 0 < a) :
    (∀ t, s t + 1 ≤ a) ↔
      ∃ f : Nat → Closed, (∀ i, Fixed (classifier c) (f i)) ∧
        (∀ i j, Beta (f i) (f j) → i = j) ∧
        ∀ i, exactAt (classifier c) a (f i) := by
  constructor
  · exact fun u => multitude (printed d u) l
  · rintro ⟨f,_,_,w⟩ t
    by_cases v : s t + 1 ≤ a
    · exact v
    have e := same d (w 0).1 (i := t) (by omega)
    obtain ⟨y,g,z,k,m⟩ := (first d _).mpr e
    exact ((w 0).2 ⟨_,g,z,Directed.Budget.pad k l,m⟩).elim

theorem gap (v : a ≤ s i) (l : 0 < a) (X : Closed) :
    ¬ exactAt (classifier c) a X := by
  rintro ⟨h,g⟩
  obtain ⟨y,e,z,k,m⟩ := (first d _).mpr (same d h (Nat.succ_le_succ v))
  exact g ⟨_,e,z,Directed.Budget.pad k l,m⟩

theorem unique (u : ∀ n, ∃ r, n ≤ s r) : alone (classifier c) := by
  intro x h
  obtain ⟨i,g⟩ := Directed.Budget.compareIff.mp (Beta.symm h)
  obtain ⟨r,v⟩ := u i
  exact same d ⟨_,.refl,g⟩ (Nat.le_succ_of_le v)

omit d in
theorem spectrum (q : Table L s) (w : Program code L K) :
    let F := classifier (job code K)
    (∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y) ∧
    (∀ x, ¬ fullAt F 0 x) ∧
    (∀ x, fullAt F 1 x ↔ Beta x (point F)) ∧
    (∀ a, 0 < a → (∀ t, s t + 1 ≤ a) →
      ∃ f : Nat → Closed, (∀ i, Fixed F (f i)) ∧
        (∀ i j, Beta (f i) (f j) → i = j) ∧ ∀ i, exactAt F a (f i)) ∧
    (∀ a, 0 < a → ∀ t, a ≤ s t → ∀ x, ¬ exactAt F a x) ∧
    ((∀ n, ∃ r, n ≤ s r) → alone F) := by
  have e := install q w
  exact ⟨cancels e,Ladder28.Preserve.positive _,first e,
    fun a l => (count e a l).mp,fun _ l _ v => gap e v l,unique e⟩

end FrontierResearch.Discount28.Stream
#print axioms FrontierResearch.Discount28.Stream.install
#print axioms FrontierResearch.Discount28.Stream.count
#print axioms FrontierResearch.Discount28.Stream.spectrum
```
