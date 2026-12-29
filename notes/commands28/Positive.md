# Finite support at each price in one singleton · Lean input

28 December 2026 · [Reproduction](finite-replay.md)

Append to Fee2 as specified by the [runner](../../experiments/commands28/rankchecks.py). [Argument](finite.md) and [hostile review](../../reviews/commands28/finite.md).

SHA-256 `928ee7f19010e313acae3929d447c1a0193db5bdd4f155ebf2fc1c5a59afdd82`

```lean
namespace FrontierResearch.Depth28
open T Meter28.Deliver
set_option autoImplicit false
abbrev Flag := Option Bool
abbrev Word := List Bool

def mark : Flag → Word → Word
  | none, i => i
  | some f, i => f :: i

variable {A B : Type} {m n p q : T A} {b : Flag}
def Seal (v : T A) :=
  (∃ x, Beta v (box x)) ∨ Beta v pi ∨
    ∃ (i : Nat) (r : Empty → T A), Beta v (sub r (tr (sc i)))

theorem betaApply (a : Beta m n) (r : A → T B) : Beta (sub r m) (sub r n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp a
  exact churchRosser.mpr ⟨_,u.map (fun d => d.subst (fun x => Par.refl (r x))),
    v.map (fun d => d.subst (fun x => Par.refl (r x)))⟩

theorem Seal.back (d : Beta m n) (a : Seal n) : Seal m := by
  rcases a with ⟨_,s⟩|s|⟨_,_,s⟩
  · exact .inl ⟨_,d.trans s⟩
  · exact .inr (.inl (d.trans s))
  · exact .inr (.inr ⟨_,_,d.trans s⟩)

theorem Seal.rename (a : Seal m) (r : A → B) : Seal (ren r m) := by
  rcases a with ⟨x,s⟩|s|⟨_,_,s⟩
  · refine .inl ⟨ren r x,?_⟩
    rw [← rBox]
    exact Factor.weaken s r
  · exact .inr (.inl (Factor.weaken s r))
  have h := Factor.weaken s r
  rw [renSub] at h
  exact .inr (.inr ⟨_,_,h⟩)

theorem Seal.subst (a : Seal m) (r : A → T B) : Seal (sub r m) := by
  rcases a with ⟨x,s⟩|s|⟨_,_,s⟩
  · refine .inl ⟨sub r x,?_⟩
    rw [← sBox]
    exact betaApply s r
  · exact .inr (.inl (betaApply s r))
  have h := betaApply s r
  rw [subSub] at h
  exact .inr (.inr ⟨_,_,h⟩)

def Safe (v : T A) :=
  (∃ x, v = lam (lam x)) ∧ Seal v

variable [e : Trap28.Target]

def Gate (b : Flag) (m n : T A) :=
  b = some true ∨ (b = some false ∧ ¬ Trap28.Paired m n) ∨ (b = none ∧ Safe n)

theorem Gate.rename (g : Gate b m n) (r : A → B) : Gate b (ren r m) (ren r n) := by
  rcases g with h|⟨h,f⟩|⟨h,⟨_,rfl⟩,s⟩
  · exact .inl h
  · exact .inr (.inl ⟨h,(Trap28.Gate.rename (b := false) (.inr f) r).resolve_left (by decide)⟩)
  · refine .inr (.inr ⟨h,⟨_,rfl⟩,?_⟩)
    exact s.rename r

theorem Gate.subst (g : Gate b m n) (r : A → T B) : Gate b (sub r m) (sub r n) := by
  rcases g with h|⟨h,f⟩|⟨h,⟨_,rfl⟩,s⟩
  · exact .inl h
  · exact .inr (.inl ⟨h,(Trap28.Gate.subst (b := false) (.inr f) r).resolve_left (by decide)⟩)
  · refine .inr (.inr ⟨h,⟨_,rfl⟩,?_⟩)
    exact s.subst r

theorem Gate.keep (g : Gate b m n) (d : Par m p) (t : Par n q) : Gate b p q := by
  rcases g with h|⟨h,f⟩|⟨h,⟨_,rfl⟩,s⟩
  · exact .inl h
  · exact .inr (.inl ⟨h,(Trap28.Gate.keep (b := false) (.inr f) d t).resolve_left (by decide)⟩)
  · refine .inr (.inr ⟨h,?_,?_⟩)
    · cases t with | lam u => cases u; exact ⟨_,rfl⟩
    · exact Seal.back t.sound.symm s

inductive Pulse (b : Flag) : {A : Type} → T A → T A → Prop where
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

theorem paid (h : Par m n) : Pulse (some true) m n := by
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
variable {ℓ : Flag} {i j : Nat}

inductive Meter (ℓ : Flag) : {A : Type} → T A → T A → Nat → Prop where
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

inductive InnerPulse (ℓ : Flag) : T A → T A → Prop where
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


variable {i j : Word}
inductive Steps (R : Flag → T A → T A → Prop) : Word → T A → T A → Prop where
  | done {m : T A} : Steps R [] m m
  | more {ℓ : Flag} {i : Word} {m n p : T A} : R ℓ m n → Steps R i n p → Steps R (mark ℓ i) m p

abbrev Rounds (i : Word) (m n : T A) := Steps (fun ℓ => @Pulse _ ℓ A) i m n
abbrev Inner (i : Word) (m n : T A) := Steps InnerPulse i m n

theorem erase (h : Rounds i m n) : Red m n := by
  induction h with
  | done => exact .refl
  | more a _ ih => exact .step a.forget ih

theorem count (h : Red m n) : ∃ i, Rounds i m n := by
  induction h with
  | refl => exact ⟨[],.done⟩
  | step a _ ih =>
    obtain ⟨_,d⟩ := ih
    exact ⟨_,.more (paid a) d⟩

theorem append (h : Rounds i m n) (k : Rounds j n p) : Rounds (i++j) m p := by
  induction h with
  | done => simpa using k
  | @more ℓ _ _ _ _ a _ ih => cases ℓ <;> exact .more a (ih k)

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

def Compare (i : Word) (m n : T A) := ∃ t, Rounds i m t ∧ Red n t

theorem Compare.left (h : Compare i m n) (d : Red m p) : Compare i p n := by
  obtain ⟨_,r,s⟩ := h
  obtain ⟨_,u,v⟩ := rectangle r d
  exact ⟨_,u,s.trans v⟩

theorem Compare.right (h : Compare i m n) (d : Compare j n p) :
    Compare (i++j) m p := by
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
variable {c : Data} {k : Nat} {i : Word} {X Y M N : Closed} {R S U V Z : Body}

def End (c : Data) (M : Closed) := ∃ k, M = entry c k ∨ M = twice c k
def Source (c : Data) (Y M : Closed) := M = Y ∨ End c M
def Found (c : Data) (i : Word) (X Y : Closed) :=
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
inductive Seen (c : Data) (k : Nat) (i : Word) (M : Closed) : Body → Prop where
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

def AtStage (c : Data) (i : Word) (X Y : Closed) (Z : Body) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → Source c Y N → Stored c Y k S →
    Rounds i (stage c k M R) Z → Red (stage c k N S) Z → Found c i X Y

def AtTail (c : Data) (i : Word) (X Y : Closed) (Z : Body) :=
  ∀ {k R S}, Has c X k R → Stored c Y k S → Rounds i R Z → Red S Z → Found c i X Y

def Before (c : Data) (i : Word) (X Y : Closed) (Z : Body) :=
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

theorem descend (c : Data) (i : Word) (X Y : Closed) (Z : Body) :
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


end FrontierResearch.Depth28
#print axioms FrontierResearch.Depth28.MeterProject.project

namespace FrontierResearch.Depth28.Call
open T MeterProject Stages Factor
open Trap28.Call (W X G coat openCoat coatStep)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {t u m n p F x y z : Closed} {i : Word} {c : Stages.Data}
  {B : Closed → Prop}

structure Frame (F : Closed) (B : Closed → Prop) : Prop where
  stop : ∀ {y t u}, Red (F ·ₗ y) (W F t ·ₗ W F u) → False
  project : ∀ {x y i} [_g : Trap28.Target], Compare i (F ·ₗ x) (F ·ₗ y) →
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

theorem omegaEnd [g : Trap28.Target] {v w : T A} {r : Empty → A}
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

theorem omegaLeft [g : Trap28.Target] {v w : Closed} (d : Rounds i (omegaTerm ·ₗ v) w) :
    ∃ z, w = omegaTerm ·ₗ z ∧ Rounds i v z := by
  have no {a : T (Option Empty)} (l : Red omegaTerm (lam a)) : False := by
    cases omegaControl.2.1 _ l
  obtain ⟨_,_,rfl,l,u⟩ := inertApp d no
  rw [omegaControl.2.1 _ (erase l)]
  exact ⟨_,rfl,u⟩

theorem omegaRight (d : Red (omegaTerm ·ₗ x) y) :
    ∃ z, y = omegaTerm ·ₗ z ∧ Red x z := by
  letI : Trap28.Target := ⟨I⟩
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
          letI : Trap28.Target := ⟨I⟩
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

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Call.plain
#print axioms FrontierResearch.Depth28.Call.rigid

namespace FrontierResearch.Depth28.Call
open T MeterProject
open Trap28.Call (W X G protect half oneBinder changed supply readG fixed coat)
open Trap28.Call.Powers (nest reach)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F t x y z u v w m n : Closed} {c : Stages.Data} {b : Bool}
    {h j p k r s : Nat} {f : Flag} {i : Word} {B : Closed → Prop}

def Last (p : Nat) (i : Word) := false ∉ i ∧ i.length ≤ p

def Fits : Nat → Nat → Word → Prop
  | _,_,[] => True
  | h,p,false::l => Fits h p l
  | h+1,p,true::l => Fits h p l
  | 0,p,true::l => Last p (true::l)

theorem Last.fit (d : Last p i) (h : Nat) : Fits h p i := by
  induction i generalizing h with
  | nil => simp [Fits]
  | cons b i ih =>
    cases b
    · exact (d.1 List.mem_cons_self).elim
    cases h
    · exact d
    · apply ih
      unfold Last at d
      simp only [List.mem_cons,List.length_cons] at d
      exact ⟨fun e => d.1 (.inr e),by omega⟩

theorem Fits.extra (a : Fits h p i) : Fits (h+1) p i := by
  induction i generalizing h with
  | nil => simp [Fits]
  | cons b i ih =>
    cases b
    · exact ih a
    cases h with
    | succ h => exact ih a
    | zero =>
      rw [Fits] at a
      rw [Fits]
      have acquire : Last p i := by
        unfold Last at *
        simp only [List.mem_cons,List.length_cons] at a
        exact ⟨fun e => a.1 (.inr e),by omega⟩
      exact acquire.fit 0

theorem Fits.drop (a : Fits h p (mark f i)) : Fits h p i := by
  cases f with
  | none => exact a
  | some b =>
    cases b
    · exact a
    cases h
    · exact (show Fits 1 p (true::i) from a.extra)
    · exact Fits.extra a

theorem Fits.pad (a : Fits h p i) (j : Nat) :
    Fits h (p+j) (i ++ List.replicate j true) := by
  induction i generalizing h with
  | nil =>
    apply Last.fit
    simp [Last]
  | cons b i ih =>
    rw [List.cons_append]
    cases b
    · exact ih a
    cases h
    · rw [Fits] at *
      unfold Last at *
      simp at a ⊢
      exact ⟨a.1,by omega⟩
    · exact ih a

theorem pureCount (d : Red x y) (e : Trap28.Target) :
    ∃ j, @Rounds Empty e (List.replicate j true) x y := by
  letI := e
  induction d with
  | refl => exact ⟨0,.done⟩
  | step a _ ih =>
    obtain ⟨j,s⟩ := ih
    refine ⟨j+1,?_⟩
    rw [List.replicate_succ]
    exact .more (paid a) s

theorem toll (a : Beta m t) (d : Beta n t)
    (g : @Gate Empty (protect F t) f (W F m) (W F n)) : f = some true := by
  rcases g with h|⟨_,q⟩|⟨_,⟨_,e⟩,_⟩
  · exact h
  · exact (q ⟨var,by rw [subId]; exact changed a,by rw [subId]; exact changed d⟩).elim
  · cases e

def Probe (F t : Closed) (h p : Nat) (y : Closed) :=
  ∃ (u : Closed) (i : Word), Beta u t ∧ Fits h p i ∧ @Compare Empty (protect F t) i (X F u) y

theorem peel (fr : Frame F B) (a : Beta m t) (d : Beta n t)
    (v : @Rounds Empty (protect F t) i (W F m ·ₗ W F n) z)
    (r : Red (F ·ₗ y) z) (hfit : Fits (h+1) p i) :
    ∃ z, (z = y ∨ B z) ∧ Probe F t h p z := by
  letI := protect F t
  generalize he : W F m ·ₗ W F n = q at v
  induction v generalizing m n with
  | done =>
    cases he
    exact (fr.stop r).elim
  | @more ℓ k _ _ _ l q ih =>
    cases he
    cases l with
    | app g h =>
      obtain ⟨_,s,rfl⟩ := half g.forget
      obtain ⟨_,w,rfl⟩ := half h.forget
      exact ih (s.sound.symm.trans a) (w.sound.symm.trans d) r hfit.drop rfl
    | root g h b =>
      cases toll a d g
      obtain ⟨m',_,heq⟩ := half (F := F) (t := m) (.lam h.forget)
      obtain ⟨n',w,rfl⟩ := half b.forget
      cases lam.inj heq
      rw [supply] at q
      have right : Compare k (G F (W F n') m' ·ₗ X F n') (F ·ₗ y) := ⟨_,q,r⟩
      obtain ⟨z,j,c⟩ := fr.project (right.left ((Meter28.erase (readG _ _ _)).app .refl))
      exact ⟨z,j,n',k,w.sound.symm.trans d,hfit,c⟩

theorem stripLayer (fr : Frame F B) (d : Probe F t (h+1) p (F ·ₗ y)) :
    ∃ z, (z = y ∨ B z) ∧ Probe F t h p z := by
  obtain ⟨_,_,a,b,_,l,r⟩ := d
  exact peel fr a a l r b

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Call.stripLayer

namespace FrontierResearch.Depth28.Call
open T MeterProject
open Trap28.Call (W X G protect half oneBinder changed supply readG fixed coat)
open Trap28.Call.Powers (nest reach)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F t x y z u v w m n : Closed} {c : Stages.Data} {b : Bool}
    {h j p k r s : Nat} {f : Flag} {i : Word} {B : Closed → Prop}

theorem Fits.tick (a : Fits h p i) : Fits h (p+1) i := by
  induction i generalizing h with
  | nil => simp [Fits]
  | cons b i ih =>
    cases b
    · exact ih a
    cases h
    · rw [Fits] at *
      exact ⟨a.1,Nat.le.step a.2⟩
    · exact ih a

theorem Fits.move (a : Fits 0 (p+1) i) : Fits 1 p i := by
  induction i with
  | nil => simp [Fits]
  | cons b i ih =>
    cases b
    · exact ih a
    rw [Fits] at a
    rw [Fits]
    exact (show Last p i from ⟨fun h => a.1 (List.mem_cons.mpr (.inr h)),Nat.le_of_succ_le_succ a.2⟩).fit 0

theorem Probe.lift (a : Probe F t h p y) : Probe F t (h+1) p y := by
  obtain ⟨u,i,b,v,g⟩ := a
  exact ⟨u,i,b,v.extra,g⟩

theorem Probe.raise (a : Probe F t h p y) : Probe F t h (p+1) y := by
  obtain ⟨u,i,b,v,g⟩ := a
  exact ⟨u,i,b,v.tick,g⟩

theorem Probe.shift (a : Probe F t 0 (p+1) y) : Probe F t 1 p y := by
  obtain ⟨u,i,b,v,g⟩ := a
  exact ⟨u,i,b,v.move,g⟩

def Cheap (x y : Closed) := ∀ e : Trap28.Target, @Rounds Empty e [] x y

theorem Probe.forward (a : Probe F t h p x) (q : Cheap x y) : Probe F t h p y := by
  letI := protect F t
  obtain ⟨u,i,b,v,g⟩ := a
  have d : Compare [] x y := ⟨_,q _,.refl⟩
  have r := g.right d
  rw [List.append_nil] at r
  exact ⟨u,i,b,v,r⟩

theorem billed (a : Beta x y) :
    ∃ k, ∀ e : Trap28.Target, @Compare Empty e (List.replicate k true) x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp a
  suffices q : ∀ {x z : Closed}, Red x z →
      ∃ k, ∀ e : Trap28.Target, @Rounds Empty e (List.replicate k true) x z by
    obtain ⟨k,d⟩ := q l
    exact ⟨k,fun e => ⟨_,d e,r⟩⟩
  intro x z u
  induction u with
  | refl => exact ⟨0,fun _ => .done⟩
  | step a _ ih =>
    obtain ⟨j,s⟩ := ih
    refine ⟨j+1,fun e => ?_⟩
    letI := e
    rw [List.replicate_succ]
    exact .more (paid a) (s e)

theorem Probe.transfer (a : Probe F t h p x)
    (q : ∀ e : Trap28.Target, @Compare Empty e (List.replicate k true) x y) :
    Probe F t h (p+k) y := by
  letI := protect F t
  obtain ⟨u,i,b,v,g⟩ := a
  exact ⟨u,_,b,v.pad k,g.right (q _)⟩

theorem Probe.agrees (a : Probe F t h p x) : Beta (X F t) x := by
  letI := protect F t
  obtain ⟨u,i,b,_,g⟩ := a
  exact (Trap28.Call.same b).symm.trans g.sound

theorem Probe.empty (fr : Frame F B) (a : Probe F t 0 0 (F ·ₗ x)) : False := by
  obtain ⟨u,i,b,d,z,g,r⟩ := a
  suffices q : ∀ {u v : Closed} {i : Word}, Beta u t → Beta v t → Fits 0 0 i →
      @Rounds Empty (protect F t) i (W F u ·ₗ W F v) z → False from q b b d g
  clear b d g u i
  intro u v i m n h l
  letI := protect F t
  generalize he : W F u ·ₗ W F v = w at l
  induction l generalizing u v with
  | done =>
    cases he
    exact (fr.stop r).elim
  | @more ℓ k _ _ _ a _ ih =>
    cases he
    cases a with
    | app f right =>
      obtain ⟨_,s,rfl⟩ := half f.forget
      obtain ⟨_,w,rfl⟩ := half right.forget
      exact ih r (s.sound.symm.trans m) (w.sound.symm.trans n) h.drop rfl
    | root g _ _ =>
      cases toll m n g
      simp [Fits,mark,Last] at h

open Stages (entry twice)
def Ramp (c : Stages.Data) (F : Closed) :=
  ∀ j, (∃ x, Cheap (entry c j) (nest F j x)) ∧ (∃ y, Cheap (twice c j) (nest F j y))

def Early (c : Stages.Data) (F t : Closed) (h p : Nat) :=
  ∃ j, j ≤ h+p ∧ (Probe F t h p (entry c j) ∨ Probe F t h p (twice c j))

theorem Early.lift (a : Early c F t h p) : Early c F t (h+1) p := by
  obtain ⟨j,d,q|q⟩ := a
  · exact ⟨j,by omega,.inl q.lift⟩
  exact ⟨j,by omega,.inr q.lift⟩

theorem Early.raise (a : Early c F t h p) : Early c F t h (p+1) := by
  obtain ⟨j,d,q|q⟩ := a
  · exact ⟨j,by omega,.inl q.raise⟩
  exact ⟨j,by omega,.inr q.raise⟩

theorem truncate (fr : Frame F (End c)) (d : Ramp c F) (e : End c y)
    (a : Probe F t h p y) : Early c F t h p := by
  generalize eq : h+p = n
  induction n using Nat.strongRecOn generalizing h p y with
  | ind n ih =>
    have tall : ∀ {j x}, h+p < j → Probe F t h p (nest F j x) → Early c F t h p := by
      intro j x large u
      suffices v : ∀ {h p j x}, h+p ≤ n → h+p < j →
          Probe F t h p (nest F j x) → Early c F t h p from v (by omega) large u
      intro h p j x l lt q
      induction j generalizing h p with
      | zero => omega
      | succ j inner =>
        cases h with
        | succ h =>
          obtain ⟨z,rfl|r,b⟩ := stripLayer fr q
          · exact (inner (by omega) (by omega) b).lift
          exact (ih (h+p) (by omega) r b rfl).lift
        | zero =>
          cases p with
          | zero => exact (q.empty fr).elim
          | succ p =>
            obtain ⟨z,rfl|r,b⟩ := stripLayer fr q.shift
            · exact (inner (by omega) (by omega) b).raise
            exact (ih (0+p) (by omega) r b rfl).raise
    obtain ⟨j,rfl|rfl⟩ := e
    · by_cases s : j ≤ h+p
      · exact ⟨j,s,.inl a⟩
      obtain ⟨x,q⟩ := (d j).1
      exact tall (by omega) (a.forward q)
    by_cases s : j ≤ h+p
    · exact ⟨j,s,.inr a⟩
    obtain ⟨x,q⟩ := (d j).2
    exact tall (by omega) (a.forward q)

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Call.truncate

namespace FrontierResearch.Depth28.Call
open T MeterProject
open Trap28.Call (W X G protect half oneBinder changed supply readG fixed coat)
open Trap28.Call.Powers (nest reach)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F t x y z u v w m n : Closed} {c : Stages.Data} {b : Bool}
    {h j p k r s : Nat} {f : Flag} {i : Word} {B : Closed → Prop}

def Tight (F : Closed) (p : Nat) (y t : Closed) :=
  ∃ (m n : Closed) (i : Word), Beta m t ∧ Beta n t ∧ Last p i ∧
    @Compare Empty (protect F t) i (W F m ·ₗ W F n) y

theorem starting (a : Beta m t) (b : Beta n t) (d : Fits 0 p i)
    (l : @Rounds Empty (protect F t) i (W F m ·ₗ W F n) z) (r : Red y z) :
    Tight F p y t := by
  letI := protect F t
  generalize he : W F m ·ₗ W F n = v at l
  induction l generalizing m n with
  | done =>
    cases he
    exact ⟨_,_,[],a,b,by simp [Last],_,.done,r⟩
  | @more ℓ k _ x _ g q ih =>
    cases he
    by_cases h : ℓ = some true
    · subst ℓ
      exact ⟨_,_,_,a,b,d,_,Steps.more (ℓ := some true) g q,r⟩
    cases g with
    | app f s =>
      obtain ⟨_,v,rfl⟩ := half f.forget
      obtain ⟨_,w,rfl⟩ := half s.forget
      exact ih (v.sound.symm.trans a) (w.sound.symm.trans b) d.drop r rfl
    | root g _ _ => exact (h (toll a b g)).elim

theorem start (a : Probe F t 0 p y) : Tight F p y t := by
  obtain ⟨_,_,d,g,_,l,r⟩ := a
  exact starting d d g l r

theorem fromPulse {v w : T A} [e : Trap28.Target] (q : Trap28.Pulse b v w) :
    Pulse (some b) v w := by
  induction q with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root g _ _ l r =>
    apply Pulse.root _ l r
    rcases g with h|h
    · exact .inl (congrArg some h)
    cases b
    · exact .inr (.inl ⟨rfl,h⟩)
    exact .inl rfl

theorem fromRounds {v w : T A} [e : Trap28.Target] (q : Trap28.Rounds h v w) :
    ∃ i, Fits h 0 i ∧ Rounds i v w := by
  induction q with
  | done => exact ⟨[],by simp [Fits],.done⟩
  | @more ℓ i _ _ _ a _ ih =>
    obtain ⟨u,b,r⟩ := ih
    refine ⟨ℓ::u,?_,.more (ℓ := some ℓ) (fromPulse a) r⟩
    cases ℓ <;> exact b

theorem toProbe (a : reach F t h y) : Probe F t h 0 y := by
  letI := protect F t
  obtain ⟨u,b,v,l,r⟩ := a
  obtain ⟨i,q,g⟩ := fromRounds l
  exact ⟨u,i,b,q,v,g,r⟩

open Trap28.Call (segment memSegment)
def Few (P : Closed → Prop) : Prop :=
  ∃ l : List Closed, ∀ t, P t → ∃ z ∈ l, Beta t z

variable {P Q : Closed → Prop}
theorem Few.mono (a : Few P) (d : ∀ t, Q t → P t) : Few Q := by
  obtain ⟨l,u⟩ := a
  exact ⟨l,fun _ e => u _ (d _ e)⟩

theorem Few.union (a : Few P) (b : Few Q) : Few (fun t => P t ∨ Q t) := by
  obtain ⟨l,u⟩ := a
  obtain ⟨r,v⟩ := b
  refine ⟨l++r,?_⟩
  rintro t (h|h)
  · obtain ⟨x,g,d⟩ := u t h
    exact ⟨x,List.mem_append.mpr (.inl g),d⟩
  obtain ⟨x,g,d⟩ := v t h
  exact ⟨x,List.mem_append.mpr (.inr g),d⟩

theorem Few.batch (l : List Closed) (R : Closed → Closed → Prop) (a : ∀ y, Few (R y)) :
    Few (fun t => ∃ y ∈ l, R y t) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons y l ih =>
    apply ((a y).union ih).mono
    rintro t ⟨x,h,q⟩
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl q
    exact .inr ⟨x,e,q⟩

def Broad (F : Closed) (h : Nat) :=
  ∀ p y, Few (fun t => Probe F t h p y)

theorem endpoints (fr : Frame F (End c)) (d : Ramp c F) (e : Broad F h) (p : Nat) :
    Few (fun t => ∃ y, End c y ∧ Probe F t h p y) := by
  apply (Few.batch (segment c (h+p+1)) (fun y t => Probe F t h p y) (e p)).mono
  rintro t ⟨y,a,b⟩
  obtain ⟨j,l,u|u⟩ := truncate fr d a b
  · exact ⟨_,(memSegment _ _ _).mpr ⟨j,by omega,.inl rfl⟩,u⟩
  exact ⟨_,(memSegment _ _ _).mpr ⟨j,by omega,.inr rfl⟩,u⟩

def Bottom (F : Closed) := ∀ p y, Few (Tight F p y)

theorem general (fr : Frame F (End c)) (d : Ramp c F) (g : Bottom F) (h : Nat) :
    Broad F h := by
  induction h with
  | zero =>
    intro p y
    exact (g p y).mono fun _ e => start e
  | succ h ih =>
    intro p y
    by_cases f : Fixed F y
    · obtain ⟨k,w⟩ := billed f.symm
      apply ((ih (p+k) y).union (endpoints fr d ih (p+k))).mono
      intro t q
      obtain ⟨z,rfl|a,b⟩ := stripLayer fr (q.transfer w)
      · exact .inl b
      exact .inr ⟨z,a,b⟩
    refine ⟨[],fun t q => ?_⟩
    exact (f (Payload.fixedOfBeta (fixed F t) q.agrees)).elim

theorem sparse (fr : Frame F (End c)) (d : Ramp c F) (g : Bottom F) (h : Nat) :
    Few (fun t => ∃ y, End c y ∧ reach F t h y) ∧
    (∀ y, Few (fun t => reach F t h y)) := by
  have b := general fr d g h
  exact ⟨(endpoints fr d b 0).mono (by
    rintro t ⟨y,e,q⟩
    exact ⟨y,e,toProbe q⟩),fun y => (b 0 y).mono (fun _ q => toProbe q)⟩

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Call.sparse

namespace FrontierResearch.Depth28.Delivery
open T Meter28.Deliver Meter28.Exact Stages Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C : Type} {m n p q : T A}

theorem avoidD {x : Closed} (w : Beta x Stages.D) : Red x Stages.D := by
  obtain ⟨_,u,r⟩ := churchRosser.mp w
  cases Rigid.eq (normalRigid (by rfl : normal (Stages.D : Closed) = true)) r
  exact u

theorem boxOK (x : T A) : Safe (box x) := ⟨⟨_,rfl⟩,.inl ⟨x,.refl⟩⟩

theorem piOK : Safe (pi : T A) := ⟨⟨_,rfl⟩,.inr (.inl .refl)⟩

theorem numNormal (i : Nat) : normal (tr (sc i)) = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sc]
    simp only [tr,normal,nBox,← rTr,BohmSeed.normalRen,ih]
    rfl

theorem numOK (i : Nat) : Safe (tr (sc i)) := by
  refine ⟨?_,.inr (.inr ⟨i,var,?_⟩)⟩
  · cases i <;> exact ⟨_,rfl⟩
  rw [subId]
  exact .refl

theorem sealed (x : Closed) (r : Seal x) : ¬ Beta x Stages.D := by
  intro e
  rcases r with ⟨z,u⟩|u|⟨j,a,u⟩
  · obtain ⟨_,l,h⟩ := Shorten.binder (avoidD (u.symm.trans e))
    cases lam.inj l
    obtain ⟨_,l,v⟩ := Shorten.binder h
    cases lam.inj l
    obtain ⟨u,_,d⟩ := Recurrence.unrename _ v
    cases u with
    | var => cases d
    | lam => cases d
    | app a _ => cases a <;> cases d
  · cases Rigid.eq (normalRigid (by rfl : normal (pi : Closed) = true)) (avoidD (u.symm.trans e))
  rw [Trap28.Call.onClosed] at u
  have b := Rigid.eq (normalRigid (numNormal j)) (avoidD (u.symm.trans e))
  cases j <;> cases b

theorem neverD (r : Safe n) (a : A → Closed) : ¬ Beta (sub a n) Stages.D :=
  sealed _ (r.2.subst a)

variable [e : Trap28.Target]

def Zero (m n : T A) := Rounds [] m n

theorem Zero.refl (m : T A) : Zero m m := Steps.done

theorem Zero.trans (u : Zero m n) (v : Zero n p) : Zero m p :=
  append (i := []) (j := []) u v

theorem Zero.app (u : Zero m n) (v : Zero p q) : Zero (m ·ₗ p) (n ·ₗ q) :=
  Zero.trans (map (fun x => x ·ₗ p) (fun u => .app u (.refl _)) u)
    (map (fun y => n ·ₗ y) (fun v => .app (.refl _) v) v)

theorem Zero.lam {a b : T (Option A)} (u : Zero a b) : Zero (lam a) (lam b) :=
  map T.lam (fun u => .lam u) u

theorem Zero.rename (u : Zero m n) (r : A → B) : Zero (ren r m) (ren r n) :=
  map (ren r) (fun u => u.rename r) u

theorem Zero.root (a : T (Option A)) (h : Safe n) :
    Zero (T.lam a ·ₗ n) (sub (plug n) a) :=
  Steps.more (ℓ := none) (i := []) (Pulse.root (.inr (.inr ⟨rfl,h⟩)) (.refl _) (.refl _)) .done

theorem Zero.boxed (a : T (Option A)) (x : T A) :
    Zero (T.lam a ·ₗ box x) (sub (plug (box x)) a) :=
  Zero.root _ (boxOK x)

theorem Zero.boxes (u : Zero m n) : Zero (box m) (box n) :=
  .lam (.lam ((u.rename some).rename some))

theorem openBox (x : T A) : Zero (un (box x)) x := by
  have g : Zero (box x ·ₗ pi) (lam (ren some x)) := by
    refine (Zero.root _ piOK).trans ?_
    simp only [sub,subRen,up,plug]
    rw [← renSub,subId]
    exact .refl _
  refine (g.app (.refl _)).trans ((Zero.root _ piOK).trans ?_)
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
    refine (Zero.app (Zero.lam u) v.boxes).trans ((Zero.boxed _ _).trans ?_)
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
  refine ((Zero.boxed _ _).app (.refl _)).trans ?_
  rw [sub]
  refine (Zero.boxed _ _).trans ?_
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
  refine (Zero.boxed _ _).trans ?_
  apply Zero.lam
  change Zero (un (ren some (box (lam (sub (up s) b)))) ·ₗ box (var none)) _
  rw [rBox]
  refine ((openBox _).app (.refl _)).trans ?_
  rw [ren]
  refine (Zero.boxed _ _).trans ?_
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
    simp only [Meter28.Deliver.pack,tr,sub,sBox,ren]
    refine (((show Zero (sub s (un (var a))) ar from ?_).app
      (l e a b r s u v w).boxes).app (g e a b r s u v w).boxes).trans (arUse _ _)
    change Zero (un (s a)) ar
    rw [u]
    exact openBox _
  | lam m l =>
    simp only [Meter28.Deliver.pack,tr,sub,sBox,ren]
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

variable {J x y : Closed} {i : Nat} {s : Nat → Nat}
theorem advance (h : Zero x (tr (sc i))) :
    Zero (incr ·ₗ x) (tr (sc (i+1))) := by
  have g : Red (inc ·ₗ sc i) (sc (i+1)) := .step (.root (.refl _) (.refl _)) .refl
  refine ((Zero.refl incr).app h).trans ?_
  have o : Zero (incr ·ₗ tr (sc i)) (tr (inc ·ₗ sc i)) := by
    change Zero _ (tr inc ·ₗ box (tr (sc i)))
    refine (Zero.root _ (numOK i)).trans ?_
    simp only [sub,cancel,sBox,plug]
    exact .refl _
  exact o.trans (run g)

theorem twiceNext (h : Zero x (tr (sc i))) :
    Zero (Meter28.Deliver.next ·ₗ x) (tr (sc (i+2))) := by
  refine ((Zero.refl Meter28.Deliver.next).app h).trans ?_
  have o : Zero (Meter28.Deliver.next ·ₗ tr (sc i)) (incr ·ₗ (incr ·ₗ tr (sc i))) := by
    refine (Zero.root _ (numOK i)).trans ?_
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
    refine (Zero.root _ (numOK i)).trans ?_
    simp only [sub,cancel,sBox,plug]
    exact .refl _
  exact o.trans ((((run g).app (.refl _)).app (.refl _)).trans (read y))

theorem left (u : Red (J ·ₗ sc (2*i)) (encode y)) : Zero (entry (actual J) i) y :=
  perform (literal i J) u

theorem right (u : Red (J ·ₗ sc (2*i+1)) (encode y)) : Zero (twice (actual J) i) y :=
  perform (advance (literal i J)) u
end FrontierResearch.Depth28.Delivery
#print axioms FrontierResearch.Depth28.Delivery.left
#print axioms FrontierResearch.Depth28.Delivery.right

namespace FrontierResearch.Depth28.Call
open T MeterProject
open Trap28.Call (W X G protect half oneBinder changed supply readG fixed coat)
open Trap28.Call.Powers (nest reach)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F t x y z u v w m n : Closed} {c : Stages.Data} {b : Bool}
    {h j p k r s : Nat} {f : Flag} {i : Word} {B : Closed → Prop}

open Histories Stages Factor
open OpenLabels.Wait (Zero)
open Trap28.Call (Typical Sat room)
open Trap28.Call.Powers (samePoint)
open Meter28.Deliver (actual job sc encode applyText installAt)
open FrontierResearch.Data FrontierResearch.Data.D
open Trap28.Call.Mark (Chosen onPair operator menu)

theorem frame (a : Chosen c F) : Frame F (End c) := by
  rcases a with rfl|rfl
  · exact plain c
  · exact rigid c

theorem Cheap.red (a : Cheap x y) : Red x y := @erase _ _ _ ⟨I⟩ [] (a ⟨I⟩)

structure Rows (c : Stages.Data) (F : Closed) (v : Nat → Closed) : Prop where
  valid : ∀ i, Fixed F (v i)
  left : ∀ i, Cheap (entry c i) (nest F i (v i))
  right : ∀ i, Cheap (twice c i) (nest F i (point F))
  all : ∀ x, Fixed F x → ∃ i, v i = x
  initial : v 0 = X F I

variable {a : Nat → Closed}

theorem Rows.ramp (u : Rows c F a) : Ramp c F :=
  fun i => ⟨⟨_,u.left i⟩,⟨_,u.right i⟩⟩

theorem Rows.pair (u : Rows c F a) (i : Nat) :
    Beta (entry c i) (a i) ∧ Beta (twice c i) (point F) :=
  ⟨(u.left i).red.sound.trans (samePoint i (u.valid i)),
    (u.right i).red.sound.trans (samePoint i (pointFixed F))⟩

theorem Rows.raw (u : Rows c F a) (e : End c x) : Fixed F x := by
  obtain ⟨i,rfl|rfl⟩ := e
  · exact Payload.fixedOfBeta (u.valid i) (u.pair i).1.symm
  exact Payload.fixedOfBeta (pointFixed F) (u.pair i).2.symm

theorem Rows.collapse (s : Chosen c F) (u : Rows c F a) : Unique F := by
  refine ⟨point F, pointFixed F,?_⟩
  intro x f
  obtain ⟨i,rfl⟩ := u.all x f
  exact f.symm.trans ((Beta.app .refl (u.pair i).1.symm).trans ((onPair c F s i).trans
    ((Beta.app .refl (u.pair i).2).trans (pointFixed F))))

theorem Rows.injective (s : Chosen c F) (u : Rows c F a) :
    ∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y := by
  obtain ⟨_,_,v⟩ := u.collapse s
  have g : ∀ i, Beta (entry c i) (twice c i) := fun i =>
    (v _ (u.raw ⟨i,.inl rfl⟩)).trans (v _ (u.raw ⟨i,.inr rfl⟩)).symm
  have w := (Links.injectiveIff c).mpr g
  rcases s with rfl|rfl
  · exact w
  intro x y e
  have q : Beta (omegaTerm ·ₗ (classifier c ·ₗ x)) (omegaTerm ·ₗ (classifier c ·ₗ y)) :=
    Trap28.Call.coatStep.sound.symm.trans (e.trans Trap28.Call.coatStep.sound)
  have z : Zero omegaTerm := by
    intro v h
    cases omegaControl.2.1 _ h
  exact w _ _ (ZeroReturn.Sequence.cancelBoth z z q).2

def Below (F : Closed) (c : Stages.Data) (h : Nat) (t : Closed) :=
  ∃ y, End c y ∧ reach F t h y

theorem Rows.inhabited (u : Rows c F a) (h : Nat) : Below F c h I := by
  letI := protect F I
  have r := (u.left 0).red
  rw [u.initial,nest] at r
  have v : Trap28.Rounds 0 (X F I) (X F I) := .done
  exact ⟨_,⟨0,.inl rfl⟩,I,.refl,_,Trap28.pad v (Nat.zero_le _),r⟩

theorem Rows.reached (u : Rows c F a) (t : Closed) : ∃ h, Below F c h t := by
  letI := protect F t
  obtain ⟨j,e⟩ := u.all _ (fixed F t)
  have g := (u.left j).red
  rw [e] at g
  exact ⟨j,_,⟨j,.inl rfl⟩,t,.refl,_,Trap28.Call.Powers.clocks _ _ _,g⟩

theorem Rows.every (s : Chosen c F) (u : Rows c F a) (t : Closed) (f : Fixed F x) :
    ∃ h, reach F t h x := by
  letI := protect F t
  obtain ⟨_,_,q⟩ := u.collapse s
  have b := (q _ (fixed F t)).trans (q _ f).symm
  obtain ⟨h,d⟩ := Trap28.compareIff.mp b
  exact ⟨h,t,.refl,d⟩

variable {P : Closed → Prop}

theorem Few.away (s : Few P) : Typical (fun t => ¬ P t) := by
  obtain ⟨l,h⟩ := s
  have k (z : Closed) : Typical (fun t => ¬ Beta t z) := by
    have e : Histories.Search (fun t => Beta t z) := by
      exact ⟨fun t d => comparison.verify (Data.D.p (Data.D.p t (syntaxOf z)) d),
          comparison.build.after (.pair (.pair (.left .input) (.fixed _)) (.right .input)),
          fun _ => comparison.correct _ _⟩
    have b : Sat (fun t => Beta t z) := fun r d => r.symm.trans d
    by_cases q : Beta (witness 0) z
    · exact Typical.negative e b (t := witness 1)
        (fun v => Nat.zero_ne_one (witnessDistinct _ _ (q.trans v.symm)))
    exact Typical.negative e b q
  refine (Typical.finiteList (R := fun z t => ¬ Beta t z) l (fun z _ => k z)).mono ?_
  intro t u w
  obtain ⟨z,r,b⟩ := h t w
  exact u _ r b
theorem expensive (s : Few P) :
    ∃ g : Closed, Zero g ∧ (∀ x y : Closed, Beta (g ·ₗ x) (g ·ₗ y) ↔ Beta x y) ∧
      ∀ x : Closed, ¬ P (g ·ₗ x) := by
  obtain ⟨g,z,v⟩ := s.away.find
  exact ⟨g,z,fun _ _ => ⟨fun e => (ZeroReturn.Sequence.cancelBoth z z e).2,
    fun e => .app .refl e⟩,v⟩

def Listable (L : Nat → Closed × Data.D) :=
  ∀ x d, ∃ i, L i = (x,d)

def line (L : Nat → Closed × Data.D) (F : Closed) : Nat → Closed
  | 0 => X F I
  | i+1 =>
    let q := L i
    if comparison.verify (Data.D.p (Data.D.p (syntaxOf (F ·ₗ q.1)) (syntaxOf q.1)) q.2) = Data.D.z
    then q.1 else point F

structure Program (code : Closed → Nat) (b : Bool) (K : Closed)
    (L : Nat → Closed × Data.D) : Prop where
  even : ∀ x i, let F := operator b (installAt code x)
                Red (K ·ₗ sc (code x) ·ₗ sc (2*i)) (encode (nest F i (line L F i)))
  odd : ∀ x i, let F := operator b (installAt code x)
               Red (K ·ₗ sc (code x) ·ₗ sc (2*i+1)) (encode (nest F i (point F)))

variable {L : Nat → Closed × Data.D} {code : Closed → Nat} {K : Closed}

theorem install (e : Listable L) (w : Program code b K L) :
    let c := installAt code K
    let F := operator b c
    Rows c F (line L F) := by
  let F := operator b (installAt code K)
  refine ⟨?_,fun i a => @Delivery.left a _ _ _ (w.even K i),
    fun i a => @Delivery.right a _ _ _ (w.odd K i),?_,rfl⟩
  · rintro (_|i)
    · exact fixed _ _
    simp only [line]
    split
    · next q => exact (comparison.correct _ _).mpr ⟨_,q⟩
    exact pointFixed _
  intro x f
  obtain ⟨v,h⟩ := (comparison.correct _ _).mp f
  obtain ⟨i,q⟩ := e x v
  exact ⟨i+1,by simp only [line,q,h,if_true]⟩

theorem compiler (e : Listable L) (w : Program code b K L) :
    let c := installAt code K
    let F := operator b c
    Unique F ∧ (∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y) ∧
      (∀ y, End c y → Fixed F y) ∧ (∀ t, ∃ h, Below F c h t) ∧
      (∀ t y, Fixed F y → ∃ h, reach F t h y) ∧
      (Bottom F → ∀ h, Below F c h I ∧ Few (Below F c h) ∧
        (∀ y, Few (fun t => reach F t h y))) := by
  have u := install e w
  have s := (menu b (installAt code K)).1
  exact ⟨u.collapse s,u.injective s,fun _ => u.raw,u.reached,fun t _ => u.every s t,
    fun g h => ⟨u.inhabited h,sparse (frame s) u.ramp g h⟩⟩

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Call.expensive
#print axioms FrontierResearch.Depth28.Call.compiler

namespace FrontierResearch.Depth28.Call
open T MeterProject
open Trap28.Call (W X G protect half oneBinder changed supply readG fixed coat)
open Trap28.Call.Powers (nest reach)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F t x y z u v w m n : Closed} {c : Stages.Data} {b : Bool}
    {h j p k r s : Nat} {f : Flag} {i : Word} {B : Closed → Prop}

open Histories Stages Factor
open OpenLabels.Wait (Zero)
open Trap28.Call (Typical Sat room)
variable {P : Closed → Prop} {g : Closed}

theorem reset {v w : T A} (d : Beta t u) (l : @Trap28.Pulse (protect F t) b A v w) :
    @Trap28.Pulse (protect F u) b A v w := by
  letI := protect F u
  induction l with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root a _ _ l r =>
    letI := protect F u
    apply Trap28.Pulse.root _ l r
    rcases a with h|h
    · exact .inl h
    refine .inr ?_
    rintro ⟨σ,c,e⟩
    exact h ⟨σ,c.trans (changed d.symm),e.trans (changed d.symm)⟩

theorem restart (d : Beta t u) {v w : T A} (l : @Trap28.Rounds A (protect F t) h v w) :
    @Trap28.Rounds A (protect F u) h v w := by
  induction l with
  | done => exact .done
  | more a _ ih => exact .more (reset d a) ih

theorem sameFee (d : Beta t u) (a : reach F t h y) : reach F u h y := by
  obtain ⟨m,e,z,l,r⟩ := a
  exact ⟨_,e.trans d,z,restart d l,r⟩

theorem wider (a : reach F t h y) (d : h ≤ p) : reach F t p y := by
  letI := protect F t
  obtain ⟨m,e,z,l,r⟩ := a
  exact ⟨_,e,z,Trap28.pad l d,r⟩

theorem absolute (a : Below F c h t) : Below F c (h+k) t := by
  obtain ⟨v,u,d⟩ := a
  exact ⟨_,u,wider d (by omega)⟩

theorem Few.single (x : Closed) (r : Zero g) :
    Few (fun t => Beta (g ·ₗ t) x) := by
  by_cases a : ∃ t, Beta (g ·ₗ t) x
  · obtain ⟨u,b⟩ := a
    exact ⟨[u],fun _ w => ⟨_,List.mem_cons_self,
      (ZeroReturn.Sequence.cancelBoth r r (w.trans b.symm)).2⟩⟩
  exact ⟨[],fun t w => (a ⟨t,w⟩).elim⟩

theorem Few.pull (p : Few P) (r : Zero g) : Few (fun t => P (g ·ₗ t)) := by
  obtain ⟨l,f⟩ := p
  apply (Few.batch l (fun x t => Beta (g ·ₗ t) x) (fun x => Few.single x r)).mono
  exact fun _ e => f _ e

theorem Few.blocks (p : Few P) (a : Sat P) (d : P t) :
    ¬ Histories.Search (fun v => ¬ P v) := by
  intro b
  have n : Sat (fun v => ¬ P v) := fun r u h => u (a r.symm h)
  obtain ⟨g,z,s⟩ := room b n (t := t) (fun l => l d)
  obtain ⟨q,_,_,w⟩ := expensive (p.pull z)
  exact s _ (w I)

theorem noChoice (a : Few (Below F c h)) (d : Below F c h I) :
    ¬ Histories.Search (fun t => ¬ Below F c h t) := by
  refine a.blocks ?_ d
  rintro t u k ⟨y,e,g⟩
  exact ⟨_,e,sameFee k g⟩

/-- A partial table of programs is supplied by its call relation. Each successful call has
    the indicated result as a closed beta value. The receipt bound is chosen uniformly
    in the program, before quantifying over *any* of its possible results. -/
theorem avoidsCalls (a : ∀ t, ∃ h, Below F c h t) (prog : Nat → Closed)
    (R : Nat → Closed → Prop) (s : ∀ e v, R e v → Beta (prog e) v) :
    ∀ e, ∃ h, Below F c h (prog e) ∧ ∀ v, R e v → Below F c h v := by
  intro e
  obtain ⟨h,u⟩ := a (prog e)
  refine ⟨h,u,?_⟩
  obtain ⟨_,i,r⟩ := u
  exact fun _ d => ⟨_,i,sameFee (s e _ d) r⟩

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Call.noChoice
#print axioms FrontierResearch.Depth28.Call.avoidsCalls

namespace FrontierResearch.Depth28.Barrier
open T WeakHead Stages
open Directed.Budget (Rounds)
open Depth28.Call (Few)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {m n x y z u v w : T A} {t : Closed} {i j : Nat}
    {R S U : Closed → T A → Prop}

def FiniteIn (R : Closed → T A → Prop) : Prop :=
  ∀ y, Few fun t => ∃ z, R t z ∧ Red y z
def AtStop (R : Closed → T A → Prop) : Prop :=
  ∀ y, Few fun t => ∃ z, R t z ∧ Below y z

def Inert (m : T A) := ∀ {b}, Red m (lam b) → False

def Tall : Nat → T A → Prop
  | 0, _ => True
  | _+1, var _ => False
  | _+1, lam _ => False
  | i+1, app l r => Inert l ∧ Tall i r

def Long (i : Nat) (m : T A) := ∃ l r, m = app l r ∧ Tall i r

theorem Inert.before (h : Inert n) (p : Red m n) : Inert m := by
  intro b g
  obtain ⟨_,u,v⟩ := churchRosser.mp (p.sound.symm.trans g.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder v
  exact h u

theorem inert (r : Red (app m n) z) (a : Inert m) :
    ∃ u v, z = app u v ∧ Red m u ∧ Red n v := by
  obtain ⟨i,p⟩ := Directed.Budget.count r
  obtain ⟨u,v,e,b,c⟩ := Directed.Budget.inertApp p (fun h => a h)
  exact ⟨_,_,e,Directed.Budget.erase b,Directed.Budget.erase c⟩

theorem Tall.forward (a : Tall i m) (r : Red m n) : Tall i n := by
  induction i generalizing m n with
  | zero => trivial
  | succ i ih =>
    cases m with
    | var => cases a
    | lam => cases a
    | app f t =>
      rw [Tall] at a
      obtain ⟨_,_,rfl,l,u⟩ := inert r a.1
      exact ⟨fun h => a.1 (l.trans h),ih a.2 u⟩

theorem transport (p : Directed.Budget.Rounds i x y) (a : Path y z) :
    ∃ t, Path x t ∧ Directed.Budget.Rounds i t z := by
  induction p with
  | done => exact ⟨_,a,.done⟩
  | more g _ ih =>
    obtain ⟨_,b,d⟩ := ih a
    obtain ⟨_,p,q⟩ := WeakHead.split g
    obtain ⟨_,s,v⟩ := q.postpone b
    exact ⟨_,p.trans s,.more v.par d⟩

def Growth (R : Closed → T A → Prop) :=
  ∀ t m, R t m → ∀ i, ∃ n, Path m n ∧ ∀ z, Red n z → Long i z

def Ceiling (R : Closed → T A → Prop) :=
  ∀ p, ∃ i, ∀ t m, R t m → ∀ z, Directed.Budget.Rounds p m z → ∃ w, Red z w ∧ ¬ Long i w

theorem cutoff (top : Growth R) (low : Ceiling R) (y : T A) :
    ∃ v, Path y v ∧ ∀ t m, R t m → ¬ Red v m := by
  by_cases a : ∃ t m, R t m ∧ Red y m
  · obtain ⟨t,m,g,d⟩ := a
    obtain ⟨p,h⟩ := Directed.Budget.count d
    obtain ⟨k,b⟩ := low p
    obtain ⟨_,q,e⟩ := top t m g k
    obtain ⟨v,u,r⟩ := transport h q
    refine ⟨v,u,?_⟩
    intro w z f l
    obtain ⟨_,c,x⟩ := Directed.Budget.rectangle r l
    obtain ⟨_,u,v⟩ := b w z f _ c
    exact v (e _ (x.trans u))
  exact ⟨y,.refl,fun t m g d => a ⟨t,m,g,d⟩⟩

theorem bounded (top : Growth R) (low : Ceiling R) (s : AtStop R) : FiniteIn R := by
  intro y
  obtain ⟨_,p,q⟩ := cutoff top low y
  induction p with
  | refl => exact ⟨[],by rintro t ⟨z,a,b⟩;exact (q t z a b).elim⟩
  | @step y z w a _ ih =>
    apply ((s y).union (ih q)).mono
    rintro t ⟨x,g,r⟩
    rcases Shorten.expose a r with d|d
    · exact .inl ⟨_,g,d⟩
    exact .inr ⟨_,g,d⟩



theorem firstPermanent (a : Red y (x ·ₗ z)) (b : Inert x) :
    ∃ u v, ∀ f g, Red y (f ·ₗ g) → Inert f → Red u f ∧ Red v g := by
  obtain ⟨_,p,q⟩ := WeakHead.factor a
  clear a
  induction p with
  | refl =>
    cases q with | app h g =>
      rename_i u v
      refine ⟨u,v,?_⟩
      intro f g d _
      obtain ⟨_,_,e,l,r⟩ := inert d (b.before h.red)
      cases e
      exact ⟨l,r⟩
  | @step y z w h _ ih =>
    by_cases c : ∃ l r, y = l ·ₗ r ∧ Inert l
    · obtain ⟨l,r,rfl,u⟩ := c
      refine ⟨l,r,?_⟩
      intro f g d _
      obtain ⟨_,_,e,a,b⟩ := inert d u
      cases e
      exact ⟨a,b⟩
    obtain ⟨l,r,b⟩ := ih q
    refine ⟨l,r,?_⟩
    intro f g a u
    rcases Shorten.expose h a with e|e
    · cases e with | app s _ => exact (c ⟨_,_,rfl,u.before s.red⟩).elim
    exact b _ _ e u

theorem singlePermanent (a : FiniteIn S) (b : FiniteIn U)
    (d : ∀ t m, R t m → ∃ f g, m = f ·ₗ g ∧ Inert f ∧ (S t f ∨ U t g)) :
    FiniteIn R := by
  intro y
  by_cases e : ∃ f g, Red y (f ·ₗ g) ∧ Inert f
  · obtain ⟨f,g,q,r⟩ := e
    obtain ⟨l,m,h⟩ := firstPermanent q r
    apply ((a l).union (b m)).mono
    rintro t ⟨z,k,w⟩
    obtain ⟨u,v,rfl,s,p⟩ := d t z k
    obtain ⟨i,j⟩ := h u v w s
    rcases p with p|p
    · exact .inl ⟨_,p,i⟩
    exact .inr ⟨_,p,j⟩
  refine ⟨[],?_⟩
  rintro t ⟨z,k,w⟩
  obtain ⟨u,v,rfl,s,_⟩ := d t z k
  exact (e ⟨_,_,w,s⟩).elim

theorem twoSlots (a : FiniteIn S) (b : FiniteIn U)
    (d : ∀ t m, R t m → ∃ l f g, m = l ·ₗ f ·ₗ g ∧ (S t f ∨ U t g)) :
    AtStop R := by
  intro y
  cases y with
  | var | lam =>
    refine ⟨[],?_⟩
    rintro t ⟨z,k,w⟩
    obtain ⟨_,_,_,rfl,_⟩ := d t z k
    cases w
  | app l g =>
    cases l with
    | var | lam =>
      refine ⟨[],?_⟩
      rintro t ⟨z,k,w⟩
      obtain ⟨_,_,_,rfl,_⟩ := d t z k
      cases w with | app u _ => cases u
    | app l f =>
      apply ((a f).union (b g)).mono
      rintro t ⟨z,k,w⟩
      obtain ⟨_,_,_,rfl,e⟩ := d t z k
      cases w with | app u v =>
        cases u with | app _ x =>
          rcases e with e|e
          · exact .inl ⟨_,e,x⟩
          exact .inr ⟨_,e,v⟩

end FrontierResearch.Depth28.Barrier
#print axioms FrontierResearch.Depth28.Barrier.bounded
#print axioms FrontierResearch.Depth28.Barrier.singlePermanent
#print axioms FrontierResearch.Depth28.Barrier.twoSlots


namespace FrontierResearch.Depth28.Barrier
open T WeakHead Stages Factor
open Depth28.Call (Few Tight Last)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {t x y z u v F : Closed} {i j p : Nat}
    {R S U : Closed → Body → Prop}

inductive Pattern (L : Closed → Body → Prop) : (Closed → Body → Prop) → Prop where
  | payload : Pattern L L
  | empty : Pattern L (fun _ _ => False)
  | cell {R S U : Closed → Body → Prop} : Pattern L S → Pattern L U →
      (∀ t m, R t m → ∃ f g, m = f ·ₗ g ∧ Inert f ∧ (S t f ∨ U t g)) → Pattern L R
  | front {R S U : Closed → Body → Prop} : Pattern L S → Pattern L U →
      Growth R → Ceiling R →
      (∀ t m, R t m → ∃ l f g, m = l ·ₗ f ·ₗ g ∧ (S t f ∨ U t g)) → Pattern L R

theorem Pattern.finite (s : Pattern S R) (h : FiniteIn S) : FiniteIn R := by
  induction s with
  | payload => exact h
  | empty => exact fun y => ⟨[],by simp⟩
  | cell _ _ c i j => exact singlePermanent i j c
  | front _ _ g l c i j => exact bounded g l (twoSlots i j c)

def Label (F : Closed) (p : Nat) (t : Closed) (m : Body) :=
  ∃ x : Closed, m = Stages.a ·ₗ Stages.w x ∧ Tight F p x t

theorem before (d : Red y z) (q : Tight F p z t) : Tight F p y t := by
  obtain ⟨m,n,i,a,b,l,w,h,r⟩ := q
  exact ⟨m,n,i,a,b,l,w,h,d.trans r⟩

theorem payloads (a : ∀ y, Few (Tight F p y)) : FiniteIn (Label F p) := by
  intro m
  have v : Inert Stages.a := by
    intro b e
    have d : Rigid Stages.a := by intro _ j; cases j; rfl
    cases d.eq e
  by_cases u : ∃ n, Red m (Stages.a ·ₗ n)
  · obtain ⟨n,d⟩ := u
    obtain ⟨_,q,e⟩ := firstPermanent d v
    apply (a (sub (plug I) q)).mono
    rintro t ⟨_,⟨x,rfl,b⟩,g⟩
    have k := (e _ _ g v).2.map (fun h => h.subst (fun x => Par.refl (plug I x)))
    rw [Stages.w,cancel] at k
    exact before k b
  refine ⟨[],?_⟩
  rintro t ⟨_,⟨x,rfl,b⟩,g⟩
  exact (u ⟨_,g⟩).elim

theorem firstBinder {b : Body} (a : Red y (lam b)) :
    ∃ m : Body, ∀ n : Body, Red y (lam n) → Red m n := by
  obtain ⟨_,p,q⟩ := WeakHead.factor a
  clear a
  induction p with
  | refl =>
    cases q with | lam h =>
      rename_i m
      refine ⟨m,fun n d => ?_⟩
      obtain ⟨_,e,g⟩ := Shorten.binder d
      cases lam.inj e
      exact g
  | step h _ ih =>
    obtain ⟨m,b⟩ := ih q
    refine ⟨m,fun n d => ?_⟩
    rcases Shorten.expose h d with e|e
    · cases e; cases h
    exact b _ e

def Bind (R : Closed → Body → Prop) (t : Closed) (y : Closed) :=
  ∃ x, R t x ∧ y = lam x

theorem bind (d : FiniteIn R) : FiniteIn (Bind R) := by
  intro y
  by_cases e : ∃ b, Red y (lam b)
  · obtain ⟨_,g⟩ := e
    obtain ⟨m,f⟩ := firstBinder g
    apply (d m).mono
    rintro t ⟨_,⟨_,q,rfl⟩,r⟩
    exact ⟨_,q,f _ r⟩
  refine ⟨[],?_⟩
  rintro t ⟨_,⟨_,_,rfl⟩,r⟩
  exact (e ⟨_,r⟩).elim

def Cover (S : Closed → Closed → Prop) (t : Closed) (y : Closed) :=
  ∃ x, S t x ∧ y = omegaTerm ·ₗ x

theorem cover {S : Closed → Closed → Prop} (d : FiniteIn S) : FiniteIn (Cover S) := by
  have a : Inert omegaTerm := by
    intro b g
    cases omegaControl.2.1 _ g
  refine singlePermanent (S := fun _ _ => False) (fun _ => ⟨[],by simp⟩) d ?_
  rintro t _ ⟨x,w,rfl⟩
  exact ⟨_,_,rfl,a,.inr w⟩

end FrontierResearch.Depth28.Barrier
#print axioms FrontierResearch.Depth28.Barrier.Pattern.finite
#print axioms FrontierResearch.Depth28.Barrier.payloads
#print axioms FrontierResearch.Depth28.Barrier.bind
#print axioms FrontierResearch.Depth28.Barrier.cover


namespace FrontierResearch.Depth28.Barrier
open T WeakHead Stages Factor
open Depth28.Call (Few Tight Last)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {t x y z u v F : Closed} {i j p : Nat}
    {R S U : Closed → Body → Prop}

open Trap28.Call (X W G supply half readG protect coat openCoat coatStep)
open Trap28.Call.Mark (Chosen)
open Trap28.Call.Surface (Seen finiteActual)
open Depth28.Call (Bottom toll)
variable {c : Stages.Data} {m n : Closed} {q : Word}

def Complete (c : Stages.Data) (F : Closed) (p : Nat) (R : Closed → Body → Prop) :=
  ∀ (t u : Closed), Beta u t → ∀ i, Last p i → ∀ z,
    @Rounds _ (protect F t) i (item c 0 (X F u)) z → ∃ w, R t w ∧ Red z w

def Exterior (c : Stages.Data) (F : Closed) :=
  ∀ p, ∃ R, Pattern (Label F p) R ∧ Complete c F p R

def After (F : Closed) (p : Nat) (y t : Closed) :=
  ∃ (u : Closed) (i : Word), Beta u t ∧ Last p i ∧
    @Compare Empty (protect F t) i (F ·ₗ X F u) y

theorem decideRoot (a : Beta m t) (b : Beta n t) (d : Last p q)
    (l : @Rounds Empty (protect F t) q (W F m ·ₗ W F n) z) (r : Red y z) :
    Seen F y t ∨ (0 < p ∧ After F (p-1) y t) := by
  letI := protect F t
  generalize he : W F m ·ₗ W F n = v at l
  induction l generalizing m n with
  | done =>
    cases he
    exact .inl ⟨_,_,r,a,b⟩
  | @more ℓ k _ x _ g e ih =>
    cases he
    cases g with
    | app f s =>
      obtain ⟨_,v,rfl⟩ := half f.forget
      obtain ⟨_,w,rfl⟩ := half s.forget
      have j : Last p k := by
        cases ℓ
        · exact d
        rw [mark] at d
        exact ⟨fun h => d.1 (List.mem_cons.mpr (.inr h)),Nat.le_of_succ_le d.2⟩
      exact ih (v.sound.symm.trans a) (w.sound.symm.trans b) j r rfl
    | root g h s =>
      cases toll a b g
      obtain ⟨m',_,heq⟩ := half (F := F) (t := m) (.lam h.forget)
      obtain ⟨n',w,rfl⟩ := half s.forget
      cases lam.inj heq
      rw [supply] at e
      have j : k.length+1 ≤ p := d.2
      have f : Last (p-1) k := ⟨fun h => d.1 (List.mem_cons.mpr (.inr h)),by omega⟩
      have right : Compare k (G F (W F n') m' ·ₗ X F n') y := ⟨_,e,r⟩
      exact .inr ⟨by omega,n',k,w.sound.symm.trans b,f,
        right.left ((Meter28.erase (readG _ _ _)).app .refl)⟩

theorem underLam (d : Complete c F p R) (a : Beta u t) (l : Last p q)
    (r : @Compare Empty (protect F t) q (classifier c ·ₗ X F u) y) :
    ∃ z, Bind R t z ∧ Red y z := by
  letI := protect F t
  obtain ⟨_,g,s⟩ := r.left (show Red _ (Shorten.out (Stages.body c) (X F u)) from Generator.fire)
  rw [outBody] at g
  obtain ⟨_,rfl,i⟩ := binder g
  obtain ⟨w,e,h⟩ := d _ _ a _ l _ i
  exact ⟨_,⟨w,e,rfl⟩,s.trans (h.map (fun v => .lam v))⟩

theorem uncoat (a : Chosen c F) (d : Complete c F p R) (q : FiniteIn R) (y : Closed) :
    Few (After F p y) := by
  rcases a with rfl|rfl
  · apply (bind q y).mono
    rintro t ⟨_,_,a,l,r⟩
    exact underLam d a l r
  apply (cover (bind q) y).mono
  rintro t ⟨_,_,a,l,r⟩
  letI := protect (coat (classifier c)) t
  obtain ⟨_,g,s⟩ := r.left coatStep
  obtain ⟨v,rfl,h⟩ := Depth28.Call.omegaLeft g
  obtain ⟨_,j,k⟩ := underLam d a l ⟨v,h,.refl⟩
  exact ⟨_,⟨_,j,rfl⟩,s.trans (k.map (fun d => .app (.refl _) d))⟩

theorem bottom (a : Chosen c F) (e : Exterior c F) : Bottom F := by
  intro p
  induction p with
  | zero =>
    intro y
    have d : Few (Seen F y) := finiteActual a y
    apply d.mono
    rintro t ⟨_,_,_,s,h,l,_,r,w⟩
    exact (decideRoot s h l r w).resolve_right (fun k => Nat.lt_irrefl _ k.1)
  | succ p ih =>
    intro y
    obtain ⟨R,g,d⟩ := e p
    have v := uncoat a d (g.finite (payloads ih)) y
    have b : Few (Seen F y) := finiteActual a y
    apply (b.union v).mono
    rintro t ⟨_,_,_,s,h,l,_,r,w⟩
    rcases decideRoot s h l r w with u|⟨_,u⟩
    · exact .inl u
    exact .inr u

end FrontierResearch.Depth28.Barrier
#print axioms FrontierResearch.Depth28.Barrier.decideRoot
#print axioms FrontierResearch.Depth28.Barrier.bottom

namespace FrontierResearch.Depth28.Barrier
open T WeakHead Stages
open Directed.Budget (Rounds)
open Depth28.Call (Few)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {m n x y z u v w : T A} {t : Closed} {i j : Nat}
    {R S U : Closed → T A → Prop}

variable {D : T A → Prop} {f l q : T A}

/-- A stage is waiting on its last argument. Its next front pushes a fresh stage. -/
def Loops (D : T A → Prop) : Prop :=
  ∀ f, D f → ∃ b, Path f (lam b) ∧ ∀ r : T A,
    ∃ g m v, D g ∧ D m ∧ sub (plug r) b = g ·ₗ (m ·ₗ v ·ₗ r)

theorem Loops.full (s : Loops D) (a : D f)
    (u : Trace i (f ·ₗ l) q) : ∃ k w, q = k ·ₗ w := by
  induction i using Nat.strongRecOn generalizing f l with
  | ind i ih =>
    obtain ⟨b,p,e⟩ := s f a
    rcases cut p u with ⟨_,rfl,_⟩|⟨j,h,d⟩
    · exact ⟨_,_,rfl⟩
    obtain ⟨g,m,v,k,r,z⟩ := e l
    rw [z] at d
    exact ih j h k d

theorem Loops.inert (s : Loops D) (a : D f) (l : T A) : Inert (f ·ₗ l) := by
  intro b g
  obtain ⟨_,p,q⟩ := WeakHead.factor g
  obtain ⟨_,v⟩ := Stages.count p
  obtain ⟨_,_,rfl⟩ := s.full a v
  cases q

theorem Loops.kept (s : Loops D) (a : D f) (h : Tall j l)
    (u : Trace i (f ·ₗ l) q) : Long j q := by
  induction i using Nat.strongRecOn generalizing f l j with
  | ind i ih =>
    obtain ⟨b,p,e⟩ := s f a
    rcases cut p u with ⟨_,rfl,_⟩|⟨k,d,w⟩
    · exact ⟨_,_,rfl,h⟩
    obtain ⟨g,m,v,c,r,z⟩ := e l
    rw [z] at w
    have e : Tall j (m ·ₗ v ·ₗ l) := by
      have down : ∀ {i} {x : T A}, Tall (i+1) x → Tall i x := by
        intro i x
        induction i generalizing x with
        | zero => intro; trivial
        | succ i ih =>
          intro u
          cases x with
          | var | lam => cases u
          | app x y => exact ⟨u.1,ih u.2⟩
      exact down ⟨s.inert r _,h⟩
    exact ih k d c e w

theorem Loops.persistent (s : Loops D) (a : D f) (h : Tall j l)
    (u : Red (f ·ₗ l) q) : Long j q := by
  obtain ⟨_,p,g⟩ := WeakHead.factor u
  obtain ⟨_,v⟩ := Stages.count p
  obtain ⟨_,_,rfl,d⟩ := s.kept a h v
  cases g with
  | app k r => exact ⟨_,_,rfl,d.forward r⟩

theorem Loops.push (s : Loops D) (a : D f) (l : T A) (i : Nat) :
    ∃ k v, Path (f ·ₗ l) (k ·ₗ v) ∧ D k ∧ Tall i v := by
  induction i with
  | zero => exact ⟨_,_,.refl,a,trivial⟩
  | succ i ih =>
    obtain ⟨g,r,u,d,b⟩ := ih
    obtain ⟨_,q,e⟩ := s g d
    obtain ⟨n,m,v,c,h,w⟩ := e r
    exact ⟨_,_,u.trans ((Stages.left q r).trans (.step (Stages.fire w) .refl)),c,⟨s.inert h _,b⟩⟩

theorem Loops.growth (s : Loops D)
    (h : ∀ t m, R t m → ∃ f l, m = f ·ₗ l ∧ D f) : Growth R := by
  intro t m e i
  obtain ⟨f,l,rfl,a⟩ := h t m e
  obtain ⟨_,_,p,d,b⟩ := s.push a l i
  exact ⟨_,p,fun _ u => s.persistent d b u⟩

end FrontierResearch.Depth28.Barrier
#print axioms FrontierResearch.Depth28.Barrier.Loops.growth

namespace FrontierResearch.Depth28.Call
open T MeterProject
open Trap28.Call (W X G protect half oneBinder changed supply readG fixed coat)
open Trap28.Call.Powers (nest reach)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F t x y z u v w m n : Closed} {c : Stages.Data} {b : Bool}
    {h j p k r s : Nat} {f : Flag} {i : Word} {B : Closed → Prop}

open Histories Stages Factor
open OpenLabels.Wait (Zero)
open Trap28.Call (easy)
open Trap28.Call.Mark (operator Chosen menu)
open Meter28.Deliver (installAt)
open Depth28.Barrier (Exterior bottom)
variable {L : Nat → Closed × Data.D} {code : Closed → Nat} {K : Closed}

/-- Any easy target uses at least one additional paid round over an actual raw hit. -/
theorem priority (a : Chosen c F) (e : easy F t y) (d : reach F t h y) :
    ∃ j, j < h ∧ Below F c j t := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    obtain ⟨j,z,b,rfl|v,q⟩ := Trap28.Call.Powers.one (Trap28.Call.Powers.frame a)
      (Trap28.Call.Powers.advance d e)
    · obtain ⟨k,g,u⟩ := ih j b q
      exact ⟨k,Nat.lt_trans g b,u⟩
    exact ⟨j,b,_,v,q⟩

theorem noneEasy (a : Chosen c F) (e : ¬ Below F c h t) :
    ∀ x, easy F t x → ¬ reach F t (h+1) x := by
  intro x g r
  obtain ⟨j,v,_,d,u⟩ := priority a g r
  exact e ⟨_,d,wider u (by omega)⟩

def Spectrum (c : Stages.Data) (F : Closed) :=
  Unique F ∧ (∀ x y, Beta (F ·ₗ x) (F ·ₗ y) → Beta x y) ∧
  (∀ y, End c y → Fixed F y) ∧ (∀ t, ∃ h, Below F c h t) ∧
  (∀ t y, Fixed F y → ∃ h, reach F t h y) ∧
  ∀ h, Below F c h I ∧ Few (Below F c h) ∧
    (∀ y, Few (fun t => reach F t h y)) ∧
    (¬ Histories.Search (fun t => ¬ Below F c h t)) ∧
    ∃ g : Closed, Zero g ∧ (∀ x y : Closed, Beta (g ·ₗ x) (g ·ₗ y) ↔ Beta x y) ∧
      ∀ x : Closed, (¬ Below F c h (g ·ₗ x)) ∧
        ∀ z, easy F (g ·ₗ x) z → ¬ reach F (g ·ₗ x) (h+1) z

theorem unbounded (e : Listable L) (w : Program code b K L) :
    let c := installAt code K
    let F := operator b c
    Exterior c F → Spectrum c F := by
  intro c F v
  obtain ⟨r,u,f,a,l,n⟩ := compiler e w
  refine ⟨r,u,f,a,l,?_⟩
  intro h
  have g : Chosen c F := (menu b c).1
  obtain ⟨cheap,finite,all⟩ := n (bottom g v) h
  refine ⟨cheap,finite,all,noChoice finite cheap,?_⟩
  obtain ⟨q,d,t,p⟩ := expensive finite
  exact ⟨q,d,t,fun x => ⟨p x,noneEasy g (p x)⟩⟩

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Call.priority
#print axioms FrontierResearch.Depth28.Call.unbounded

namespace FrontierResearch.Depth28.Call
open T MeterProject
open Trap28.Call (W X G protect half oneBinder changed supply readG fixed coat)
open Trap28.Call.Powers (nest reach)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {F t x y z u v w m n : Closed} {c : Stages.Data} {b : Bool}
    {h j p k r s : Nat} {f : Flag} {i : Word} {B : Closed → Prop}

open Trap28.Call (segment memSegment)

/-- Bill lists one cost at each fixed input. Only uniqueness as a number is needed. -/
structure Bill (F : Closed) (P : Closed → Nat → Prop) : Prop where
  same : ∀ y i j, P y i → P y j → i = j
  ready : ∀ y, Fixed F y → ∃ k, P y k ∧ ∀ e : Trap28.Target,
    @Compare Empty e (List.replicate k true) y (F ·ₗ y)

variable {P : Closed → Nat → Prop}

def Envelope (c : Stages.Data) (F : Closed) (P : Closed → Nat → Prop) :
    Nat → Nat → Closed → Closed → Prop
  | 0,p,y,t => Tight F p y t
  | h+1,p,y,t => ∃ k, P y k ∧ ∃ x ∈ y :: segment c (h+(p+k)+1), Envelope c F P h (p+k) x t

theorem finiteEnvelope (c : Stages.Data) (a : Bill F P) (d : Bottom F) (h : Nat) :
    ∀ p y, Few (Envelope c F P h p y) := by
  induction h with
  | zero => exact d
  | succ h ih =>
    intro p y
    by_cases v : ∃ k, P y k
    · obtain ⟨k,g⟩ := v
      apply (Few.batch (y :: segment c (h+(p+k)+1)) (Envelope c F P h (p+k)) (ih _)).mono
      intro t e
      rw [Envelope] at e
      obtain ⟨j,s,b⟩ := e
      cases a.same y k j g s
      exact b
    refine ⟨[],?_⟩
    intro t e
    rw [Envelope] at e
    exact (v ⟨_,(Exists.choose_spec e).1⟩).elim

theorem enclose (fr : Frame F (End c)) (d : Ramp c F) (u : Bill F P)
    (a : Probe F t h p y) : Envelope c F P h p y t := by
  induction h generalizing p y with
  | zero => exact start a
  | succ h ih =>
    obtain ⟨k,g,b⟩ := u.ready _ (Payload.fixedOfBeta (fixed F t) a.agrees)
    rw [Envelope]
    refine ⟨k,g,?_⟩
    obtain ⟨z,rfl|v,q⟩ := stripLayer fr (a.transfer b)
    · exact ⟨_,List.mem_cons_self,ih q⟩
    obtain ⟨j,r,w|w⟩ := truncate fr d v q
    · exact ⟨_,List.mem_cons.mpr (.inr ((memSegment _ _ _).mpr ⟨j,by omega,.inl rfl⟩)),ih w⟩
    exact ⟨_,List.mem_cons.mpr (.inr ((memSegment _ _ _).mpr ⟨j,by omega,.inr rfl⟩)),ih w⟩

def Major (c : Stages.Data) (F : Closed) (P : Closed → Nat → Prop) (h : Nat) (t : Closed) :=
  ∃ x ∈ segment c (h+1), Envelope c F P h 0 x t

theorem majorant (fr : Frame F (End c)) (d : Ramp c F)
    (u : Bill F P) (b : Bottom F) (h : Nat) :
    Few (Major c F P h) ∧ (∀ t, Below F c h t → Major c F P h t) := by
  refine ⟨Few.batch _ _ (finiteEnvelope c u b h 0),?_⟩
  rintro t ⟨y,e,w⟩
  obtain ⟨j,r,w|w⟩ := truncate fr d e (toProbe w)
  · exact ⟨_,(memSegment _ _ _).mpr ⟨j,by omega,.inl rfl⟩,enclose fr d u w⟩
  exact ⟨_,(memSegment _ _ _).mpr ⟨j,by omega,.inr rfl⟩,enclose fr d u w⟩

end FrontierResearch.Depth28.Call
#print axioms FrontierResearch.Depth28.Delivery.neverD
#print axioms FrontierResearch.Depth28.Call.majorant
```
