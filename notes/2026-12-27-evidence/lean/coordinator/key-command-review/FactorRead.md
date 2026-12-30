# FactorRead.lean

Historical Lean input for coordinator/key-command-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.WeakHead

/- Can protected joins against the same B B retain off-key coverage?
   Reuse the simultaneous-substitution price and pending application.
   The concrete gate, numerical prints and old-stage reading are
   ordinary instantiations of explicit hypotheses below. -/
namespace PaidMarker
open FrontierResearch FrontierResearch.T
set_option autoImplicit false

structure Mark where
  op : Closed
  arg : Closed

variable {A B : Type} {k : Mark} {m n p q : T A} {i j : Nat}

def Safe (k : Mark) (m n : T A) : Prop :=
  ∀ s : A → Closed, Beta (sub s m) k.op → Beta (sub s n) k.arg → False

theorem Safe.renaming (e : Safe k m n) (r : A → B) :
    Safe k (ren r m) (ren r n) := by
  intro s l a
  rw [subRen] at l a
  exact e _ l a

theorem Safe.inst (e : Safe k m n) (r : A → T B) :
    Safe k (sub r m) (sub r n) := by
  intro s l a
  rw [subSub] at l a
  exact e _ l a

theorem Safe.advance (e : Safe k m n) (u : Par m p) (v : Par n q) :
    Safe k p q := by
  intro s l a
  exact e s ((u.subst (fun x => Par.refl (s x))).sound.trans l)
    ((v.subst (fun x => Par.refl (s x))).sound.trans a)

inductive Free (k : Mark) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Free k (var x) (var x)
  | lam {A : Type} {m p : T (Option A)} : Free k m p → Free k (lam m) (lam p)
  | app {A : Type} {m p n q : T A} : Free k m p → Free k n q → Free k (app m n) (app p q)
  | root {A : Type} {m p : T (Option A)} {n q : T A} :
      Safe k (lam m) n → Free k m p → Free k n q →
      Free k (app (lam m) n) (sub (plug q) p)

theorem Free.plain (h : Free k m n) : Par m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b
  | root _ _ _ l r => exact .root l r

theorem Free.rename (h : Free k m n) (r : A → B) : Free k (ren r m) (ren r n) := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l t => exact .app (l _) (t _)
  | lam _ b => exact .lam (b _)
  | root e _ _ l t =>
    rw [contractRen]
    exact .root (e.renaming r) (l _) (t _)

theorem upFree {s t : A → T B} (h : ∀ x, Free k (s x) (t x)) :
    ∀ x, Free k (up s x) (up t x)
  | none => .var _
  | some x => (h x).rename some

theorem Free.subst (h : Free k m n) {s t : A → T B} (hs : ∀ x, Free k (s x) (t x)) :
    Free k (sub s m) (sub t n) := by
  induction h generalizing B with
  | var => exact hs _
  | app _ _ l r => exact .app (l hs) (r hs)
  | lam _ b => exact .lam (b (upFree hs))
  | root e _ _ l r =>
    rw [contractSub]
    exact .root (e.inst _) (l (upFree hs)) (r hs)

theorem Free.contract {a b : T (Option A)} (h : Free k a b) (l : Free k m n) :
    Free k (sub (plug m) a) (sub (plug n) b) := by
  apply h.subst
  intro x
  cases x with
  | none => exact l
  | some => exact .var _

theorem Free.join (h : Free k m n) (a : Par m p) : ∃ q, Par n q ∧ Free k p q := by
  induction h with
  | var => cases a; exact ⟨_, .var _, .var _⟩
  | lam _ ih =>
    cases a with
    | lam b =>
      obtain ⟨_, l, r⟩ := ih b
      exact ⟨_, .lam l, .lam r⟩
  | app hleft _ il ir =>
    cases a with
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
  | root e _ _ il ir =>
    cases a with
    | app a b =>
      cases a with
      | lam u =>
        obtain ⟨_, l, l'⟩ := il u
        obtain ⟨_, r, r'⟩ := ir b
        exact ⟨_, l.contract r, .root (e.advance (.lam u) b) l' r'⟩
    | root a b =>
      obtain ⟨_, l, l'⟩ := il a
      obtain ⟨_, r, r'⟩ := ir b
      exact ⟨_, l.contract r, l'.contract r'⟩

theorem Free.strip (h : Free k m n) (a : Red m p) : ∃ q, Red n q ∧ Free k p q := by
  induction a generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_, b, c⟩ := h.join a
    obtain ⟨_, u, v⟩ := ih c
    exact ⟨_,.step b u,v⟩

inductive Path (k : Mark) : Nat → T A → T A → Prop where
  | done {m : T A} : Path k 0 m m
  | zero {i : Nat} {m n p : T A} : Free k m n → Path k i n p → Path k i m p
  | pay {i : Nat} {m n p : T A} : Par m n → Path k i n p → Path k (i+1) m p

theorem Path.red (h : Path k i m n) : Red m n := by
  induction h with
  | done => exact .refl
  | zero a _ b => exact .step a.plain b
  | pay a _ b => exact .step a b

theorem Path.add (h : Path k i m n) (w : Path k j n p) : Path k (i+j) m p := by
  induction h with
  | done => simpa using w
  | zero a _ ih => exact .zero a (ih w)
  | pay a _ ih => rw [Nat.succ_add]; exact .pay a (ih w)

theorem Path.rectangle (h : Path k i m n) (w : Red m p) :
    ∃ q, Path k i p q ∧ Red n q := by
  induction h generalizing p with
  | done => exact ⟨_,.done,w⟩
  | zero a _ ih =>
    obtain ⟨_, u, v⟩ := a.strip w
    obtain ⟨_, s, t⟩ := ih u
    exact ⟨_,.zero v s,t⟩
  | pay a _ ih =>
    obtain ⟨_, u, v⟩ := w.strip a
    obtain ⟨_, s, t⟩ := ih v
    exact ⟨_,.pay u s,t⟩

def Meet (k : Mark) (i : Nat) (m n : T A) := ∃ q, Path k i m q ∧ Red n q

theorem Meet.sound (h : Meet k i m n) : Beta m n := by
  obtain ⟨_,a,b⟩ := h
  exact a.red.sound.trans b.sound.symm

theorem complete (h : Beta m n) : ∃ i, Meet k i m n := by
  obtain ⟨t,a,b⟩ := churchRosser.mp h
  suffices ∃ i, Path k i m t by
    obtain ⟨_, s⟩ := this
    exact ⟨_,t,s,b⟩
  clear b h
  induction a with
  | refl => exact ⟨_,.done⟩
  | step r _ ih =>
    obtain ⟨_,p⟩ := ih
    exact ⟨_,.pay r p⟩

theorem Meet.left (h : Meet k i m n) (e : Red m p) : Meet k i p n := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,s,t⟩ := a.rectangle e
  exact ⟨_,s,b.trans t⟩

theorem Meet.triangle (h : Meet k i m n) (w : Meet k j n p) :
    Meet k (i+j) m p := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,u,v⟩ := w
  obtain ⟨_,s,t⟩ := u.rectangle b
  exact ⟨_,a.add s,v.trans t⟩

theorem Meet.right (h : Meet k i m n) (w : Path k 0 n p) :
    Meet k i m p := by
  simpa only [Nat.add_zero] using h.triangle (show Meet k 0 n p from ⟨_,w,.refl⟩)

theorem priced (e : Red m n) : ∃ i, Path k i m n := by
  induction e with
  | refl => exact ⟨_,.done⟩
  | step r _ ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,.pay r w⟩

theorem Free.self (k : Mark) (m : T A) : Free k m m := by
  induction m with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b

theorem Path.inst (h : Path k i m n) (s : A → T B) :
    Path k i (sub s m) (sub s n) := by
  induction h with
  | done => exact .done
  | zero a _ w => exact .zero (a.subst (fun x => Free.self k (s x))) w
  | pay a _ w => exact .pay (a.subst (fun x => Par.refl (s x))) w


/- The old-stage observation needs exact-endpoint factorization with
   an arbitrary number of zero-price steps between paid rounds.
   The development index below adapts FrontierResearch.WeakHead
   lines 89-166 at the specified base. The index is separate from cost. -/
namespace Restricted
open FrontierResearch.WeakHead (push fee mass subMass renMass plugMass feeSum feeSub)
variable {k0 : Mark}
inductive Marked (k0 : Mark) : {A : Type} → T A → T A → Nat → Prop where
  | var {A : Type} (x : A) : Marked k0 (var x) (var x) 0
  | app {A : Type} {m n p q : T A} {i j : Nat} :
      Marked k0 m p i → Marked k0 n q j → Marked k0 (app m n) (app p q) (i+j)
  | lam {A : Type} {m p : T (Option A)} {i : Nat} :
      Marked k0 m p i → Marked k0 (lam m) (lam p) i
  | root {A : Type} {m p : T (Option A)} {n q : T A} {i j : Nat} :
      Safe k0 (lam m) n →
      Marked k0 m p i → Marked k0 n q j →
        Marked k0 (app (lam m) n) (sub (plug q) p) (i + mass (fee j) p + 1)

theorem Marked.erase (h : Marked k0 m n i) : Free k0 m n := by
  induction h with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ b => exact .lam b
  | root g _ _ l r => exact .root g l r

theorem measure (h : Free k0 m n) : ∃ i, Marked k0 m n i := by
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

theorem Marked.rename (h : Marked k0 m n i) (f : A → B) : Marked k0 (ren f m) (ren f n) i := by
  induction h generalizing B with
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ b => exact .lam (b _)
  | @root A m p n q i j g _ _ l r =>
    rw [contractRen]
    have e := Marked.root (g.renaming f) (l (Option.map f)) (r f)
    rw [renMass] at e
    have a : (fun x => fee j (Option.map f x)) = (fee j : Option A → Nat) := by
      funext x; cases x <;> rfl
    rw [a] at e
    exact e

theorem Marked.subst (h : Marked k0 m n i) {s t : A → T B} {w : A → Nat}
    (k : ∀ x, Marked k0 (s x) (t x) (w x)) :
    Marked k0 (sub s m) (sub t n) (i + mass w n) := by
  have lift : ∀ {A B : Type} {s t : A → T B} {w : A → Nat},
      (∀ x, Marked k0 (s x) (t x) (w x)) →
      ∀ x, Marked k0 (up s x) (up t x) (push w x) := by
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
    have d := Marked.root (g.inst s) (l (lift k)) (r k)
    rw [feeSub,feeSum] at d
    rw [contractSub,plugMass]
    rw [show i + mass (fee j) p + 1 + (mass (fee (mass w q)) p + mass (push w) p) =
      i + mass (push w) p + (mass (fee j) p + mass (fee (mass w q)) p) + 1 by omega]
    exact d

theorem Marked.contract {a b : T (Option A)} (l : Marked k0 a b i) (r : Marked k0 m n j) :
    Marked k0 (sub (plug m) a) (sub (plug n) b) (i + mass (fee j) b) := by
  apply l.subst
  intro x
  cases x with
  | none => exact r
  | some => exact .var _


inductive Internal (k : Mark) : T A → T A → Prop where
  | var (x : A) : Internal k (var x) (var x)
  | lam {a b : T (Option A)} : Free k a b → Internal k (lam a) (lam b)
  | app {a b u v : T A} : Internal k a b → Free k u v → Internal k (T.app a u) (T.app b v)

theorem Marked.split (h : Marked k m n i) :
    Internal k m n ∨ ∃ t d, i = d+1 ∧ WeakHead.Head m t ∧ Marked k t n d := by
  induction h with
  | var => exact .inl (.var _)
  | lam h => exact .inl (.lam h.erase)
  | @app A m n p q i j _ r ih _ =>
    rcases ih with g | ⟨_,d,rfl,e,g⟩
    · exact .inl (.app g r.erase)
    · exact .inr ⟨_,d+j,by omega,.left e,.app g r⟩
  | root _ l r => exact .inr ⟨_,_,rfl,.root,l.contract r⟩

theorem expose (h : Free k m n) : ∃ t, WeakHead.Path m t ∧ Internal k t n := by
  obtain ⟨i,p⟩ := measure h
  clear h
  induction i generalizing m with
  | zero =>
    rcases p.split with g | ⟨_,_,e,_⟩
    · exact ⟨_,.refl,g⟩
    · cases e
  | succ i ih =>
    rcases p.split with g | ⟨_,_,e,f,r⟩
    · exact ⟨_,.refl,g⟩
    · cases Nat.succ.inj e
      obtain ⟨_,d,u⟩ := ih r
      exact ⟨_,.step f d,u⟩

/-- Turn the first later head step into one earlier head step.
    It need not be protected. Only its transported internal work must be. -/
theorem move (h : Internal k m n) (r : WeakHead.Head n p) :
    ∃ t, WeakHead.Head m t ∧ Free k t p := by
  induction h generalizing p with
  | var => cases r
  | lam => cases r
  | app f g ih =>
    cases r with
    | root =>
      cases f with
      | lam a => exact ⟨_,.root,a.contract g⟩
    | left b =>
      obtain ⟨_,v,d⟩ := ih b
      exact ⟨_,.left v,.app d g⟩

theorem postpone (h : Internal k m n) (r : WeakHead.Path n p) :
    ∃ t, WeakHead.Path m t ∧ Internal k t p := by
  induction r generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,v,d⟩ := move h a
    obtain ⟨_,l,i⟩ := expose d
    obtain ⟨_,f,g⟩ := ih i
    exact ⟨_,.step v (l.trans f),g⟩

inductive Inner (k : Mark) : Nat → T A → T A → Prop where
  | done {m : T A} : Inner k 0 m m
  | zero {i : Nat} {m n p : T A} : Internal k m n → Inner k i n p → Inner k i m p
  | pay {i : Nat} {m n p : T A} : WeakHead.Inside m n → Inner k i n p → Inner k (i+1) m p

theorem factor (h : Path k i m n) :
    ∃ t, WeakHead.Path m t ∧ Inner k i t n := by
  induction h with
  | done => exact ⟨_,.refl,.done⟩
  | zero a _ ih =>
    obtain ⟨_,f,l⟩ := expose a
    obtain ⟨_,v,g⟩ := ih
    obtain ⟨_,e,r⟩ := postpone l v
    exact ⟨_,f.trans e,.zero r g⟩
  | pay a _ ih =>
    obtain ⟨_,f,l⟩ := WeakHead.split a
    obtain ⟨_,v,g⟩ := ih
    obtain ⟨_,e,r⟩ := l.postpone v
    exact ⟨_,f.trans e,.pay r g⟩

theorem Inner.arg (h : Inner k i (app m p) n) :
    ∃ a b, n = app a b ∧ Inner k i m a ∧ Path k i p b := by
  generalize e : app m p = x at h
  induction h generalizing m p with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      obtain ⟨_,_,l,v,w⟩ := ih rfl
      exact ⟨_,_,l,.zero f v,.zero g w⟩
  | pay a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      obtain ⟨_,_,l,v,w⟩ := ih rfl
      exact ⟨_,_,l,.pay f v,.pay g w⟩

theorem Inner.binder {u : T (Option A)} (h : Inner k i (lam u) n) :
    ∃ a, n = lam a ∧ Path k i u a := by
  generalize e : lam u = x at h
  induction h generalizing u with
  | done => exact ⟨_,e.symm,.done⟩
  | zero a _ ih =>
    subst_vars
    cases a with
    | lam f =>
      obtain ⟨_,l,v⟩ := ih rfl
      exact ⟨_,l,.zero f v⟩
  | pay a _ ih =>
    subst_vars
    cases a with
    | lam f =>
      obtain ⟨_,l,v⟩ := ih rfl
      exact ⟨_,l,.pay f v⟩

#print axioms factor
#print axioms Inner.arg
#print axioms Inner.binder
end Restricted
end PaidMarker
#eval Lean.versionString
open PaidMarker PaidMarker.Restricted
#check @factor
#check @Inner.arg
#check @Inner.binder
#check @Meet.right
#check @Meet.triangle
#print PaidMarker.Safe

```
