# Test.lean

Historical Lean input for coordinator/key-packet. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Stages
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
-- Question: if a full child applied to a tail meets an unexpanded back,
-- must the back pass its last supply at the same endpoint, keeping both
-- left projections at the original price? What if the right is P?
-- Prepend Stages import and the first 158 lines of printed-half/Factor.lean.
namespace Packet
open FrontierResearch.Stages
def Never (x : T A) := ∀ b, ¬ Red x (lam b)

theorem project (hz : Never m) (h : Path k i (app m p) n) :
    ∃ v t, n = app v t ∧ Path k i m v ∧ Path k i p t := by
  generalize e : app m p = x at h
  induction h generalizing m p with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    cases e
    cases a with
    | root => exact (hz _ .refl).elim
    | app f g =>
      obtain ⟨_,_,eq,l,r⟩ := ih (fun _ s => hz _ (.step f.plain s)) rfl
      exact ⟨_,_,eq,.zero f l,.zero g r⟩
  | pay a _ ih =>
    cases e
    cases a with
    | root => exact (hz _ .refl).elim
    | app f g =>
      obtain ⟨_,_,eq,l,r⟩ := ih (fun _ s => hz _ (.step f s)) rfl
      exact ⟨_,_,eq,.pay f l,.pay g r⟩

theorem force {b : T (Option A)} {s t : T A}
    (hz : Never m) (l : Path k i (app m p) n)
    (waits : WeakHead.Path s (lam b)) (r : Red (app s t) n) :
    (∃ v u, n = app v u ∧ Path k i m v ∧ Path k i p u) ∧ Red (sub (plug t) b) n := by
  have split := project hz l
  refine ⟨split,?_⟩
  obtain ⟨_,f,g⟩ := WeakHead.factor r
  obtain ⟨_,d⟩ := count f
  rcases cut waits d with ⟨u,rfl,_,a⟩ | ⟨_,_,tr⟩
  · cases g with
    | app h _ =>
      obtain ⟨_,_,e,j,_⟩ := split
      obtain ⟨rfl,rfl⟩ := T.app.inj e
      obtain ⟨_,x,y⟩ := h.red.confluent a.red
      obtain ⟨_,rfl,_⟩ := Shorten.binder y
      exact (hz _ (j.red.trans x)).elim
  · have erase : ∀ {x y : T A} {j}, Trace j x y → Red x y := by
      intro _ _ _ trace
      induction trace with
      | refl => exact .refl
      | step a _ ih => exact .step a.par ih
    exact (erase tr).trans g.red

theorem restore {b : T (Option A)} {s t : T A}
    (hz : Never m) (l : Path k i (app m p) n)
    (waits : WeakHead.Path s (lam b)) (r : Red (app s t) n)
    (safe : Path k 0 (sub (plug t) b) q) : Meet k i (app m p) q := by
  obtain ⟨_,u,v⟩ := safe.rectangle (force hz l waits r).2
  exact ⟨_,by simpa using l.add u,v⟩

#print force
#print restore
#print axioms force
#print axioms restore
end Packet
end PaidMarker

```
