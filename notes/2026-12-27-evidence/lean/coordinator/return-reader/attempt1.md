# attempt1.lean

Historical Lean input for coordinator/return-reader. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
/- Can switching directly to a high-cost trial defeat the terminal comparison?
   Includes the price calculus used for the previous terminal checks.
   Exact numerical-installation and marked-packet hypotheses are interfaces. -/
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

theorem unscope (h : Meet k i (ren some m) (ren some n)) : Meet k i m n := by
  obtain ⟨_,a,b⟩ := h
  have x := a.inst (plug n)
  obtain ⟨_,j⟩ := priced (k:=k) b
  have y := j.inst (plug n)
  rw [cancel] at x y
  exact ⟨_,x,y.red⟩

abbrev O := T (Option Empty)
def z : O := var none
def out (x : O) := app z x

local infixl:70 " ⬝ " => T.app
def pk (m n : T A) := lam (var none ⬝ ren some m ⬝ ren some n)
theorem binder {t : T (Option A)} (g : Path k i (lam t) q) :
    ∃ a, q = lam a ∧ Path k i t a := by
  generalize e : lam t = z at g
  induction g generalizing t with
  | done => exact ⟨_,e.symm,.done⟩
  | zero a _ ih =>
    cases e
    cases a with
    | lam j =>
      obtain ⟨_,l,b⟩ := ih rfl
      exact ⟨_,l,.zero j b⟩
  | pay a _ ih =>
    cases e
    cases a with
    | lam j =>
      obtain ⟨_,l,b⟩ := ih rfl
      exact ⟨_,l,.pay j b⟩

theorem two {x u z : O} (h : Path k i (out x ⬝ u) z) :
    ∃ y w, z = out y ⬝ w ∧ Path k i x y ∧ Path k i u w := by
  generalize e : out x ⬝ u = t at h
  induction h generalizing x u with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f with
      | app d j =>
        cases d
        obtain ⟨_,_,w,q,r⟩ := ih rfl
        exact ⟨_,_,w,.zero j q,.zero g r⟩
  | pay a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f with
      | app d j =>
        cases d
        obtain ⟨_,_,w,q,r⟩ := ih rfl
        exact ⟨_,_,w,.pay j q,.pay g r⟩

variable {b c d x y t u : Closed}

theorem packet (h : Meet k i (pk c x) (pk d y)) : Meet k i c d ∧ Meet k i x y := by
  obtain ⟨_,a,r⟩ := h
  obtain ⟨_,q⟩ := priced (k := k) r
  obtain ⟨_,rfl,l⟩ := binder a
  obtain ⟨_,e,r⟩ := binder q
  cases e
  obtain ⟨_,_,rfl,m,v⟩ := two l
  obtain ⟨_,_,f,n,w⟩ := two r
  obtain ⟨g,i⟩ := T.app.inj f
  cases i
  cases (T.app.inj g).2
  exact ⟨(unscope (show Meet k _ _ _ from ⟨_,m,n.red⟩)),unscope ⟨_,v,w.red⟩⟩

theorem notI (h : Beta (pk c x) ident) : False := by
  obtain ⟨_,a,r⟩ := churchRosser.mp h
  rw [Rigid.eq (rigidLam (rigidSpine none 0)) r] at a
  obtain ⟨_,l⟩ := priced (k := ⟨c,c⟩) a
  obtain ⟨_,e,s⟩ := binder l
  cases e
  obtain ⟨_,_,e,_⟩ := two s
  cases e



def Zero (x : Closed) := ∀ b, ¬ Red x (lam b)

theorem splitCost (z : Zero x) (h : Path k i (x ⬝ y) u) :
    ∃ a b, u = a ⬝ b ∧ Path k i x a ∧ Path k i y b := by
  generalize e : x ⬝ y = t at h
  induction h generalizing x y with
  | done => exact ⟨_,_,e.symm,.done,.done⟩
  | zero a _ ih =>
    cases e
    cases a with
    | app f g =>
      obtain ⟨_,_,w,q,r⟩ := ih (fun _ t => z _ (.step f.plain t)) rfl
      exact ⟨_,_,w,.zero f q,.zero g r⟩
    | root => exact (z _ .refl).elim
  | pay a _ ih =>
    cases e
    cases a with
    | app f g =>
      obtain ⟨_,_,w,q,r⟩ := ih (fun _ t => z _ (.step f t)) rfl
      exact ⟨_,_,w,.pay f q,.pay g r⟩
    | root => exact (z _ .refl).elim

theorem Zero.next (z : Zero x) (y : Closed) : Zero (x ⬝ y) := by
  intro b r
  obtain ⟨_,p⟩ := priced (k := ⟨x,x⟩) r
  obtain ⟨_,_,w,_⟩ := splitCost z p
  cases w

theorem Meet.cancel (h : Meet k i (x ⬝ y) (t ⬝ u)) (z : Zero x) (w : Zero t) :
    Meet k i x t ∧ Meet k i y u := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,l⟩ := priced (k:=k) b
  obtain ⟨_,_,rfl,r,g⟩ := splitCost z a
  obtain ⟨_,_,e,j,q⟩ := splitCost w l
  cases e
  exact ⟨⟨_,r,j.red⟩,⟨_,g,q.red⟩⟩


theorem Meet.self (k : Mark) (x : Closed) : Meet k 0 x x := ⟨_,.done,.refl⟩

structure Stage where
  k : Mark
  omega : Closed
  quiet : Zero omega
  c : Closed
  list : Closed → Closed
  constant : Closed
  default : Closed → Closed
  valid : Nat → Prop
  key : Nat → Closed
  input : Nat → Closed
  delay : Nat → Nat
  M : Nat → Nat
  inc : ∀ {i j}, i ≤ j → M i ≤ M j
  signal : Nat → Closed
  ray : Nat → Closed
  start : Nat
  raw : Closed → Prop

namespace Stage
variable {r : Stage} {a l n m h : Nat}

def field (r : Stage) (d x u : Closed) := r.omega ⬝ d ⬝ r.list (pk d x) ⬝ u
def F (r : Stage) (d x : Closed) := r.field d x r.constant

def iter (r : Stage) (d : Closed) : Nat → Closed → Closed
  | 0,t => t
  | j+1,t => r.F d (iter r d j t)
def branch (r : Stage) (j m : Nat) := r.iter (r.key j) m (r.input j)

/-- In an ordinary row start can be zero and there is no special raw.
    In the single-reset row start is one. -/
inductive Packet (r : Stage) : Closed → Prop where
  | stock (d : Closed) : Packet r (pk d (r.default d))
  | delayed (j : Nat) : r.valid j →
     Packet r (pk (r.key j) (r.branch j (r.delay j + 1)))
  | reset (m : Nat) : m ≤ r.start → Packet r (pk r.c (r.ray m))

structure Real (r : Stage) : Prop where
  read : ∀ {i a b}, Meet r.k i (r.list a) (r.list b) →
    Meet r.k i a b ∨ ∃ e, r.raw e ∧ Meet r.k i a e
  deliver : ∀ {e}, r.raw e → Path r.k 0 e ident ∨
    ∃ q, Packet r q ∧ Path r.k 0 e q
  fallback : ∀ d, Meet r.k 0 (r.default d) (r.F d (r.default d))
  approved : ∀ j, r.valid j → ∃ p, p ≤ r.M (r.delay j) ∧
    Meet r.k p (r.input j) (r.F (r.key j) (r.input j))
  unroll : ∀ j, Path r.k 0 (r.ray j)
     (r.field r.c (r.ray (j+1)) (r.signal j))
  price : ∀ {j i}, Meet r.k i (r.signal j) r.constant →
    (j+1)*(r.M j+j+1) ≤ i
  earlier : ∀ {j m i}, m < j → Meet r.k i (r.signal j) (r.signal m) →
    (j+1)*(r.M j+j+1) ≤ i
  equiv : ∀ j, Beta (r.signal j) r.constant

/-- An unrelated periodic orbit or any uniformly bounded collection of
    incoming comparisons. -/
structure Family (r : Stage) where
  bound : Nat
  mem : Closed → Prop
  step : ∀ {x}, mem x → ∃ y p, mem y ∧ p ≤ bound ∧ Meet r.k p x (r.F r.c y)

inductive At (s : Family r) (n : Nat) : Closed → Prop where
  | given {x : Closed} : s.mem x → At s n x
  | back (d : Closed) : At s n (r.default d)
  | trial (j m : Nat) : r.valid j → r.delay j ≤ n+m → At s n (r.branch j m)
  | other (m : Nat) : m < n → At s n (r.ray m)

variable {s : Family r}

def Legal (r : Stage) (n : Nat) (t : Closed) :=
  t = r.constant ∨ ∃ m, m < n ∧ t = r.signal m

theorem At.step (v : Real r) (p : At s n x) :
    ∃ d y t l, At s (n+1) y ∧ Legal r n t ∧ l ≤ r.M n+s.bound ∧
      Meet r.k l x (r.field d y t) := by
  cases p with
  | given a =>
    obtain ⟨y,l,f,g,h⟩ := s.step a
    exact ⟨_,_,_,l,.given f,.inl rfl,by omega,h⟩
  | back d => exact ⟨_,_,_,0,.back d,.inl rfl,by omega,v.fallback d⟩
  | trial j m e f =>
    cases m with
    | zero =>
      obtain ⟨l,g,h⟩ := v.approved j e
      have u := r.inc (show r.delay j ≤ n by omega)
      exact ⟨_,_,_,l,.trial j 0 e (by omega),.inl rfl,by omega,h⟩
    | succ m =>
      exact ⟨r.key j,r.branch j m,r.constant,0,.trial j m e (by omega),
        .inl rfl,by omega,.self _ _⟩
  | other m e =>
    exact ⟨_,_,_,0,.other (m+1) (by omega),.inr ⟨m,e,rfl⟩,
      by omega,⟨_,v.unroll m,.refl⟩⟩

theorem Packet.switchSlot (p : Packet r x) (q : r.start ≤ n)
    (u : Meet r.k i (pk r.c y) x) (s : Family r) :
    ∃ w, At s (n+1) w ∧ Meet r.k i y w := by
  cases p with
  | stock d => exact ⟨_,.back d,(packet u).2⟩
  | delayed j f => exact ⟨_,.trial j (r.delay j+1) f (by omega),(packet u).2⟩
  | reset m f => exact ⟨_,.other m (by omega),(packet u).2⟩

theorem move (v : Real r) (q : r.start ≤ n) (p : At s n x)
    (g : Meet r.k i (r.ray n) x) :
    ∃ l y, l ≤ i+(r.M n+s.bound) ∧ (n+1)*(r.M n+n+1) ≤ l ∧
            At s (n+1) y ∧ Meet r.k l (r.ray (n+1)) y := by
  obtain ⟨d,y,t,l,f,b,e,u⟩ := At.step v p
  have w := (g.triangle u).left (v.unroll n).red
  have top := w.cancel ((r.quiet.next _).next _) ((r.quiet.next _).next _)
  have high : (n+1)*(r.M n+n+1) ≤ i+l := by
    rcases b with rfl|⟨m,h,rfl⟩
    · exact v.price top.2
    exact v.earlier h top.2
  have z := (top.1.cancel (r.quiet.next _) (r.quiet.next _)).2
  rcases v.read z with h|⟨e',h,j⟩
  · exact ⟨_,y,by omega,high,f,(packet h).2⟩
  rcases v.deliver h with a|⟨q',a,b⟩
  · exact (notI (j.right a).sound).elim
  obtain ⟨w',f',h'⟩ := a.switchSlot q (j.right b) s
  exact ⟨_,w',by omega,high,f',h'⟩

theorem pushes (v : Real r) (q : r.start ≤ n) (p : At s n x)
    (g : Meet r.k i (r.ray n) x) (t : Nat) :
    ∃ j y, j ≤ i + t * (r.M (n+t)+s.bound) ∧
        At s (n+t) y ∧ Meet r.k j (r.ray (n+t)) y := by
  induction t with
  | zero => exact ⟨_,_,by simp,p,g⟩
  | succ t ih =>
    obtain ⟨j,y,u,a,b⟩ := ih
    obtain ⟨l,z,e,_,k,m⟩ := move v (by omega) a b
    have d := r.inc (show n+t ≤ n+(t+1) by omega)
    have h := Nat.mul_le_mul_left t (Nat.add_le_add_right d s.bound)
    refine ⟨l,z,?_,k,m⟩
    rw [Nat.succ_mul]
    omega

theorem fails (v : Real r) (q : r.start ≤ n) (p : At s n x)
    (e : Beta (r.ray n) x) : False := by
  obtain ⟨i,u⟩ := complete (k:=r.k) e
  let t := i+s.bound
  obtain ⟨j,y,b,g,h⟩ := pushes v q p u t
  obtain ⟨l,_,z,a,_⟩ := move v (by omega) g h
  have b1 := Nat.mul_le_mul_right (r.M (n+t)+(n+t)+1)
    (show t+1 ≤ n+t+1 by omega)
  have b2 := Nat.mul_le_mul_left t
    (show r.M (n+t)+s.bound ≤ r.M (n+t)+(n+t)+1 by omega)
  rw [Nat.succ_mul] at b1
  omega

def empty (r : Stage) : Family r := ⟨0,fun _ => False,fun h => h.elim⟩

theorem distinct (v : Real r) (q : r.start ≤ n) (e : m < n)
    (p : Beta (r.ray n) (r.ray m)) : False :=
  fails (s := empty r) v q (.other _ e) p

theorem noCycle (v : Real r) (q : r.start ≤ n) {t : Nat}
    (a : Beta (r.ray n) x)
    (b : Beta x (r.iter r.c (t+1) x)) : False := by
  obtain ⟨i,p⟩ := complete (k:=r.k) b
  let s : Family r := {
    bound := i
    mem := fun w => ∃ j, j ≤ t ∧ w = r.iter r.c j x
    step := by
      rintro w ⟨j,h,rfl⟩
      cases j with
      | zero => exact ⟨_,i,⟨t,by omega,rfl⟩,by omega,p⟩
      | succ j => exact ⟨_,0,⟨j,by omega,rfl⟩,by omega,.self _ _⟩
    }
  exact fails (s:=s) v q (.given ⟨0,by omega,rfl⟩) a

theorem preceding (v : Real r) (n : Nat) :
    Beta (r.ray n) (r.F r.c (r.ray (n+1))) :=
  (v.unroll n).red.sound.trans (.app .refl (v.equiv n))

theorem resetPoint (v : Real r)
    (h : Beta (r.list (pk r.c (r.ray 1))) (r.list (pk r.c (r.ray 0)))) :
    Beta (r.ray 0) (r.F r.c (r.ray 0)) :=
  (preceding v 0).trans (.app (.app .refl h) .refl)

#print axioms fails
#print axioms distinct
#print axioms noCycle
#print axioms resetPoint
end Stage
end PaidMarker

#eval Lean.versionString
namespace PaidMarker.Stage
open FrontierResearch FrontierResearch.T
#print PaidMarker.Safe
#print PaidMarker.Meet
#print Real
#print Family
#print At
#check @Packet.switchSlot
#check @At.step
#check @move
#check @pushes
#check @fails
#check @distinct
#check @noCycle
#check @preceding
#check @resetPoint
theorem resetKeys {r : Stage} (v : Real r) {i j : Nat} {a b y u : Closed}
    (h : Meet r.k i (pk a (r.field b y u)) (pk r.c (r.ray j))) :
    Meet r.k i a r.c ∧ Meet r.k i b r.c := by
  obtain ⟨l,m⟩ := packet h
  have t := m.right (v.unroll j)
  have f := (t.cancel ((r.quiet.next _).next _) ((r.quiet.next _).next _)).1
  have w := (f.cancel (r.quiet.next _) (r.quiet.next _)).1
  exact ⟨l,(w.cancel r.quiet r.quiet).2⟩

theorem resetBoundary {r : Stage} (v : Real r)
    (link : Beta (r.list (pk r.c (r.ray 1))) (r.list (pk r.c (r.ray 0)))) :
    0 < r.start := by
  have fix := resetPoint v link
  apply Nat.pos_of_ne_zero
  intro h
  exact noCycle (n:=0) (t:=0) v (by omega) (Beta.refl _) fix
#check @resetKeys
#check @resetBoundary
#print axioms resetKeys
#print axioms resetBoundary
end PaidMarker.Stage

```
