# StreamRead.lean

Historical Lean input for coordinator/stream-replay. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Can arbitrary changes of printed source evade a growing demand on
   the same terminal? Work with real syntax and the directed budget.
   The numerical producers, list readings and concrete realizations of
   the transition interfaces are ordinary arguments, not assumed
   consequences of beta-convertibility alone. -/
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


structure Clock where
  body : O
  head : Closed
  rigid : Rigid body
  unroll : sub (plug (lam body)) body = head ⬝ (lam body ⬝ lam body)
  zero : ∀ b, ¬ Red head (lam b)

namespace Clock
variable (s : Clock)

def Bc := lam s.body
def P := s.Bc ⬝ s.Bc
def bill : Mark := ⟨s.Bc,s.Bc⟩

inductive Depth : Nat → Closed → Prop where
  | start : Depth 0 s.P
  | next {h z : Closed} {i : Nat} : Red s.head h → Depth i z → Depth (i+1) (h ⬝ z)

def spine (s : Clock) : Nat → Closed
  | 0 => s.P
  | n+1 => s.head ⬝ spine s n

theorem actual (j : Nat) : s.Depth j (s.spine j) := by
  induction j with
  | zero => exact .start
  | succ _ ih => exact .next .refl ih

variable {s : Clock}

theorem unique (l : s.Depth i x) (r : s.Depth j x) : i = j := by
  induction l generalizing j with
  | start =>
    cases r with
    | start => rfl
    | next h => exact (s.zero _ h).elim
  | next h _ ih =>
    cases r with
    | start => exact (s.zero _ h).elim
    | next _ q => exact congrArg Nat.succ (ih q)

theorem stay (l : s.Depth i x) (a : Free s.bill x y) : s.Depth i y := by
  induction l generalizing y with
  | start =>
    cases a with
    | app f g =>
      rw [Rigid.eq (rigidLam s.rigid) (Red.step f.plain .refl),
          Rigid.eq (rigidLam s.rigid) (Red.step g.plain .refl)]
      exact .start
    | root e _ _ =>
      apply False.elim
      apply e var <;> rw [subId] <;> exact .refl
  | next u _ ih =>
    cases a with
    | app l r => exact .next (u.trans (.step l.plain .refl)) (ih r)
    | root => exact (s.zero _ u).elim

theorem tick (l : s.Depth i x) (a : Par x y) :
    ∃ j, s.Depth j y ∧ i ≤ j ∧ j ≤ i+1 := by
  induction l generalizing y with
  | start =>
    cases a with
    | app f g =>
      rw [Rigid.eq (rigidLam s.rigid) (Red.step f .refl),
          Rigid.eq (rigidLam s.rigid) (Red.step g .refl)]
      exact ⟨_,.start,by decide,by decide⟩
    | root l r =>
      rw [Rigid.eq s.rigid (Red.step l .refl),
          Rigid.eq (rigidLam s.rigid) (Red.step r .refl),s.unroll]
      exact ⟨_,.next .refl .start,by decide,by decide⟩
  | next u _ ih =>
    cases a with
    | app l r =>
      obtain ⟨_,q,e,f⟩ := ih r
      exact ⟨_,.next (u.trans (.step l .refl)) q,by omega,by omega⟩
    | root => exact (s.zero _ u).elim

theorem times (l : s.Depth i x) (a : Path s.bill j x y) :
    ∃ w, s.Depth w y ∧ i ≤ w ∧ w ≤ i+j := by
  induction a generalizing i with
  | done => exact ⟨_,l,by omega,by omega⟩
  | zero e _ ih => exact ih (stay l e)
  | pay e _ ih =>
    obtain ⟨_,k,r,f⟩ := tick l e
    obtain ⟨_,m,w,q⟩ := ih k
    exact ⟨_,m,by omega,by omega⟩

theorem rate (a : Meet s.bill i s.P (s.spine j)) : j ≤ i := by
  obtain ⟨_,l,r⟩ := a
  obtain ⟨_,q⟩ := priced (k := s.bill) r
  obtain ⟨_,w,_,v⟩ := times .start l
  obtain ⟨_,m,e,_⟩ := times (s.actual _) q
  have t := unique w m
  omega

/-- Left and right can expose the requested coordinate for comparison.
    The price of reaching a coordinate on the right must be zero. -/
def cell (s : Clock) : Nat → Closed → Closed → Prop
  | 0, m, n => ∃ a b, Path s.bill 0 m (pk a b) ∧ a = n
  | j+1, m, n => ∃ a b, Path s.bill 0 m (pk a b) ∧ cell s j b n

theorem coordinate {A B : Closed} (e : Meet s.bill i x y) (l : s.cell j x A)
    (r : s.cell j y B) : Meet s.bill i A B := by
  induction j generalizing x y with
  | zero =>
    obtain ⟨_,_,a,rfl⟩ := l
    obtain ⟨_,_,b,rfl⟩ := r
    exact (packet ((e.left a.red).right b)).1
  | succ _ ih =>
    obtain ⟨_,_,a,g⟩ := l
    obtain ⟨_,_,b,h⟩ := r
    exact ih (packet ((e.left a.red).right b)).2 g h

theorem shifted {S : Nat → Closed}
    (l : ∀ n, s.cell n (S n) s.P) (r : ∀ n, s.cell n (S 0) (s.spine n))
    (e : Meet s.bill i (S j) (S 0)) : j ≤ i :=
  rate (coordinate e (l j) (r j))

#print axioms rate
#print axioms shifted
end Clock

theorem pkSub (s : A → T B) (m n : T A) :
    sub s (pk m n) = pk (sub s m) (sub s n) := by
  simp only [pk,sub,up,subRen,renSub]

theorem Path.template (h : Path k i m n) (w : T (Option A)) :
    Path k i (sub (plug m) w) (sub (plug n) w) := by
  induction h with
  | done => exact .done
  | zero a _ ih =>
    refine .zero ((Free.self k w).subst ?_) ih
    rintro (_|x)
    · exact a
    · exact .var _
  | pay a _ ih =>
    refine .pay ((Par.refl w).subst ?_) ih
    rintro (_|x)
    · exact a
    · exact .var _

theorem Meet.template (h : Meet k i m n) (w : T (Option A)) :
    Meet k i (sub (plug m) w) (sub (plug n) w) := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,a⟩ := priced (k := k) r
  exact ⟨_,l.template w,(a.template w).red⟩

namespace Clock
variable (s : Clock)

def G : Closed := lam (lam (pk (var none)
  (var (some none) ⬝ var (some none) ⬝ (ren some (ren some s.head) ⬝ var none))))

def W (x : Closed) := s.G ⬝ s.G ⬝ x
def next : Closed := lam (pk (var none)
  (ren some (s.G ⬝ s.G) ⬝ (ren some s.head ⬝ var none)))

def S (s : Clock) : Nat → Closed
  | 0 => s.W s.P
  | n+1 => pk s.P (S s n)

def Short := ∀ w, s.body ≠ lam w
variable {s : Clock}
theorem safe2 (d : s.Short) {m : T (Option (Option Empty))} (x : Closed) :
    Safe s.bill (lam (lam m)) x := by
  intro t a _
  obtain ⟨_,u,f⟩ := churchRosser.mp a
  rw [Rigid.eq (rigidLam s.rigid) f] at u
  obtain ⟨_,l⟩ := priced (k := s.bill) u
  obtain ⟨_,p,g⟩ := binder l
  obtain ⟨_,y,_⟩ := binder g
  exact d _ ((T.lam.inj p).trans y)

theorem loadG (d : s.Short) : Free s.bill (s.G ⬝ s.G) s.next := by
  have g : Free s.bill (s.G ⬝ s.G)
      (sub (plug s.G) (lam (pk (var none)
        (var (some none) ⬝ var (some none) ⬝ (ren some (ren some s.head) ⬝ var none))))) :=
    .root (safe2 d _) (.self _ _) (.self _ _)
  have f : sub (up (plug s.G)) (ren some (ren some s.head)) = ren some s.head := by
    rw [subRen]
    change sub (fun x => ren some (plug s.G x)) (ren some s.head) = _
    rw [← renSub,cancel]
  simp only [sub,pkSub,up,plug,f] at g
  exact g

theorem openW (d : s.Short) (x : Closed) :
    Path s.bill 0 (s.W x) (pk x (s.W (s.head ⬝ x))) := by
  have r : Free s.bill (s.next ⬝ x)
      (sub (plug x) (pk (var none)
        (ren some (s.G ⬝ s.G) ⬝ (ren some s.head ⬝ var none)))) :=
    .root (safe2 d _) (.self _ _) (.self _ _)
  rw [pkSub,sub,sub,sub,cancel,sub,cancel] at r
  exact .zero (.app (loadG d) (.self _ _)) (.zero r .done)

theorem front (d : s.Short) (n : Nat) : s.cell n (s.S n) s.P := by
  induction n with
  | zero => exact ⟨_,_,openW d _,rfl⟩
  | succ n ih => exact ⟨_,_,.done,ih⟩

theorem back (d : s.Short) (n : Nat) (i : Nat) :
    s.cell n (s.W (s.spine i)) (s.spine (n+i)) := by
  induction n generalizing i with
  | zero => rw [Nat.zero_add]; exact ⟨_,_,openW d _,rfl⟩
  | succ n ih =>
    rw [Nat.succ_add, ← Nat.add_succ]
    exact ⟨_,_,openW d _,ih (i+1)⟩

theorem far (d : s.Short) (n : Nat) : s.cell n (s.S 0) (s.spine n) := by
  simpa only [Nat.add_zero,S,spine] using back d n 0

theorem lower (d : s.Short) (a : Meet s.bill i (s.S j) (s.S 0)) : j ≤ i :=
  shifted (front d) (far d) a

theorem one (d : s.Short) : Meet s.bill 1 (s.S 1) (s.S 0) := by
  have p : Path s.bill 1 s.P (s.head ⬝ s.P) :=
    .pay (.root (.refl _) (.refl _)) (by rw [Bc,s.unroll];exact .done)
  have q := p.template (pk (ren some s.P) (ren some (s.G ⬝ s.G) ⬝ var none))
  simp only [pkSub,sub,plug,cancel] at q
  exact ⟨_,q,(openW d _).red⟩

theorem upper (d : s.Short) (n : Nat) : Meet s.bill n (s.S n) (s.S 0) := by
  induction n with
  | zero => exact ⟨_,.done,.refl⟩
  | succ n ih =>
    have u := ih.template (pk (ren some s.P) (var none))
    simp only [pkSub,sub,plug,cancel] at u
    exact u.triangle (one d)

#print axioms lower
#print axioms upper
end Clock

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

theorem Clock.first {s : Clock} (e : Red s.P x) : x = s.P ∨ Red (s.head ⬝ s.P) x := by
  suffices z : ∀ {v w}, Red v w → s.P = v → w = s.P ∨ Red (s.head ⬝ s.P) w from z e rfl
  clear e
  intro v w k eq
  induction k with
  | refl => exact .inl eq.symm
  | step a r ih =>
    cases eq
    cases a with
    | app f g =>
      exact ih (by rw [Rigid.eq (rigidLam s.rigid) (Red.step f .refl),
        Rigid.eq (rigidLam s.rigid) (Red.step g .refl)]; rfl)
    | root f g =>
      rw [Rigid.eq s.rigid (Red.step f .refl),Rigid.eq (rigidLam s.rigid)
          (Red.step g .refl),s.unroll] at r
      exact .inr r

theorem Clock.openRight {s : Clock} (z : Zero x) (h : Meet s.bill i (x ⬝ y) s.P) :
    Meet s.bill i (x ⬝ y) (s.head ⬝ s.P) := by
  obtain ⟨a,r,u⟩ := h
  rcases s.first u with rfl|e
  · obtain ⟨_,_,w,g,_⟩ := splitCost z r
    rw [← (T.app.inj w).1] at g
    exact (z _ g.red).elim
  exact ⟨a,r,e⟩

/-- K is the specified key with a literal printer for the stream.
    Its inner tester is an arbitrary closed k0. The comparison at an
    unfinished list is recorded as a precise one-sided observation. -/
structure Embed (s : Clock) where
  omega : Closed
  quiet : Zero omega
  wrap : Closed → Closed
  k0 : Closed
  K : Closed
  short : s.Short
  Q : Closed
  deliver : Path s.bill 0 K (wrap (pk (s.S 0) k0))
  openH : Path s.bill 0 (s.head ⬝ s.P) (omega ⬝ K ⬝ Q ⬝ s.P)
  project : ∀ {i a b}, Meet s.bill i (wrap a) (wrap b) →
    Meet s.bill i a b ∨ Beta a ident

variable {s : Clock}
def Embed.Tm (w : Embed s) (j : Nat) :=
  w.omega ⬝ w.wrap (pk (s.S j) w.k0) ⬝ w.Q ⬝ s.P

theorem Embed.need {w : Embed s} (a : Meet s.bill i (w.Tm j) s.P) : j ≤ i := by
  have b := (Clock.openRight ((w.quiet.next _).next _) a).right w.openH
  have c := (b.cancel ((w.quiet.next _).next _) ((w.quiet.next _).next _)).1
  have d := (c.cancel (w.quiet.next _) (w.quiet.next _)).1
  have e := (d.cancel w.quiet w.quiet).2.right w.deliver
  rcases w.project e with l|r
  · exact Clock.lower w.short (packet l).1
  · exact (notI r).elim

#print axioms Embed.need

/-- The approved stock can include any additional sources whose step
    admits the given uniform bound. Read one actual old item at a time.
    No stationarity of the opposing source, key or expansion is assumed. -/
structure Row (s : Clock) where
  w : Embed s
  c : Closed
  list : Closed → Closed
  stock : Closed → Prop
  bound : Nat
  raw : Closed → Prop
  read : ∀ {i a b}, Meet s.bill i (list a) (list b) →
    Meet s.bill i a b ∨ ∃ e, raw e ∧ Meet s.bill i a e
  give : ∀ {e}, raw e →
    Path s.bill 0 e ident ∨ ∃ d y, Path s.bill 0 e (pk d y) ∧ (Beta c d → stock y)
  driver : Nat → O
  f : Closed

namespace Row
variable (r : Row s)

def z (e j : Nat) := sub (plug (s.S j)) (r.driver e)
def field (d x u : Closed) := r.w.omega ⬝ d ⬝ r.list (pk d x) ⬝ u
def F (d x : Closed) := r.field d x s.P
def iter (r : Row s) (d : Closed) : Nat → Closed → Closed
  | 0, x => x
  | j+1, x => r.F d (iter r d j x)

structure Real : Prop where
  step : ∀ {x}, r.stock x →
    ∃ d y i, r.stock y ∧ i ≤ r.bound ∧ Meet s.bill i x (r.F d y)
  unfold : ∀ e j, Path s.bill 0 (r.z e j) (r.field r.c (r.z e (j+e)) (r.w.Tm j))
  lift : ∀ {i d x y}, Meet s.bill i x y → Meet s.bill i (r.F d x) (r.F d y)
  literal : ∀ x, Beta (r.f ⬝ x) (r.F r.c x)

variable {r : Row s} {e l h : Nat}

theorem fresh (a : Meet s.bill i (pk r.c x) y) (b : r.raw y) :
    ∃ t, r.stock t ∧ Meet s.bill i x t := by
  rcases r.give b with stop | ⟨_,_,p,f⟩
  · exact (notI (a.right stop).sound).elim
  obtain ⟨g,u⟩ := packet (a.right p)
  exact ⟨_,f g.sound,u⟩

variable (rules : r.Real)
include rules

theorem Real.first (e : Nat) : Meet s.bill e (r.z e 0) (r.F r.c (r.z e 0)) := by
  have v : Red s.P (r.w.Tm 0) := by
    have q : Red s.P (s.head ⬝ s.P) :=
      .step (.root (.refl _) (.refl _)) (by rw [Clock.Bc,s.unroll];exact .refl)
    exact (q.trans r.w.openH.red).trans (((Red.refl.app r.w.deliver.red).app .refl).app .refl)
  have f : Meet s.bill 0 (r.z e 0) (r.F r.c (r.z e e)) := by
    have k := rules.unfold e 0
    rw [Nat.zero_add] at k
    exact ⟨_,k,Red.refl.app v⟩
  have u := (Clock.upper r.w.short e).template (r.driver e)
  simpa only [Nat.zero_add] using f.triangle (rules.lift (d := r.c) (x := r.z e e) (y := r.z e 0) u)

theorem expose (a : Meet s.bill i (r.z e j) (r.F d x)) :
    j ≤ i ∧ (Meet s.bill i (r.z e (j+e)) x ∨
      ∃ t, r.stock t ∧ Meet s.bill i (r.z e (j+e)) t) := by
  have v := a.left (rules.unfold e j).red
  have f := v.cancel ((r.w.quiet.next _).next _) ((r.w.quiet.next _).next _)
  have g := (f.1.cancel (r.w.quiet.next _) (r.w.quiet.next _)).2
  refine ⟨Embed.need f.2,?_⟩
  rcases r.read g with old|⟨_,p,y⟩
  · exact .inl (packet old).2
  · exact .inr (fresh y p)

theorem avoidAt (fast : r.bound < e) (a : Meet s.bill i (r.z e j) x)
    (live : r.stock x) : False := by
  generalize eq : i + r.bound + 1 - j = v
  induction v using Nat.strongRecOn generalizing i j x with
  | ind _ ih =>
    obtain ⟨d,y,l,p,f,g⟩ := rules.step live
    obtain ⟨w,z⟩ := expose rules (a.triangle g)
    rcases z with t|⟨_,q,t⟩
    · exact ih _ (by omega) t p rfl
    · exact ih _ (by omega) t q rfl

theorem avoid (fast : r.bound < e) (a : Beta (r.z e j) x) (live : r.stock x) : False := by
  obtain ⟨_,u⟩ := complete (k := s.bill) a
  exact avoidAt rules fast u live

theorem readN (fast : r.bound < e) (a : Meet s.bill i (r.z e j) (r.iter d l x)) :
    (l = 0 ∨ j ≤ i) ∧ Meet s.bill i (r.z e (j+l*e)) x := by
  induction l generalizing j with
  | zero => exact ⟨.inl rfl, by simpa [iter] using a⟩
  | succ l ih =>
    obtain ⟨w,g⟩ := expose rules a
    rcases g with t|⟨_,p,t⟩
    · refine ⟨.inr w,?_⟩
      have m := (ih t).2
      rw [Nat.succ_mul,show j + (l*e+e) = j+e+l*e by omega]
      exact m
    · exact (avoidAt rules fast t p).elim

theorem floorAt (fast : r.bound < e) (a : Meet s.bill h (r.z e j) x)
    (w : Meet s.bill i x (r.iter d l x)) : l*e ≤ i := by
  apply Classical.byContradiction
  intro v
  generalize eq : h + i + 1 - j = n
  induction n using Nat.strongRecOn generalizing h j with
  | ind _ ih =>
    obtain ⟨q,g⟩ := readN rules fast (a.triangle w)
    rcases q with rfl|t
    · simp at v
    · exact ih _ (by omega) g rfl

theorem floor (fast : r.bound < e) (a : Beta (r.z e j) x)
    (w : Meet s.bill i x (r.iter d l x)) : l*e ≤ i := by
  obtain ⟨_,g⟩ := complete (k := s.bill) a
  exact floorAt rules fast g w

theorem reach (e l : Nat) :
    Meet s.bill (l*e) (r.z e 0) (r.iter r.c l (r.z e 0)) := by
  induction l with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨_,.done,.refl⟩
  | succ l ih =>
    rw [Nat.succ_mul,Nat.add_comm]
    exact (rules.first _).triangle (rules.lift ih)

theorem reflect (g : r.bound < e) (u : r.bound < l)
    (a : Beta (r.z e 0) (r.z l 0)) : e = l := by
  have left := floor rules g a (reach rules l 1)
  have right := floor rules u a.symm (reach rules e 1)
  simp only [Nat.one_mul] at left right
  omega

theorem count : Infinite r.f := by
  refine ⟨fun i => r.z (r.bound+1+i) 0,fun j => ?_,fun i j a => ?_⟩
  · exact (rules.literal _).trans (rules.first _).sound.symm
  · have g := reflect rules (e := r.bound+1+i) (l := r.bound+1+j) (by omega) (by omega) a
    omega

#print axioms Real.first
#print axioms avoid
#print axioms floor
#print axioms reach
#print axioms count
end Row
end PaidMarker
#eval Lean.versionString
namespace PaidMarker
open FrontierResearch FrontierResearch.T
#print PaidMarker.Safe
#print PaidMarker.Path
#print PaidMarker.Meet
#print Clock
#print Clock.Short
#print Embed
#print Row
#print Row.Real
#print FrontierResearch.Infinite
#check @Clock.openW
#check @Clock.lower
#check @Clock.upper
#check @Clock.openRight
#check @Embed.need
#check @Row.Real.first
#check @Row.expose
#check @Row.readN
#check @Row.avoid
#check @Row.floor
#check @Row.reach
#check @Row.reflect
#check @Row.count
#print axioms Row.expose
#print axioms Row.reflect
theorem shiftedControl {s : Clock} {r : Row s} (rules : r.Real) (e : Nat) :
    Beta (r.z e (e+1)) (r.z e 0) ∧
    ∀ i, Meet s.bill i (r.z e (e+1)) (r.F r.c (r.z e (e+1))) → e < i := by
  constructor
  · exact ((Clock.upper r.w.short (e+1)).template (r.driver e)).sound
  · intro i h
    exact (Row.expose rules h).1
#check @shiftedControl
#print axioms shiftedControl
end PaidMarker

```
