# Price.lean

Historical Lean input for coordinator/two-markers. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Does the two-component specialization charge commute with general
   untyped beta, including duplication and reduction below binders?
   The concrete display reading and the probe program are ordinary proofs. -/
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

/-- The last supply on the spine is charged regardless of the waiting body. -/
theorem toll (P S : Closed) (r : A → Closed) (z : A)
    (ez : r z = const P) (b : T (Option A)) (x : T A) (ex : sub r x = S) :
    ¬ Safe ⟨const P,S⟩ (lam (app (var (some z)) b)) x := by
  intro h
  apply h r _ (by rw [ex]; exact .refl)
  apply Beta.lam
  change Beta (app (ren some (r z)) _) (ren some P)
  rw [ez]
  have e : ren (some : Empty → Option Empty) (const P) = const (ren some P) := by
    simp only [const, ren, renRen]
    rfl
  rw [e]
  exact (constApply (ren some P) _)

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
def wr : Nat → O → O
  | 0, x => x
  | r+1, x => out (wr r x)

theorem keepOut {y w : O} (h : Path k i (out y) w) :
    ∃ x, w = out x ∧ Path k i y x := by
  generalize e : out y = u at h
  induction h generalizing y with
  | done => exact ⟨_,e.symm,.done⟩
  | zero a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f
      obtain ⟨_,w,b⟩ := ih rfl
      exact ⟨_,w,.zero g b⟩
  | pay a _ ih =>
    subst_vars
    cases a with
    | app f g =>
      cases f
      obtain ⟨_,w,b⟩ := ih rfl
      exact ⟨_,w,.pay g b⟩

/-- One command with a final operand waiting for the fourth supply.
The conditions are local on the initial operator. No lower bound is
assumed for paths, and no assumptions are made on joins with targets. -/
structure Gate (k : Mark) where
  S : O
  rigid : Rigid S
  L : Closed → O
  after : Closed → O
  pending : ∀ {t c}, Red (L t) c → c ≠ z
  tag : ∀ {t u c}, Red (L t) c → Red (L u) c → Beta t u
  issue : ∀ {t b a}, Red (L t) (lam b) → Par b a →
    ¬ Safe k (lam b) S ∧ ∃ v y, Beta t v ∧
      sub (plug S) a = out y ∧ Path k 0 y (after v)

namespace Gate
variable (G : Gate k) {t u : Closed} {w c y : O}
def src (t : Closed) := app (G.L t) G.S

def Exit (t : Closed) (i : Nat) (w : O) :=
  (∃ d, Red (G.L t) d ∧ w = app d G.S) ∨
    ∃ v y e j, Beta t v ∧ w = out e ∧ j < i ∧
       Path k 0 y (G.after v) ∧ Path k j y e

theorem read (w₀ : Red (G.L t) c) (h : Path k i (app c G.S) w) :
    G.Exit t i w := by
  generalize e : app c G.S = v at h
  induction h generalizing c with
  | done => exact .inl ⟨_,w₀,e.symm⟩
  | zero a _ ih =>
    subst_vars
    cases a with
    | app l r =>
      have he := G.rigid r.plain
      subst_vars
      exact ih (w₀.trans (.step l.plain .refl)) rfl
    | root safe l r =>
      exact False.elim ((G.issue w₀ l.plain).1 safe)
  | pay a h ih =>
    subst_vars
    cases a with
    | app l r =>
      have he := G.rigid r
      subst_vars
      rcases ih (w₀.trans (.step l .refl)) rfl with v|⟨t',y,e,j,b,d,q,f,h⟩
      · exact .inl v
      · exact .inr ⟨t',y,e,j,b,d,by omega,f,h⟩
    | root l r =>
      have he := G.rigid r
      subst_vars
      obtain ⟨v,y,b,ey,f⟩ := (G.issue w₀ l).2
      rw [ey] at h
      obtain ⟨e,ew,d⟩ := keepOut h
      exact .inr ⟨v,y,e,_,b,ew,Nat.lt_succ_self _,f,d⟩

theorem advance (h : Meet k i (G.src t) (out y)) :
    ∃ v j, Beta t v ∧ j < i ∧ Meet k j (G.after v) y := by
  obtain ⟨w,a,b⟩ := h
  obtain ⟨_,w'⟩ := priced (k:=k) b
  obtain ⟨_,e,f⟩ := keepOut w'
  subst w
  rcases G.read .refl a with ⟨_,r,e⟩|⟨v,q,s,j,b',e,lt,d,w⟩
  · exact False.elim (G.pending r (T.app.inj e).1.symm)
  · have eq := (T.app.inj e).2
    subst s
    exact ⟨v,j,b',lt,(show Meet k _ q y from ⟨_,w,f.red⟩).left d.red⟩

theorem sync (h : Meet k i (G.src t) (G.src u)) :
    Beta t u ∨ ∃ v w j, Beta t v ∧ Beta u w ∧ j < i ∧
      Meet k j (G.after v) (G.after w) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,w'⟩ := priced (k:=k) b
  rcases G.read .refl a with ⟨c,r,e⟩|⟨v,q,s,j,b',e,lt,d,w⟩ <;>
    rcases G.read .refl w' with ⟨c',r',e'⟩|⟨v',q',s',j',b'',e',_,d',w''⟩
  · have eq := (T.app.inj (e.symm.trans e')).1
    subst c'
    exact .inl (G.tag r r')
  · exact False.elim (G.pending r (T.app.inj (e.symm.trans e')).1)
  · exact False.elim (G.pending r' (T.app.inj (e'.symm.trans e)).1)
  · have eq := (T.app.inj (e.symm.trans e')).2
    subst s'
    have m : Meet k j q q' := ⟨_,w,w''.red⟩
    exact .inr ⟨v,v',j,b',b'',lt,(m.left d.red).right d'⟩
end Gate

#print axioms Gate.sync

structure Setup (k : Mark) where
  g : Nat
  pos : 0 < g
  build : O → Closed
  W : Nat → Closed → O
  stop : ∀ t, W 0 t = ren some (build (W g t))
  next : ∀ r, r < g → ∃ G : Gate k, W (r+1) = G.src ∧ W r = G.after
  raw : Closed → Prop
  read : ∀ {i a b}, Meet k i (build a) (build b) →
    Meet k i a b ∨ ∃ e, raw e ∧ Meet k i a (wr g (ren some e))
  stock : Closed → Prop
  last : Closed → Prop
  f : Closed
  actual : ∀ x, Beta (app f x) (build (wr g (ren some x)))

namespace Setup
variable (s : Setup k) {t u x y : Closed} {r : Nat}
def Z (t : Closed) := s.build (s.W s.g t)
def F (x : Closed) := s.build (wr s.g (ren some x))

theorem march (b : r ≤ s.g) (h : Meet k i (s.W r t) (wr r (ren some x))) :
    ∃ v j, Beta t v ∧ j+r ≤ i ∧ Meet k j (s.Z v) x := by
  induction r generalizing i t with
  | zero =>
    rw [s.stop] at h
    exact ⟨_,i,.refl,Nat.le_refl _,unscope h⟩
  | succ r ih =>
    obtain ⟨G,src,after⟩ := s.next _ b
    rw [src] at h
    obtain ⟨v,j,e,d,w⟩ := G.advance h
    rw [← after] at w
    obtain ⟨a,p,f,q,l⟩ := ih (by omega) w
    exact ⟨a,p,e.trans f,by omega,l⟩

theorem together (b : r ≤ s.g) (h : Meet k i (s.W r t) (s.W r u)) :
    Beta t u ∨ ∃ v w j, Beta t v ∧ Beta u w ∧ j+r ≤ i ∧
      Meet k j (s.Z v) (s.Z w) := by
  induction r generalizing i t u with
  | zero =>
    rw [s.stop,s.stop] at h
    exact .inr ⟨_,_,i,.refl,.refl,Nat.le_refl _,unscope h⟩
  | succ r ih =>
    obtain ⟨G,src,after⟩ := s.next _ b
    rw [src] at h
    rcases G.sync h with a|⟨v,w,j,hv,hw,d,h⟩
    · exact .inl a
    rw [← after] at h
    rcases ih (by omega) h with a|⟨p,q,m,ep,eq,bm,b⟩
    · exact .inl (hv.trans (a.trans hw.symm))
    exact .inr ⟨p,q,m,hv.trans ep,hw.trans eq,by omega,b⟩

/-- All requirements beyond the local list and single pending command.
'rawToStock' is one-way at a literal end, not at arbitrary equivalent
spellings. No bound on a probe contact, or separation, is assumed. -/
structure Rules : Prop where
  dead : ∀ {t x}, s.last x → ¬ Beta (s.Z t) x
  rawToStock : ∀ {i t e}, s.raw e → Meet k i (s.Z t) e →
    ∃ x, s.stock x ∧ Meet k i (s.Z t) x
  step : ∀ {x}, s.stock x → ∃ y j, j < s.g ∧
    (s.stock y ∨ s.last y) ∧ Meet k j x (s.F y)
  openZ : ∀ t, Path k s.g (s.Z t) (s.F (s.Z t))
  lift : ∀ {i x y}, Path k i x y → Path k i (s.F x) (s.F y)

variable (d : s.Rules)
include d

theorem avoidAt (h : Meet k i (s.Z t) x) (e : s.stock x) : False := by
  induction i using Nat.strongRecOn generalizing t x with
  | ind i ih =>
    obtain ⟨y,j,lt,o,a⟩ := d.step e
    have b := h.triangle a
    rcases s.read b with c|⟨r,p,c⟩
    · obtain ⟨v,q,_,w,H⟩ := s.march (Nat.le_refl _) c
      rcases o with l|l
      · exact ih q (by omega) H l
      · exact d.dead l H.sound
    · obtain ⟨v,q,_,w,H⟩ := s.march (Nat.le_refl _) c
      obtain ⟨u,m,T⟩ := d.rawToStock p H
      exact ih q (by omega) T m

theorem avoid (e : s.stock x) : ¬ Beta (s.Z t) x := by
  intro h
  obtain ⟨_,q⟩ := complete (k:=k) h
  exact s.avoidAt d q e

theorem noRaw (e : s.raw x) (h : Meet k i (s.Z t) x) : False := by
  obtain ⟨_,w,u⟩ := d.rawToStock e h
  exact s.avoidAt d u w

theorem reflectAt (h : Meet k i (s.Z t) (s.Z u)) : Beta t u := by
  induction i using Nat.strongRecOn generalizing t u with
  | ind i ih =>
    rcases s.read h with c|⟨r,p,c⟩
    · rcases s.together (Nat.le_refl _) c with a|⟨v,w,j,b,e,f,q⟩
      · exact a
      have := s.pos
      exact b.trans ((ih j (by omega) q).trans e.symm)
    · obtain ⟨_,_,_,_,H⟩ := s.march (Nat.le_refl _) c
      exact False.elim (s.noRaw d p H)

theorem reflect (h : Beta (s.Z t) (s.Z u)) : Beta t u := by
  obtain ⟨_,q⟩ := complete (k:=k) h
  exact s.reflectAt d q

theorem count : Infinite s.f := by
  refine ⟨fun i => s.Z (witness i),fun i => ?_,fun i j h =>
    witnessDistinct i j (s.reflect d h)⟩
  exact (s.actual _).trans (d.openZ _).red.sound.symm

def iterate : Nat → Closed → Closed
  | 0, x => x
  | n+1, x => s.F (iterate n x)

theorem press (h : Meet k i (s.Z t) (s.iterate r x)) :
    ∃ v j, Beta t v ∧ j+r*s.g ≤ i ∧ Meet k j (s.Z v) x := by
  induction r generalizing i t with
  | zero => exact ⟨t,i,.refl,by simp,h⟩
  | succ r ih =>
    rw [iterate] at h
    rcases s.read h with c|⟨u,m,c⟩
    · obtain ⟨v,q,f,b,w⟩ := s.march (Nat.le_refl _) c
      obtain ⟨a,j,u,e,k⟩ := ih w
      exact ⟨a,j,f.trans u,by rw [Nat.succ_mul];omega,k⟩
    · obtain ⟨_,_,_,_,H⟩ := s.march (Nat.le_refl _) c
      exact False.elim (s.noRaw d m H)

/-- The lower bound holds for every beta spelling, even inside all powers. -/
theorem priceAt (a : Meet k j (s.Z t) x)
    (b : Meet k i x (s.iterate r x)) : r*s.g ≤ i := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    obtain ⟨v,m,_,u,c⟩ := s.press d (a.triangle b)
    exact (Nat.lt_or_ge i (r*s.g)).elim (fun h => ih m (by omega) c) id

theorem price (a : Beta (s.Z t) x) (b : Meet k i x (s.iterate r x)) :
    r*s.g ≤ i := by
  obtain ⟨_,m⟩ := complete (k:=k) a
  exact s.priceAt d m b

theorem attain (r : Nat) (t : Closed) : Path k (r*s.g) (s.Z t) (s.iterate r (s.Z t)) := by
  induction r with
  | zero => rw [Nat.zero_mul]; exact .done
  | succ r ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (d.openZ t).add (d.lift ih)

#print axioms count
#print axioms price
#print axioms attain
end Setup

#print axioms toll
#print axioms Meet.triangle
end PaidMarker


```
