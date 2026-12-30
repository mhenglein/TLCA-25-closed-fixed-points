# LocksRead.lean

Historical Lean input for coordinator/key-command-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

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


local infixl:70 " ⬝ " => T.app
def pk (m n : T A) := lam (var none ⬝ ren some m ⬝ ren some n)
def fst : T A := lam (lam (var (some none)))

theorem pkSub (s : A → T B) (m n : T A) :
    sub s (pk m n) = pk (sub s m) (sub s n) := by
  simp only [pk,sub,up,subRen,renSub]

theorem getKey (m n : T A) : Beta (pk m n ⬝ fst) m := by
  apply Beta.trans Beta.root
  simp only [sub,plug,cancel]
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  change Beta (sub (plug n) (ren some m)) m
  rw [cancel]
  exact .refl

def extract (p : Closed) : Closed :=
  lam (ren some p ⬝ (var none ⬝ fst))

theorem direct (p : Closed) (c y : O) :
    Beta (ren some (extract p) ⬝ pk c y) (ren some p ⬝ c) := by
  unfold extract
  rw [ren]
  apply Beta.trans Beta.root
  have e : ren (Option.map (some : Empty → Option Empty)) (ren some p) =
      ren some (ren some p) := by
    rw [renRen,renRen]
    rfl
  change Beta (sub (plug (pk c y)) (ren (Option.map some) (ren some p) ⬝
    (var none ⬝ fst))) _
  rw [e,sub,cancel]
  exact .app .refl (getKey c y)

def insert : Option Empty → Option (Option Empty)
  | none => none
  | some x => nomatch x

def ready (c : O) (payload : T (Option (Option Empty))) : O :=
  lam (var (some none) ⬝ pk (ren insert c) payload)

theorem pick (t : Closed) (c : O) :
    sub (up (plug t)) (ren insert c) = c := by
  rw [subRen]
  have e : (fun i => up (plug t) (insert i)) = var := by
    funext i
    cases i with
    | none => rfl
    | some x => exact nomatch x
  rw [e,subId]

theorem paid {b p : Closed} {c : O} (h : Beta (lam (ren some p ⬝ c)) b)
    (u : T (Option (Option Empty))) :
    ¬ Safe ⟨b,b⟩ (ready c u) (ren some b) := by
  intro s
  apply s (plug (extract p)) _ (by rw [cancel]; exact .refl)
  rw [ready,sub,sub,pkSub,pick]
  exact (Beta.lam (direct _ _ _)).trans h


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

theorem packet (h : Meet k i (pk c x) (pk d y)) : Beta c d ∧ Meet k i x y := by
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
  exact ⟨(unscope (show Meet k _ _ _ from ⟨_,m,n.red⟩)).sound,unscope ⟨_,v,w.red⟩⟩

theorem notI (h : Beta (pk c x) ident) : False := by
  obtain ⟨_,a,r⟩ := churchRosser.mp h
  rw [Rigid.eq (rigidLam (rigidSpine none 0)) r] at a
  obtain ⟨_,l⟩ := priced (k := ⟨c,c⟩) a
  obtain ⟨_,e,s⟩ := binder l
  cases e
  obtain ⟨_,_,e,_⟩ := two s
  cases e

/-- Literal prints, including all unrolled fronts and defaults.
    Only the key class under study is subject to the budget. -/
structure Row (b : Closed) where
  key : Closed
  gate : Gate ⟨b,b⟩
  exactArg : gate.S = ren some b
  build : Closed → O → Closed
  finish : ∀ t, gate.after t = ren some (pk key (build key (gate.src t)))
  raw : Closed → Prop
  read : ∀ {i a c d w}, Meet ⟨b,b⟩ i (build c a) (build d w) →
    Meet ⟨b,b⟩ i a w ∨ ∃ e, raw e ∧ Meet ⟨b,b⟩ i a (out (ren some e))
  stock : Closed → Prop
  delivers : ∀ {e}, raw e →
    Path ⟨b,b⟩ 0 e ident ∨ ∃ d x, Path ⟨b,b⟩ 0 e (pk d x) ∧ (Beta key d → stock x)
  f : Closed
  actual : ∀ x, Beta (app f x) (build key (out (ren some (pk key x))))

namespace Row
variable (s : Row b)
def Z (t : Closed) := s.build s.key (s.gate.src t)
def F (d x : Closed) := s.build d (out (ren some (pk d x)))


structure Rules : Prop where
  push : ∀ {x}, s.stock x → ∃ d y, s.stock y ∧ Meet ⟨b,b⟩ 0 x (s.F d y)
  openZ : ∀ t, Path ⟨b,b⟩ 1 (s.Z t) (s.F s.key (s.Z t))
  lift : ∀ {i c x y}, Path ⟨b,b⟩ i x y → Path ⟨b,b⟩ i (s.F c x) (s.F c y)

theorem readOld (a : Meet ⟨b,b⟩ i (s.gate.src t) (out (ren some (pk d x)))) :
    ∃ v j, Beta t v ∧ j < i ∧ Beta s.key d ∧ Meet ⟨b,b⟩ j (s.Z v) x := by
  obtain ⟨v,j,e,l,w⟩ := s.gate.advance a
  rw [s.finish] at w
  obtain ⟨p,q⟩ := packet (unscope w)
  exact ⟨_,_,e,l,p,q⟩

theorem readRaw {e : Closed} (r : s.raw e)
    (a : Meet ⟨b,b⟩ i (s.gate.src t) (out (ren some e))) :
    ∃ v j y, j < i ∧ s.stock y ∧ Meet ⟨b,b⟩ j (s.Z v) y := by
  obtain ⟨v,j,_,l,w⟩ := s.gate.advance a
  rw [s.finish] at w
  have q := unscope w
  rcases s.delivers r with stop|⟨d,x,g,z⟩
  · exact (notI (q.right stop).sound).elim
  obtain ⟨u,h⟩ := packet (q.right g)
  exact ⟨_,_,_,l,z u,h⟩

variable {s : Row b} (r : s.Rules)
include r

theorem avoidAt (h : Meet ⟨b,b⟩ i (s.Z t) x) (g : s.stock x) : False := by
  induction i using Nat.strongRecOn generalizing t x with
  | ind i ih =>
    obtain ⟨_,_,p,l⟩ := r.push g
    have q := h.triangle l
    rw [Nat.add_zero] at q
    rcases s.read q with a|⟨_,e,w⟩
    · obtain ⟨_,_,_,j,_,z⟩ := s.readOld a
      exact ih _ j z p
    · obtain ⟨_,_,_,j,p,z⟩ := s.readRaw e w
      exact ih _ j z p

theorem avoid (g : s.stock x) (h : Beta (s.Z t) x) : False := by
  obtain ⟨_,q⟩ := complete (k := ⟨b,b⟩) h
  exact avoidAt r q g

theorem reflectAt (h : Meet ⟨b,b⟩ i (s.Z t) (s.Z u)) : Beta t u := by
  induction i using Nat.strongRecOn generalizing t u with
  | ind i ih =>
    rcases s.read h with a|⟨_,e,w⟩
    · rcases s.gate.sync a with p|⟨_,_,_,p,q,d,v⟩
      · exact p
      rw [s.finish,s.finish] at v
      exact p.trans ((ih _ d (packet (unscope v)).2).trans q.symm)
    · obtain ⟨_,_,_,_,p,z⟩ := s.readRaw e w
      exact (avoidAt r z p).elim

theorem reflect (h : Beta (s.Z t) (s.Z u)) : Beta t u := by
  obtain ⟨_,q⟩ := complete (k := ⟨b,b⟩) h
  exact reflectAt r q

theorem count : Infinite s.f := by
  refine ⟨fun i => s.Z (witness i),fun i => ?_,fun i j h =>
    witnessDistinct i j (reflect r h)⟩
  exact (s.actual _).trans (r.openZ _).red.sound.symm

def iterate (s : Row b) : Nat → Closed → Closed
  | 0, x => x
  | n+1, x => s.F s.key (s.iterate n x)

theorem press (h : Meet ⟨b,b⟩ i (s.Z t) (s.iterate j x)) :
    ∃ v l, Beta t v ∧ l+j ≤ i ∧ Meet ⟨b,b⟩ l (s.Z v) x := by
  induction j generalizing i t with
  | zero => exact ⟨t,i,.refl,by simp,h⟩
  | succ j ih =>
    rw [iterate] at h
    rcases s.read h with a|⟨_,e,w⟩
    · obtain ⟨_,_,p,u,_,z⟩ := s.readOld a
      obtain ⟨_,_,q,v,l⟩ := ih z
      exact ⟨_,_,p.trans q,by omega,l⟩
    · obtain ⟨_,_,_,_,p,z⟩ := s.readRaw e w
      exact (avoidAt r z p).elim

theorem priceAt {l : Nat} (a : Meet ⟨b,b⟩ l (s.Z t) x)
    (w : Meet ⟨b,b⟩ i x (s.iterate j x)) : j ≤ i := by
  induction l using Nat.strongRecOn generalizing t with
  | ind l ih =>
    obtain ⟨_,_,_,p,h⟩ := press r (a.triangle w)
    exact (Nat.lt_or_ge i j).elim (fun k => ih _ (by omega) h) id

theorem price (a : Beta (s.Z t) x) (w : Meet ⟨b,b⟩ i x (s.iterate j x)) : j ≤ i := by
  obtain ⟨_,h⟩ := complete (k := ⟨b,b⟩) a
  exact priceAt r h w

theorem attain (j : Nat) (t : Closed) : Path ⟨b,b⟩ j (s.Z t) (s.iterate j (s.Z t)) := by
  induction j with
  | zero => exact .done
  | succ j ih =>
    have h := (r.openZ t).add (r.lift (c := s.key) ih)
    rw [Nat.add_comm] at h
    exact h

#print axioms paid
#print axioms avoid
#print axioms count
#print axioms price
#print axioms attain
end Row
end PaidMarker
#eval Lean.versionString
open PaidMarker
#print Gate
#print Row
#print Row.Rules
#print FrontierResearch.Infinite
#check @paid
#check @Gate.sync
#check @Gate.advance
#check @Row.reflect
#check @Row.avoid
#check @Row.count
#check @Row.price
#check @Row.attain
#print axioms Row.reflect
#print axioms Gate.sync
#print axioms Gate.advance

```
