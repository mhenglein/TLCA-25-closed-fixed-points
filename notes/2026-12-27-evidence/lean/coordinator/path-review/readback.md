# readback.lean

Historical Lean input for coordinator/path-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Does protecting only one side of the machine join preserve
   arbitrary height readings backwards, under every closing context?
   Reuse the two-component specialization rectangle, then take both
   markers to be B. The concrete decoder, list and join are ordinary. -/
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


/- Closure under any finite term context, allowing zero or many uses. -/

variable {U V X Y Z D E : Closed} {h : Nat}

def use (c : T Unit) (t : Closed) := sub (fun _ => t) c

theorem putFree (r : Free k X Y) (c : T Unit) : Free k (use c X) (use c Y) :=
  (Free.self k c).subst (fun _ => r)

theorem putPath (r : Path k i X Y) (c : T Unit) : Path k i (use c X) (use c Y) := by
  induction r with
  | done => exact .done
  | zero a _ ih => exact .zero (putFree a c) ih
  | pay a _ ih => exact .pay ((Par.refl c).subst (fun _ => a)) ih

theorem putRed (r : Red X Y) (c : T Unit) : Red (use c X) (use c Y) :=
  r.map (f := use c) (fun d => (Par.refl c).subst (fun _ => d))

theorem context (r : Meet k i X Y) (c : T Unit) : Meet k i (use c X) (use c Y) := by
  obtain ⟨_,u,v⟩ := r
  exact ⟨_,putPath u c,putRed v c⟩

theorem times (r : Meet k 0 X Y) (G : Closed) : Meet k 0 (app G X) (app G Y) := by
  obtain ⟨z,u,v⟩ := r
  suffices Path k 0 (app G X) (app G z) from ⟨_,this,.app .refl v⟩
  clear v
  generalize e : 0 = i at u ⊢
  induction u with
  | done => exact .done
  | zero a _ ih => exact .zero (.app (.self _ _) a) (ih e)
  | pay => cases e

def it (G : Closed) : Nat → Closed → Closed
  | 0, x => x
  | i+1, x => app G (it G i x)

theorem iterates (r : Meet k 0 (app D X) X) (h : Nat) :
    Meet k 0 (it D h X) X := by
  induction h with
  | zero => exact ⟨_,.done,.refl⟩
  | succ h ih => exact (times ih D).triangle r

def bmark (b : Closed) : Mark := ⟨b,b⟩

theorem saveBottom (n : Rigid D) (v : Free (bmark D) (app D D) Z) :
    Z = app D D := by
  have all {x y : Closed} (u : Free (bmark D) (app x y) Z) (l : x = D) (r : y = D) :
      Z = app D D := by
    cases u with
    | app f g =>
      subst x y
      rw [n f.plain,n g.plain]
    | root s _ _ =>
      have a : ∀ t : Closed, t = D → Beta (sub var t) D := by
        intro t e
        rw [subId,e]
        exact .refl
      exact (s var (a _ l) (a _ r)).elim
  exact all v rfl rfl

abbrev Field := Closed → Closed

inductive Reading (B : Closed) (F : Field → Prop) : Nat → Closed → Prop where
  | bottom : Reading B F 0 (app B B)
  | layer {i : Nat} {f : Field} {z : Closed} :
      F f → Reading B F i z → Reading B F (i+1) (f z)

def exterior (B : Closed) (F : Field → Prop) :=
  ∀ {f x y}, F f → Free (bmark B) (f x) y →
    ∃ g z, F g ∧ Free (bmark B) x z ∧ y = g z

variable {F : Field → Prop}
theorem retain (e : exterior D F) (n : Rigid D) (w : Reading D F i X)
    (r : Free (bmark D) X Y) : Reading D F i Y := by
  induction w generalizing Y with
  | bottom => rw [saveBottom n r]; exact .bottom
  | layer a _ ih =>
    obtain ⟨_,_,p,q,rfl⟩ := e a r
    exact .layer p (ih q)

theorem retainAll (e : exterior D F) (n : Rigid D) (w : Reading D F i X)
    (r : Path (bmark D) 0 X Y) : Reading D F i Y := by
  generalize k : 0 = j at r
  induction r with
  | done => exact w
  | zero a _ ih => exact ih (retain e n w a) k
  | pay => cases k

def Attain (B : Closed) (F : Field → Prop) (i : Nat) (x : Closed) :=
  ∃ z, Red x z ∧ Reading B F i z

theorem transfer (e : exterior D F) (n : Rigid D)
    (r : Meet (bmark D) 0 X Y) (w : Attain D F i X) : Attain D F i Y := by
  obtain ⟨_,u,v⟩ := r
  obtain ⟨_,f,g⟩ := w
  obtain ⟨_,s,t⟩ := u.rectangle f
  exact ⟨_,v.trans t,retainAll e n g s⟩

theorem machine (e : exterior D F) (n : Rigid D)
    (left : Red X Z) (right : Path (bmark D) 0 (app E X) Z) (c : T Unit)
    (w : Attain D F i (use c (it E h X))) : Attain D F i (use c X) :=
  transfer e n (context (iterates ⟨_,right,left⟩ h) c) w

/-- The guard hypothesis is just the old field bound below the
    first printed height. Its endpoint may be the threshold itself. -/
theorem exclude (e : exterior D F) (n : Rigid D) (field : Field)
    (bound : ∀ j, j ≤ i → Attain D F j (field X) →
      ∃ l, l < j ∧ Attain D F l X)
    (r : Meet (bmark D) 0 X (field X)) :
    ¬ Attain D F i X := by
  suffices ∀ j, j ≤ i → ¬ Attain D F j X from this i (Nat.le_refl _)
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro h w
    obtain ⟨l,a,p⟩ := bound j h (transfer e n r w)
    exact ih l a (Nat.le_trans (Nat.le_of_lt a) h) p

#print axioms machine
#print axioms exclude
end PaidMarker

#eval Lean.versionString
#print FrontierResearch.Rigid
#print PaidMarker.Safe
#print PaidMarker.exterior
#print PaidMarker.Meet
#print PaidMarker.Attain
#print PaidMarker.Reading
#check @PaidMarker.Path.rectangle
#check @PaidMarker.transfer
#check @PaidMarker.machine
#check @PaidMarker.exclude
#print axioms PaidMarker.Path.rectangle

```
