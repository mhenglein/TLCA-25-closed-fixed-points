"""Lean stdin test of depth under arbitrary divergence, copying and erasure."""
print(r"""import FrontierResearch.Relevant
import FrontierResearch.FiniteSections.Live
import FrontierResearch.OpenLabels.Fill
open FrontierResearch FrontierResearch.T FrontierResearch.Bohm FrontierResearch.Factor
open FrontierResearch.Recurrence
set_option autoImplicit false
namespace Heads
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {a b c d e f m n p q : T A} {i j : Nat}

-- An open input that cannot give a binder at any closed substitution.
def Blocked (m : T A) := ∀ (s : A → Closed) b, ¬Red (sub s m) (lam b)
theorem Blocked.substitute (h : Blocked m) (s : A → T B) : Blocked (sub s m) := by
  intro t b k
  rw [subSub] at k
  exact h _ _ k
theorem Blocked.rename (h : Blocked m) (f : A → B) : Blocked (ren f m) := by
  intro t b k
  rw [subRen] at k
  exact h _ _ k
theorem Blocked.advance (h : Blocked m) (p : Red m n) : Blocked n :=
  fun t _ k => h _ _ ((Probes.subRed t p).trans k)

theorem notVar (x : A) : ¬ Blocked (var x) :=
  fun h => h (fun _ => ident) _ .refl
theorem notLam (b : T (Option A)) : ¬ Blocked (lam b) :=
  fun h => h (fun _ => ident) _ .refl


def eater : T A := lam (lam (var (some none) ·ₗ var (some none)))
def test : T A := lam (eater ·ₗ eater)

theorem again (x : T A) : Red (test ·ₗ x) test :=
  .step (.root (.refl _) (.refl _)) (.step (.root (.refl _) (.refl _)) .refl)

def stack (m : T A) : List (T A) → T A
  | [] => m
  | x::xs => stack (m ·ₗ x) xs

theorem stackRed (h : Red m n) (xs : List (T A)) :
    Red (stack m xs) (stack n xs) := by
  induction xs generalizing m n with
  | nil => exact h
  | cons _ _ ih => exact ih (h.app .refl)

theorem repeatTest (xs : List (T A)) : Red (stack test xs) test := by
  induction xs with
  | nil => exact .refl
  | cons x xs ih => exact (stackRed (again x) xs).trans ih

def Defeated (m : T A) :=
  ∃ (s : A → Closed) (xs : List Closed), ∀ b, ¬Red (stack (sub s m) xs) (lam b)

theorem Blocked.bad (h : Blocked m) : Defeated m := ⟨fun _ => ident,[],h _⟩
theorem testWins : ¬Defeated (test : T A) := by
  rintro ⟨_,xs,h⟩
  exact h _ (repeatTest xs)
theorem Defeated.head (h : Defeated (m ·ₗ n)) : Defeated m := by
  obtain ⟨s,xs,k⟩ := h
  exact ⟨s,sub s n :: xs,k⟩
theorem Defeated.body {b : T (Option A)} (h : Defeated (lam b)) : Defeated b := by
  obtain ⟨s,xs,k⟩ := h
  cases xs with
  | nil => exact (k _ .refl).elim
  | cons x xs =>
    refine ⟨fun v => sub (plug x) (up s v),xs,?_⟩
    intro d p
    apply k d
    rw [stack,sub]
    apply Red.trans (stackRed (.step (.root (.refl _) (.refl _)) .refl) xs)
    rw [subSub]
    exact p

-- n counts the minimum further protective brackets on any route to a change.
-- First reading: replace immediate brackets by test. Second: actual.
-- Third: change only bottom blocks. In fixed mode, replace them by Omega.

-- Optional strengthening for the single-input result.
def Replacement (fixed : Bool) (w : T A) :=
  Blocked w ∧ (fixed = true → w = Probes.loopZero)

variable {fixed : Bool}

theorem Replacement.rename (h : Replacement fixed m) (g : A → B) :
    Replacement fixed (ren g m) :=
  ⟨h.1.rename g,fun k => by rw [h.2 k]; rfl⟩
theorem Replacement.substitute (h : Replacement fixed m) (s : A → T B) :
    Replacement fixed (sub s m) :=
  ⟨h.1.substitute s,fun k => by rw [h.2 k]; rfl⟩

inductive Paint (fixed : Bool) : {A : Type} → Nat → T A → T A → T A → Prop where
  | v {A : Type} {i : Nat} (x : A) : Paint fixed i (var x) (var x) (var x)
  | ap {A : Type} {i : Nat} {a b c d e f : T A} :
      Paint fixed i a b c → Paint fixed i d e f → Paint fixed i (a ·ₗ d) (b ·ₗ e) (c ·ₗ f)
  | abs {A : Type} {i : Nat} {a b c : T (Option A)} :
      Paint fixed i a b c → Paint fixed i (lam a) (lam b) (lam c)
  | frame {A : Type} {i : Nat} {a b c : T A} :
      Paint fixed (i-1) a b c → Blocked a → Paint fixed i test b c
  | base {A : Type} {a b c w : T A} :
      Paint fixed 0 a b c → Blocked a → Blocked b → Replacement fixed w → Paint fixed 0 test b w

theorem Paint.weaken (h : Paint fixed i a b c) (k : j ≤ i) : Paint fixed j a b c := by
  induction h generalizing j with
  | v => exact .v _
  | ap _ _ l r => exact .ap (l k) (r k)
  | abs _ ih => exact .abs (ih k)
  | frame _ z ih => exact .frame (ih (by omega)) z
  | base l z v t =>
    have := Nat.eq_zero_of_le_zero k
    subst j
    exact .base l z v t

theorem Paint.rename (h : Paint fixed i a b c) (g : A → B) :
    Paint fixed i (ren g a) (ren g b) (ren g c) := by
  induction h generalizing B with
  | v => exact .v _
  | ap _ _ l r => exact .ap (l _) (r _)
  | abs _ ih => exact .abs (ih _)
  | frame _ z ih => exact .frame (ih g) (z.rename g)
  | base _ z v q ih => exact .base (ih g) (z.rename g) (v.rename g) (q.rename g)

theorem Paint.substitute (h : Paint fixed i a b c) {r s t : A → T B}
    (k : ∀ x, Paint fixed i (r x) (s x) (t x)) :
    Paint fixed i (sub r a) (sub s b) (sub t c) := by
  induction h generalizing B with
  | v => exact k _
  | ap _ _ l u => exact .ap (l k) (u k)
  | abs _ ih =>
    apply Paint.abs
    apply ih
    rintro (_|x)
    · exact .v _
    · exact (k x).rename some
  | frame _ z ih =>
    exact .frame (ih (fun x => (k x).weaken (by omega))) (z.substitute r)
  | base _ z v q ih => exact .base (ih k) (z.substitute r) (v.substitute s) (q.substitute t)

theorem Paint.binder {v : T (Option A)} (h : Paint fixed i a (lam v) c) :
    ∃ u w, a = lam u ∧ c = lam w ∧ Paint fixed i u v w := by
  suffices s : ∀ {B : Type} {j : Nat} {e m n : T B}, Paint fixed j e m n →
      ∀ b, m = lam b → ∃ u w, e = lam u ∧ n = lam w ∧ Paint fixed j u b w from s h v rfl
  intro B j e m n t
  induction t with
  | v | ap => intro _ p; cases p
  | abs g => intro _ p; cases p; exact ⟨_,_,rfl,rfl,g⟩
  | frame _ z ih | base _ z _ _ ih =>
    intro b p
    obtain ⟨u,_,rfl,_⟩ := ih b p
    exact (notLam _ z).elim

theorem Paint.follow (h : Paint fixed i a b c) (p : Par b d) :
    ∃ u v, Par a u ∧ Par c v ∧ Paint fixed i u d v := by
  induction h with
  | v => cases p; exact ⟨_,_,.var _,.var _,.v _⟩
  | abs _ ih =>
    cases p with
    | lam p =>
      obtain ⟨_,_,l,r,k⟩ := ih p
      exact ⟨_,_,.lam l,.lam r,.abs k⟩
  | ap x _ ih jh =>
    cases p with
    | app p q =>
      obtain ⟨_,_,l,r,k⟩ := ih p
      obtain ⟨_,_,s,t,w⟩ := jh q
      exact ⟨_,_,.app l s,.app r t,.ap k w⟩
    | root p q =>
      obtain ⟨_,_,rfl,rfl,_⟩ := x.binder
      obtain ⟨_,_,l,r,k⟩ := ih (.lam p)
      obtain ⟨_,_,rfl,rfl,d⟩ := k.binder
      obtain ⟨_,_,s,t,w⟩ := jh q
      cases l with
      | lam l =>
        cases r with
        | lam r =>
          refine ⟨_,_,.root l s,.root r t,d.substitute ?_⟩
          rintro (_|z)
          · exact w
          · exact .v _
  | frame _ z ih =>
    obtain ⟨_,_,l,r,k⟩ := ih p
    exact ⟨_,_,.refl _,r,.frame k (z.advance (.step l .refl))⟩
  | base _ z y t ih =>
    obtain ⟨_,_,l,_,k⟩ := ih p
    exact ⟨_,_,.refl _,.refl _,.base k (z.advance (.step l .refl))
      (y.advance (.step p .refl)) t⟩

theorem Paint.path (h : Paint fixed i a b c) (p : Red b d) :
    ∃ u v, Red a u ∧ Red c v ∧ Paint fixed i u d v := by
  induction p generalizing a c with
  | refl => exact ⟨_,_,.refl,.refl,h⟩
  | step p _ ih =>
    obtain ⟨_,_,l,r,k⟩ := h.follow p
    obtain ⟨_,_,x,y,w⟩ := ih k
    exact ⟨_,_,.step l x,.step r y,w⟩

-- Changes at depth at least i, counting only right application edges.
inductive Cut (fixed : Bool) : {A : Type} → Nat → T A → T A → Prop where
  | v {A : Type} {i : Nat} (x : A) : Cut fixed i (var x) (var x)
  | ap {A : Type} {i : Nat} {a b c d : T A} :
      Cut fixed i a b → Cut fixed (i-1) c d → Cut fixed i (a ·ₗ c) (b ·ₗ d)
  | abs {A : Type} {i : Nat} {a b : T (Option A)} :
      Cut fixed i a b → Cut fixed i (lam a) (lam b)
  | change {A : Type} {a b : T A} : Blocked a → Replacement fixed b → Cut fixed 0 a b

theorem Cut.weaken (h : Cut fixed i a b) (k : j ≤ i) : Cut fixed j a b := by
  induction h generalizing j with
  | v => exact .v _
  | ap _ _ l r => exact .ap (l (by omega)) (r (by omega))
  | abs _ ih => exact .abs (ih k)
  | change u v =>
    have := Nat.eq_zero_of_le_zero k
    subst j
    exact .change u v

theorem Paint.depth (h : Paint fixed i a b c) :
    Cut fixed i b c ∧ (Defeated a → Cut fixed (i+1) b c) := by
  induction h with
  | v => exact ⟨.v _,fun _ => .v _⟩
  | abs _ ih => exact ⟨.abs ih.1,fun e => .abs (ih.2 e.body)⟩
  | ap _ _ l r =>
    exact ⟨.ap l.1 (r.1.weaken (by omega)),
      fun e => .ap (l.2 e.head) r.1⟩
  | frame _ z ih =>
    exact ⟨(ih.2 z.bad).weaken (by omega),fun e => (testWins e).elim⟩
  | base _ _ z y => exact ⟨.change z y,fun e => (testWins e).elim⟩

theorem exterior (h : Paint fixed i a b c) (p : Red b d) :
    ∃ u v, Red c v ∧ Paint fixed i u d v ∧ Cut fixed i d v := by
  obtain ⟨_,_,_,q,t⟩ := h.path p
  exact ⟨_,_,q,t,t.depth.1⟩

theorem Paint.plain (i : Nat) (a : T A) : Paint fixed i a a a := by
  induction a with
  | var => exact .v _
  | lam _ ih => exact .abs ih
  | app _ _ l r => exact .ap l r

theorem allContexts (h : Paint fixed i a b c) (t : T (Option A))
    (p : Red (sub (plug b) t) d) :
    ∃ u v, Red (sub (plug c) t) v ∧ Paint fixed i u d v ∧ Cut fixed i d v := by
  apply exterior ((Paint.plain (fixed:=fixed) i t).substitute (r:=plug a) _) p
  rintro (_|x)
  · exact h
  · exact .v _

-- The row system may have mixed arities, including arity zero. The
-- alternative first reading of a template need not have a saturated head.
inductive Prefix : {A : Type} → T A → Prop where
  | last {A : Type} {a : T A} : Blocked a → Prefix a
  | abs {A : Type} {b : T (Option A)} : Prefix b → Prefix (lam b)

inductive Start (fixed : Bool) : {A : Type} → T A → T A → Prop where
  | last {A : Type} {a b : T A} : Blocked a → Replacement fixed b → Start fixed a b
  | abs {A : Type} {a b : T (Option A)} : Start fixed a b → Start fixed (lam a) (lam b)

theorem initial (p : Start fixed m n) : ∃ u, Paint fixed 0 u m n := by
  induction p with
  | last z a => exact ⟨_,.base (Paint.plain 0 _) z z a⟩
  | abs _ ih =>
    obtain ⟨_,v⟩ := ih
    exact ⟨_,.abs v⟩

theorem addLayer (q : Prefix m) {s t : A → T B}
    (h : ∀ x, ∃ u, Paint fixed i u (s x) (t x)) :
    ∃ u, Paint fixed (i+1) u (sub s m) (sub t m) := by
  induction q generalizing B with
  | @last A m z =>
    let f := fun x => Classical.choose (h x)
    exact ⟨_,.frame ((Paint.plain i m).substitute (r:=f)
      (fun x => Classical.choose_spec (h x))) (z.substitute f)⟩
  | abs _ ih =>
    have e : ∀ x, ∃ u, Paint fixed i u (up s x) (up t x) := by
      rintro (_|x)
      · exact ⟨_,.v _⟩
      · obtain ⟨_,v⟩ := h x
        exact ⟨_,v.rename some⟩
    obtain ⟨_,l⟩ := ih e
    exact ⟨_,.abs l⟩

def power (H : A → T A) (X : A → T B) : Nat → A → T B
  | 0 => X
  | i+1 => fun x => sub (power H X i) (H x)

theorem iterate {H : A → T A} {X Y : A → T B}
    (h : ∀ x, Prefix (H x)) (p : ∀ x, Start fixed (X x) (Y x)) (n : Nat) (x : A) :
    ∃ u, Paint fixed n u (power H X n x) (power H Y n x) := by
  induction n generalizing x with
  | zero => exact initial (p _)
  | succ _ ih => exact addLayer (h x) ih

theorem allRows {H : A → T A} {X Y : A → T B}
    (h : ∀ x, Prefix (H x)) (p : ∀ x, Start fixed (X x) (Y x))
    (n : Nat) (t : T A) {v : T B} (r : Red (sub (power H X n) t) v) :
    ∃ u w, Red (sub (power H Y n) t) w ∧ Paint fixed n u v w ∧ Cut fixed n v w := by
  let f := fun x => Classical.choose (iterate h p n x)
  apply exterior ((Paint.plain n t).substitute (r:=f) _) r
  exact fun x => Classical.choose_spec (iterate h p n x)

-- An unguarded comparison can be followed with depth zero in reverse.
theorem Cut.reverse (h : Cut fixed i a b) : ∃ u, Paint false 0 u b a := by
  induction h with
  | v => exact ⟨_,.v _⟩
  | ap _ _ l r =>
    obtain ⟨_,u⟩ := l
    obtain ⟨_,v⟩ := r
    exact ⟨_,.ap u v⟩
  | abs _ ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,.abs u⟩
  | change m n =>
    exact ⟨_,.base (Paint.plain _ _) n.1 n.1 ⟨m,fun k => by cases k⟩⟩

theorem Cut.blocks (h : Cut fixed i a b) (z : Blocked a) : Blocked b := by
  intro s m p
  obtain ⟨_,t⟩ := h.reverse
  have f := t.substitute (fun x => Paint.plain 0 (s x))
  obtain ⟨_,_,r,g,_⟩ := exterior f p
  obtain ⟨_,_,_,e,_⟩ := g.binder
  rw [e] at r
  exact z _ _ r

open Relevant
theorem Cut.names {x : A} (h : Cut true i a b) (u : Uses x b) : Uses x a := by
  induction h with
  | v => exact u
  | ap _ _ l r => exact Or.imp l r u
  | abs _ ih => exact ih u
  | change _ z =>
    rw [z.2 rfl] at u
    rcases u with (h|h) <;> rcases h with (h|h) <;> cases h

inductive Layout : Type → Type 1 where
  | stop {A : Type} : Layout A
  | v {A : Type} : A → Layout A
  | ap {A : Type} : Layout A → Layout A → Layout A
  | abs {A : Type} : Layout (Option A) → Layout A

-- k bounds the number of right application edges in the layout.
-- Any normality and occurrence restrictions can be added afterwards.
inductive Has : {A : Type} → Nat → Layout A → T A → Prop where
  | stop {A : Type} {i : Nat} {a : T A} :
      Blocked a → (∀ x, ¬ Uses x a) → Has i .stop a
  | v {A : Type} {i : Nat} (x : A) : Has i (.v x) (var x)
  | ap {A : Type} {i : Nat} {a b : T A} {t u : Layout A} :
      Has (i+1) t a → Has i u b → Has (i+1) (.ap t u) (a ·ₗ b)
  | abs {A : Type} {i : Nat} {a : T (Option A)} {t : Layout (Option A)} :
      Has i t a → Has i (.abs t) (lam a)

theorem Cut.exact {t : Layout A} (h : Cut true i a b) (p : Has i t a) : Has i t b := by
  induction p with
  | stop z w => exact .stop (h.blocks z) (fun x u => w x (h.names u))
  | v =>
    cases h with
    | v => exact .v _
    | change u => exact (notVar _ u).elim
  | ap _ _ l r =>
    cases h with
    | ap s t => exact .ap (l s) (r t)
  | abs _ ih =>
    cases h with
    | abs a => exact .abs (ih a)
    | change u => exact (notLam _ u).elim

theorem sameLayout {H : A → T A} {X Y : A → T B}
    (h : ∀ x, Prefix (H x)) (p : ∀ x, Start true (X x) (Y x))
    (n : Nat) (t : T A) {v : T B} (r : Red (sub (power H X n) t) v)
    {u : Layout B} (l : Has n u v) :
    ∃ w, Red (sub (power H Y n) t) w ∧ Has n u w := by
  obtain ⟨_,_,d,_,c⟩ := allRows h p n t r
  exact ⟨_,d,c.exact l⟩

theorem Paint.blocked (h : Paint fixed i a b c) (z : Blocked a) : Blocked b := by
  intro s m p
  obtain ⟨_,_,r,_,g⟩ := (h.substitute (fun x => Paint.plain i (s x))).path p
  obtain ⟨_,_,e,_⟩ := g.binder
  rw [e] at r
  exact z _ _ r

theorem Cut.reflect (h : Cut fixed i a b) (k : ¬Blocked a) : ¬Blocked b := by
  obtain ⟨_,u⟩ := h.reverse
  exact fun z => k (u.depth.1.blocks z)

-- Count only operands on a blocked spine. Applications with a
-- variable head cost nothing, at any arity and under any local binder.
inductive Ranked : {A : Type} → Nat → Layout A → T A → Prop where
  | stop {A : Type} {i : Nat} {a : T A} :
      Blocked a → (∀ x, ¬ Uses x a) → Ranked i .stop a
  | v {A : Type} {i : Nat} (x : A) : Ranked i (.v x) (var x)
  | ap {A : Type} {i : Nat} {a b : T A} {t u : Layout A} :
      Blocked a → Ranked (i+1) t a → Ranked i u b → Ranked (i+1) (.ap t u) (a ·ₗ b)
  | free {A : Type} {i : Nat} {a b : T A} {t u : Layout A} :
      (¬Blocked (a ·ₗ b)) → Ranked i t a → Ranked i u b → Ranked i (.ap t u) (a ·ₗ b)
  | abs {A : Type} {i : Nat} {a : T (Option A)} {t : Layout (Option A)} :
      Ranked i t a → Ranked i (.abs t) (lam a)

theorem Paint.ranked (h : Paint true i e m c) :
    ∀ {j : Nat} {t : Layout A}, (j ≤ i ∨ (j ≤ i+1 ∧ Defeated e ∧ Blocked m)) →
    Ranked j t m → Ranked j t c := by
  induction h with
  | v => exact fun _ k => k
  | abs g ih =>
    intro j t h p
    have u := h.resolve_right (fun k => notLam _ k.2.2)
    cases p with
    | stop z => exact (notLam _ z).elim
    | abs l => exact .abs (ih (.inl u) l)
  | ap g k l r =>
    intro j t h p
    have cut := (Paint.ap g k).depth.1
    cases p with
    | stop z w => exact .stop (cut.blocks z) (fun x u => w x (cut.names u))
    | free z m n =>
      have v := h.resolve_right (fun q => z q.2.2)
      exact .free (cut.reflect z) (l (.inl v) m) (r (.inl v) n)
    | ap z m n =>
      refine .ap (g.depth.1.blocks z) (l ?_ m) (r (.inl ?_) n)
      · rcases h with v|⟨v,d,_⟩
        · exact .inl v
        · exact .inr ⟨v,d.head,z⟩
      · rcases h with v|⟨v,_,_⟩ <;> omega
  | frame g z ih =>
    intro j t h p
    have v := h.resolve_right (fun q => testWins q.2.1)
    exact ih (.inr ⟨by omega,z.bad,g.blocked z⟩) p
  | base _ _ z w =>
    intro j t h p
    have v := Nat.eq_zero_of_le_zero (h.resolve_right (fun q => testWins q.2.1))
    subst j
    cases p with
    | stop _ u => exact .stop w.1 (fun x a => u x ((Cut.change z w).names a))
    | free u => exact (u z).elim
    | v => exact (notVar _ z).elim
    | abs => exact (notLam _ z).elim

theorem exactRank {H : A → T A} {X Y : A → T B}
    (h : ∀ x, Prefix (H x)) (p : ∀ x, Start true (X x) (Y x))
    (n : Nat) (t : T A) {v : T B} (r : Red (sub (power H X n) t) v)
    {u : Layout B} (l : Ranked n u v) :
    ∃ w, Red (sub (power H Y n) t) w ∧ Ranked n u w := by
  obtain ⟨_,_,d,k,_⟩ := allRows h p n t r
  exact ⟨_,d,k.ranked (.inl (Nat.le_refl _)) l⟩

#print axioms Blocked.substitute
#print axioms Blocked.rename
#print axioms Blocked.advance
#print axioms notVar
#print axioms notLam
#print axioms again
#print axioms stackRed
#print axioms repeatTest
#print axioms Blocked.bad
#print axioms testWins
#print axioms Defeated.head
#print axioms Defeated.body
#print axioms Replacement.rename
#print axioms Replacement.substitute
#print axioms Paint.weaken
#print axioms Paint.rename
#print axioms Paint.substitute
#print axioms Paint.binder
#print axioms Paint.follow
#print axioms Paint.path
#print axioms Cut.weaken
#print axioms Paint.depth
#print axioms exterior
#print axioms Paint.plain
#print axioms allContexts
#print axioms initial
#print axioms addLayer
#print axioms iterate
#print axioms allRows
#print axioms Cut.reverse
#print axioms Cut.blocks
#print axioms Cut.names
#print axioms Cut.exact
#print axioms sameLayout
#print axioms Paint.blocked
#print axioms Cut.reflect
#print axioms Paint.ranked
#print axioms exactRank
end Heads
""")
