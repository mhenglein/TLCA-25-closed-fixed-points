import FrontierResearch.FixedTraces.Put

/-! Records on an actual reduct. A unary call is visible as an abstraction.
    If that abstraction is consumed, keep the overapplied free head as a
    witness that this part cannot be used for a productive call. -/
namespace FrontierResearch.FixedTraces.Record
open T Stages Put
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n r t : T A} {f : A} {g : B} {c : Body}

inductive Over (f : A) : T A → Prop where
  | two {u v} : Over f (var f ·ₗ u ·ₗ v)
  | more {u v} : Over f u → Over f (u ·ₗ v)

theorem Over.subst {s : A → T B} (h : Over f m) (a : s f = var g) : Over g (sub s m) := by
  induction h with
  | two => simp only [sub,a]; exact .two
  | more _ ih => exact .more ih

inductive Reads (c : Body) : {A : Type} → A → T A → T A → Prop where
  | atom {A : Type} {f x : A} : x ≠ f → Reads c f (var x) (var x)
  | app {A : Type} {f : A} {l r u v : T A} :
      Reads c f l u → Reads c f r v → Reads c f (l ·ₗ r) (u ·ₗ v)
  | lam {A : Type} {f : A} {b d : T (Option A)} :
      Reads c (some f) b d → Reads c f (lam b) (lam d)
  | call {A : Type} {f : A} {m : T A} {b : T (Option A)} :
      Red (out c (put c f m)) (lam b) → Reads c f (var f ·ₗ m) (lam b)
  | gone {A : Type} {f : A} {m r : T A} :
      Over f m → Red (put c f m) r → Reads c f m r

theorem Reads.red (h : Reads c f m r) : Red (put c f m) r := by
  induction h with
  | atom a => rw [putVar _ a]; exact .refl
  | app _ _ l r => exact .app l r
  | lam _ b => rw [lamPut]; exact .lam b
  | call u => rw [appPut,putF]; exact (supply _ _).trans u
  | gone _ e => exact e


theorem Reads.rename (h : Reads c f m r) {s : A → B} (a : s f = g)
    (u : ∀ x, x ≠ f → s x ≠ g) : Reads c g (ren s m) (ren s r) := by
  have rel : ∀ x, x ≠ f → Red (put c g (var (s x))) (var (s x)) :=
    fun x ne => (Reads.atom (c := c) (u x ne)).red
  induction h generalizing B with
  | atom n => exact .atom (u _ n)
  | app _ _ l r => exact .app (l a u rel) (r a u rel)
  | @lam A f b e _ ih =>
    have k : ∀ x, x ≠ some f → Option.map s x ≠ some g := by
      intro x ne
      cases x with
      | none => simp
      | some y => exact fun w => u y (fun p => ne (congrArg some p)) (Option.some.inj w)
    apply Reads.lam
    exact ih (congrArg some a) k (fun x ne => (Reads.atom (c := c) (k x ne)).red)
  | @call A f m b p =>
    simp only [ren,a]
    apply Reads.call
    have v := Probes.subRed (fun x => var (s x)) p
    rw [outSub,← BohmSeed.renAsSub,← BohmSeed.renAsSub] at v
    have z := compat (s := fun x => var (s x)) (congrArg var a) rel m
    rw [← BohmSeed.renAsSub,← BohmSeed.renAsSub] at z
    exact (outRed c z).trans v
  | @gone A f m r e p =>
    rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
    exact .gone (e.subst (congrArg var a))
      ((compat (s := fun x => var (s x)) (t := fun x => var (s x)) (f := f) (congrArg var a) rel _).trans (Probes.subRed _ p))

theorem Reads.weaken (h : Reads c f m r) :
    Reads c (some f) (ren some m) (ren some r) :=
  h.rename rfl (fun _ n q => n (Option.some.inj q))

theorem Reads.action (h : Reads c f m r) {s t : A → T B} (a : s f = var g)
    (u : ∀ x, x ≠ f → Reads c g (s x) (t x)) :
    Reads c g (sub s m) (sub t r) := by
  have d := fun x ne => (u x ne).red
  induction h generalizing B with
  | atom n => exact u _ n
  | app _ _ l r => exact .app (l a u d) (r a u d)
  | @lam A f b e _ ih =>
    simp only [sub]
    apply Reads.lam
    have lift : ∀ x, x ≠ some f → Reads c (some g) (up s x) (up t x) := by
      intro x ne
      cases x with
      | none => exact .atom (by simp)
      | some y =>
        have v := u y (fun p => ne (congrArg some p))
        exact v.weaken
    exact ih (by rw [up,a]; rfl) lift (fun x ne => (lift x ne).red)
  | @call A f m b p =>
    simp only [sub,a]
    apply Reads.call
    have v := Probes.subRed t p
    rw [outSub] at v
    exact (outRed c (compat a d m)).trans v
  | gone e p => exact .gone (e.subst a) ((compat a d _).trans (Probes.subRed _ p))

theorem Reads.contract {b d : T (Option A)} (l : Reads c (some f) b d)
    (h : Reads c f n t) : Reads c f (sub (plug n) b) (sub (plug t) d) := by
  apply l.action (s := plug n) (t := plug t) rfl
  intro x ne
  cases x with
  | none => exact h
  | some y => exact .atom (fun p => ne (congrArg some p))

theorem Reads.fire {b : T (Option A)} (l : Reads c f m (T.lam b))
    (h : Reads c f n t) :
    ∃ p, Red (m ·ₗ n) p ∧ Reads c f p (sub (plug t) b) := by
  have d : Red (put c f (m ·ₗ n)) (sub (plug t) b) :=
    (l.red.app h.red).trans (.step WeakHead.Head.root.par .refl)
  cases l with
  | lam b => exact ⟨_,.step WeakHead.Head.root.par .refl,b.contract h⟩
  | call => exact ⟨_,.refl,.gone .two d⟩
  | gone e _ => exact ⟨_,.refl,.gone (.more e) d⟩

theorem Reads.par (h : Reads c f m r) (p : Par r t) :
    ∃ n, Red m n ∧ Reads c f n t := by
  induction h with
  | atom e => cases p; exact ⟨_,.refl,.atom e⟩
  | app _ _ l r =>
    cases p with
    | app a b =>
      obtain ⟨_,k,u⟩ := l a
      obtain ⟨_,j,v⟩ := r b
      exact ⟨_,k.app j,.app u v⟩
    | root a b =>
      obtain ⟨_,k,u⟩ := l (.lam a)
      obtain ⟨_,j,v⟩ := r b
      obtain ⟨_,w,y⟩ := u.fire v
      exact ⟨_,(k.app j).trans w,y⟩
  | lam _ ih =>
    cases p with
    | lam a =>
      obtain ⟨_,k,u⟩ := ih a
      exact ⟨_,k.lam,.lam u⟩
  | call e => cases p with
    | lam a => exact ⟨_,.refl,.call (e.trans (.step (.lam a) .refl))⟩
  | gone e u => exact ⟨_,.refl,.gone e (u.trans (.step p .refl))⟩

theorem Reads.follow (h : Reads c f m r) (p : Red r t) :
    ∃ n, Red m n ∧ Reads c f n t := by
  induction p generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,k,u⟩ := h.par a
    obtain ⟨_,j,v⟩ := ih u
    exact ⟨_,k.trans j,v⟩

theorem start {s t : B → T A} (h : ∀ x, Reads c f (s x) (t x)) (m : T B) :
    Reads c f (sub s m) (sub t m) := by
  induction m generalizing A with
  | var x => exact h x
  | app _ _ l r => exact .app (l h) (r h)
  | lam _ ih =>
    apply Reads.lam
    apply ih
    intro x
    cases x with
    | none => exact .atom (by simp)
    | some x => exact (h x).weaken

end FrontierResearch.FixedTraces.Record
