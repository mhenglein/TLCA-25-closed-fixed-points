import FrontierResearch

namespace FrontierResearch.Head
open T
variable {A B : Type} {m n p q : T A}

/-- Start at h, apply to arbitrary arguments and abstract fresh variables. -/
inductive Wrap : {A : Type} → T A → T A → Prop where
  | base {A : Type} {h : T A} : Wrap h h
  | app {A : Type} {h a b : T A} : Wrap h a → Wrap h (app a b)
  | lam {A : Type} {h : T A} {a : T (Option A)} : Wrap (ren some h) a → Wrap h (lam a)

theorem shift (s : A → T B) (t : T A) :
    sub (up s) (ren some t) = ren some (sub s t) := by
  rw [subRen, renSub]
  rfl

theorem Wrap.subst (h : Wrap m n) (s : A → T B) : Wrap (sub s m) (sub s n) := by
  induction h generalizing B with
  | base => exact .base
  | app _ ih => exact .app (ih s)
  | lam _ ih =>
    apply Wrap.lam
    rw [← shift]
    exact ih _

def fork (x y : A) := app (app (var x) (var x)) (var y)
def core (A : Type) : T (Option (Option A)) := fork (some none) none

theorem Wrap.preserve {x y : A} (h : Wrap (fork x y) m) (r : Par m n) :
    Wrap (fork x y) n := by
  generalize e : fork x y = f at h
  induction h with
  | base =>
    subst_vars
    cases r with
    | app u v =>
      cases u with
      | app a b => cases a; cases b; cases v; exact .base
  | lam _ ih =>
    cases r with
    | lam a => subst_vars; exact .lam (ih a (x := some x) (y := some y) rfl)
  | app h ih =>
    cases r with
    | app a _ => exact .app (ih a e)
    | @root _ _ _ _ arg a b =>
      subst_vars
      have w := ih (.lam a) (x := x) (y := y) rfl
      cases w with
      | lam u =>
        have z := u.subst (plug arg)
        rw [cancel] at z
        exact z

inductive Guard : T A → Prop where
  | mk {b : T (Option (Option A))} : Wrap (core A) b → Guard (lam (lam b))

theorem Guard.preserve (h : Guard m) (r : Par m n) : Guard n := by
  cases h
  cases r with
  | lam v => cases v with
    | lam t => exact .mk (Wrap.preserve (by assumption) t)

theorem Guard.subst (h : Guard m) (s : A → T B) : Guard (sub s m) := by
  cases h with
  | mk w => exact .mk (w.subst (up (up s)))

/-- The parameter can be pending, already supplied, or inside a context. -/
inductive Mark : {A : Type} → T A → T A → Prop where
  | seed {A : Type} {d e t : T A} : Guard d → Guard e → Mark t (app (app d e) t)
  | pass {A : Type} {b : T (Option A)} {t : T A} :
      Mark (var none) b → Mark t (app (lam b) t)
  | app {A : Type} {t a b : T A} : Mark t a → Mark t (app a b)
  | lam {A : Type} {t : T A} {a : T (Option A)} : Mark (ren some t) a → Mark t (lam a)

theorem Mark.subst (h : Mark p m) (s : A → T B) : Mark (sub s p) (sub s m) := by
  induction h generalizing B with
  | seed a b => exact .seed (a.subst s) (b.subst s)
  | pass _ ih => exact .pass (ih (up s))
  | app _ ih => exact .app (ih s)
  | lam _ ih =>
    apply Mark.lam
    rw [← shift]
    exact ih _

theorem subSome (a : T A) : sub (fun x => var (some x)) a = ren some a :=
  (subRen a some var).symm.trans (subId _)

theorem Mark.wrap (h : Mark p m) (w : Wrap m n) : Mark p n := by
  induction w with
  | base => exact h
  | app _ ih => exact .app (ih h)
  | lam _ ih =>
    apply Mark.lam
    apply ih
    have hs := h.subst (fun x => var (some x))
    simp only [subSome] at hs
    exact hs

theorem Guard.lift (h : Guard m) : Guard (ren some m) := by
  have hs := h.subst (fun x => var (some x))
  rw [subSome] at hs
  exact hs

inductive Tag : T A → Prop where
  | free (x : A) : Tag (var x)
  | num (i : Nat) : Tag (lam (spine none i))

theorem Tag.rigid (h : Tag m) : Rigid m := by
  cases h with
  | free => intro _ k; cases k; rfl
  | num => exact rigidLam (rigidSpine _ _)

theorem Tag.lift (h : Tag m) : Tag (ren some m) := by
  have eq (i : Nat) :
      ren (Option.map (some : A → Option A)) (spine none i) = spine none i := by
    induction i with
    | zero => rfl
    | succ _ ih => simp only [spine, ren, ih]; rfl
  cases h with
  | free => exact .free _
  | num => rw [ren, eq]; exact .num _

theorem unfoldGuard {a : T (Option A)} (h : Guard (lam a)) (e : Guard n) :
    ∃ b, sub (plug n) a = lam b ∧ Mark (var none) b := by
  cases h with
  | mk w =>
    refine ⟨_, rfl, ?_⟩
    exact (Mark.seed e.lift e.lift).wrap (w.subst (up (plug n)))

theorem Mark.preserve (h : Mark p m) (t : Tag p) (r : Par m n) : Mark p n := by
  induction h with
  | seed a b =>
    cases r with
    | app l s =>
      cases t.rigid s
      cases l with
      | app u v => exact .seed (a.preserve u) (b.preserve v)
      | root u v =>
        obtain ⟨_, eq, z⟩ := unfoldGuard (a.preserve (.lam u)) (b.preserve v)
        rw [eq]
        exact .pass z
  | pass _ ih =>
    cases r with
    | app l s =>
      cases t.rigid s
      cases l with
      | lam u => exact .pass (ih (.free _) u)
    | root u v =>
      cases t.rigid v
      exact (ih (.free _) u).subst (plug _)
  | app _ ih =>
    cases r with
    | app a _ => exact .app (ih t a)
    | @root _ _ _ _ arg a _ =>
      cases ih t (.lam a) with
      | lam u =>
        have z := u.subst (plug arg)
        rw [cancel] at z
        exact z
  | lam _ ih =>
    cases r with
    | lam u => exact .lam (ih t.lift u)

/-- Follow lambda bodies and left children. Return only a free head. -/
def lead {A : Type} : T A → Option A
  | var x => some x
  | app a _ => lead a
  | lam a => (lead a).join

theorem leadRen (m : T A) (r : A → B) : lead (ren r m) = (lead m).map r := by
  induction m generalizing B with
  | var => rfl
  | app _ _ ih _ => exact ih r
  | lam a ih =>
    simp only [ren, lead, ih]
    cases lead a with
    | none => rfl
    | some x => cases x <;> rfl

theorem Wrap.leadEq (w : Wrap m n) : lead n = lead m := by
  induction w with
  | base => rfl
  | app _ ih => exact ih
  | @lam _ t _ _ ih => rw [lead, ih, leadRen]; cases lead t <;> rfl

theorem Guard.body {b : T (Option A)} (h : Guard (lam b)) : lead b = some none := by
  cases h with
  | mk w => rw [lead, w.leadEq]; rfl

theorem Guard.closedHead (h : Guard m) : lead m = none := by
  cases h with
  | mk w => rw [lead, lead, w.leadEq]; rfl

theorem Mark.closedHead (h : Mark p m) : lead m = none := by
  induction h with
  | seed a _ => exact a.closedHead
  | pass _ ih => rw [lead, lead, ih]; rfl
  | app _ ih => exact ih
  | lam _ ih => rw [lead, ih]; rfl

theorem Mark.notGuard (h : Mark p m) (g : Guard m) : False := by
  cases g with
  | mk w =>
    cases h with
    | lam b => have e := b.closedHead; rw [lead, w.leadEq] at e; cases e

theorem Mark.notPair (h : Mark p (T.app m n)) (g : Guard m) : False := by
  cases h with
  | seed d _ => cases g
  | pass a => have e := a.closedHead; rw [g.body] at e; cases e
  | app a => exact a.notGuard g

theorem fresh (t : T A) : var none ≠ ren some t := by
  cases t <;> intro e <;> cases e

theorem Mark.unique {A : Type} {m p q : T A} (h : Mark p m) (k : Mark q m) : p = q := by
  cases h with
  | seed d _ =>
    cases k with
    | seed => rfl
    | app z => exact False.elim (z.notPair d)
  | pass a =>
    cases k with
    | pass => rfl
    | app z =>
      cases z with
      | lam b => exact False.elim (fresh _ (Mark.unique a b))
  | app a =>
    cases k with
    | seed d _ => exact False.elim (a.notPair d)
    | pass b =>
      cases a with
      | lam c => exact False.elim (fresh _ (Mark.unique b c))
    | app b => exact Mark.unique a b
  | lam a =>
    cases k with
    | lam b =>
      have e := congrArg (sub (plug q)) (Mark.unique a b)
      rwa [cancel, cancel] at e
termination_by sizeOf m

theorem Mark.reduct (h : Mark p m) (t : Tag p) (r : Red m n) : Mark p n := by
  induction r with
  | refl => exact h
  | step a _ ih => exact ih (h.preserve t a)

theorem separate (d : Closed) (g : Guard d) (i j : Nat)
    (eq : Beta (app (app d d) (witness i)) (app (app d d) (witness j))) : i = j := by
  obtain ⟨_, a, b⟩ := churchRosser.mp eq
  have l := (Mark.seed g g).reduct (.num i) a
  have r := (Mark.seed g g).reduct (.num j) b
  exact witnessDistinct _ _ (by unfold witness; rw [l.unique r]; exact .refl)

abbrev Body := T (Option Empty)
def insert : Option Empty → T (Option (Option Empty))
  | none => core Empty
  | some x => nomatch x

def loop (b : Body) : Closed := lam (lam (sub insert b))
def tagged (b : Body) (t : Closed) : Closed := app (app (loop b) (loop b)) t

theorem loopGuard {b : Body} (h : Wrap (var none) b) : Guard (loop b) :=
  .mk (h.subst insert)

theorem compose (b : Body) (d t : Closed) :
    sub (plug t) (sub (up (plug d)) (sub insert b)) =
    sub (plug (app (app d d) t)) b := by
  rw [subSub, subSub]
  congr 1
  funext x
  cases x with
  | none =>
    change app (app (sub (plug t) (ren some d)) (sub (plug t) (ren some d))) t = _
    rw [cancel]
    rfl
  | some u => nomatch u

theorem taggedFixed (b : Body) (t : Closed) : Fixed (lam b) (tagged b t) := by
  refine Beta.trans Beta.root (Beta.symm ?_)
  unfold tagged
  apply Beta.trans (Beta.app Beta.root Beta.refl)
  rw [sub]
  apply Beta.trans Beta.root
  rw [compose]
  exact .refl

/-- The argument subterms of the head form are unrestricted. -/
theorem firstArgument {F : Closed} {b : Body}
    (e : Beta F (lam b)) (h : Wrap (var none) b) : Infinite F := by
  refine ⟨fun i => tagged b (witness i), ?_, separate _ (loopGuard h)⟩
  intro i
  exact (Beta.app e .refl).trans (taggedFixed _ _)

theorem duplication : Infinite (lam (app (var none) (var none))) :=
  firstArgument .refl (.app .base)

theorem underBinder : Infinite (lam (lam (app (var (some none)) (var none)))) :=
  firstArgument .refl (.lam (.app .base))

theorem excluded : ¬ Wrap (var (none : Option Empty)) (ren some ident) := by
  intro h
  have e := h.leadEq
  cases e

end FrontierResearch.Head
