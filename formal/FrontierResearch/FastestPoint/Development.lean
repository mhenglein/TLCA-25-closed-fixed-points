import FrontierResearch.VisibleRecursion.Time

/-! Complete development and two simultaneous partial developments.
    The latter select disjoint sets of redexes, allowing nesting. -/
namespace FrontierResearch.FastestPoint.Development
open T BohmView BohmSeed Bohm Directed.Budget VisibleRecursion VisibleRecursion.Time
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C D : Type} {m n l r t u : T A}

def dev : {A : Type} → T A → T A
  | _, var x => var x
  | _, lam a => lam (dev a)
  | _, app (lam a) b => sub (plug (dev b)) (dev a)
  | _, app f b => app (dev f) (dev b)

theorem devRen (m : T A) (f : A → B) : dev (ren f m) = ren f (dev m) := by
  induction m generalizing B with
  | var => rfl
  | lam _ ih => rw [ren,dev,ih]; rfl
  | app a b l r =>
    cases a with
    | var => simp only [ren,dev,r]
    | app => simp only [ren,dev] at l ⊢; rw [l,r]
    | lam =>
      simp only [ren,dev] at l ⊢
      rw [r, T.lam.inj (l f),contractRen]

theorem all (m : T A) : Par m (dev m) := by
  induction m with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app a b l r =>
    cases a with
    | var => exact .app l r
    | app => exact .app l r
    | lam =>
      cases l with
      | lam h => exact .root h r

theorem finish (p : Par m n) : Par n (dev m) := by
  induction p with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | @app A a b c d s _ l r =>
    cases a with
    | var => exact .app l r
    | app => exact .app l r
    | lam =>
      cases s
      cases l with
      | lam e => exact .root e r
  | root _ _ l r => exact l.contract r

inductive Fork : {A : Type} → T A → T A → T A → Prop where
  | sym {A : Type} (x : A) : Fork (var x) (var x) (var x)
  | abs {A : Type} {a b c : T (Option A)} :
      Fork a b c → Fork (lam a) (lam b) (lam c)
  | ap {A : Type} {a b c d e f : T A} :
      Fork a b c → Fork d e f → Fork (a ·ₗ d) (b ·ₗ e) (c ·ₗ f)
  | left {A : Type} {a b c : T (Option A)} {d e f : T A} :
      Fork a b c → Fork d e f →
      Fork (lam a ·ₗ d) (sub (plug e) b) (lam c ·ₗ f)
  | right {A : Type} {a b c : T (Option A)} {d e f : T A} :
      Fork a b c → Fork d e f →
      Fork (lam a ·ₗ d) (lam b ·ₗ e) (sub (plug f) c)

theorem first (p : Fork m l r) : Par m l := by
  induction p with
  | sym => exact .var _
  | abs _ h => exact .lam h
  | ap _ _ h g => exact .app h g
  | left _ _ h g => exact .root h g
  | right _ _ h g => exact .app (.lam h) g

theorem swap (p : Fork m l r) : Fork m r l := by
  induction p with
  | sym => exact .sym _
  | abs _ h => exact .abs h
  | ap _ _ h g => exact .ap h g
  | left _ _ h g => exact .right h g
  | right _ _ h g => exact .left h g

theorem separate (p : Par m l) : Fork m l m := by
  induction p with
  | var => exact .sym _
  | lam _ h => exact .abs h
  | app _ _ h g => exact .ap h g
  | root _ _ h g => exact .left h g

theorem forkRen (p : Fork m l r) (g : A → B) :
    Fork (ren g m) (ren g l) (ren g r) := by
  induction p generalizing B with
  | sym => exact .sym _
  | abs _ h => exact .abs (h _)
  | ap _ _ h k => exact .ap (h _) (k _)
  | left _ _ h k => rw [contractRen]; exact .left (h _) (k _)
  | right _ _ h k => rw [contractRen]; exact .right (h _) (k _)

theorem forkUp {a b c : A → T B} (p : ∀ x, Fork (a x) (b x) (c x)) :
    ∀ x, Fork (up a x) (up b x) (up c x)
  | none => .sym _
  | some x => forkRen (p x) some

theorem forkSub (p : Fork m l r) {a b c : A → T B} (h : ∀ x, Fork (a x) (b x) (c x)) :
    Fork (sub a m) (sub b l) (sub c r) := by
  induction p generalizing B with
  | sym => exact h _
  | abs _ i => exact .abs (i (forkUp h))
  | ap _ _ i j => exact .ap (i h) (j h)
  | left _ _ i j => rw [contractSub]; exact .left (i (forkUp h)) (j h)
  | right _ _ i j => rw [contractSub]; exact .right (i (forkUp h)) (j h)

theorem contract {a b c : T (Option A)} (p : Fork a b c) (q : Fork m l r) :
    Fork (sub (plug m) a) (sub (plug l) b) (sub (plug r) c) := by
  apply forkSub p
  intro x
  cases x with
  | none => exact q
  | some => exact .sym _

end FrontierResearch.FastestPoint.Development
