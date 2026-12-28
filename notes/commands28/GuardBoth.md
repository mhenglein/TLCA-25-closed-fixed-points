# Two branches may work in the same round · Lean input

28 December 2026 · [Reproduction](price-replay.md)

See [the argument](price.md) and [the scope of the independent tests](../../reviews/commands28/price.md).

SHA-256 `dcf64360bd17ecea0438818fd6590945b59a0866140faf5c3627329c11215680`

```lean
import FrontierResearch.Directed.Budget

/-
Question: does a marked zero automatically pay fewer than the number of
parallel rounds used by an enclosing comparison?  This control checks the
weakest residual claim.  It uses a normal self-application B = R R, so B is a
zero with a root self-loop.  A separate left spine can spend the same number
of non-idle rounds while the right marked field spends all of them too.
-/
namespace FrontierResearch.DiagGuard
open T Directed.Budget
local infixl:70 " ·ₗ " => T.app

def I : Closed := lam (var none)
def R : Closed := lam (var none ·ₗ var none)
def B : Closed := R ·ₗ R

theorem bStep : Par B B := by
  exact .root (.refl _) (.refl _)

def spine : Nat → Closed
  | 0 => I
  | n + 1 => spine n ·ₗ I

theorem spineStep : ∀ n, Par (spine (n + 1)) (spine n)
  | 0 => by exact .root (.refl _) (.refl _)
  | n + 1 => by exact .app (spineStep n) (.refl _)

theorem spineRounds : ∀ n, Rounds n (spine n) I
  | 0 => .done
  | n + 1 => .more (spineStep n) (spineRounds n)

theorem bRounds : ∀ n, Rounds n B B
  | 0 => .done
  | n + 1 => .more bStep (bRounds n)

/- Both children use every round.  The marked right field is still literally
   B at the endpoint, because its root contraction is a self-loop. -/
theorem simultaneous : ∀ n, Rounds n (spine n ·ₗ B) (I ·ₗ B)
  | 0 => .done
  | n + 1 => .more (.app (spineStep n) bStep) (simultaneous n)

/- The same exact budget survives under an enclosing binder. -/
theorem underBinder (n : Nat) :
    Rounds n (lam (ren some (spine n ·ₗ B)))
      (lam (ren some (I ·ₗ B))) :=
  map (fun t => lam (ren some t))
    (fun h => .lam (h.rename some)) (simultaneous n)

theorem simultaneous_endpoint :
    ∀ n, ∃ h : Rounds n (spine n ·ₗ B) (I ·ₗ B),
      h = simultaneous n := by
  intro n
  exact ⟨simultaneous n, rfl⟩

/- Editing has to allow both residual erasure and residual duplication.  These
   are one-round controls, including below a fresh binder.  They are not a
   counterexample to the narrowed claim (which forces the first root step),
   but they prevent an argument from silently assuming affine use of B. -/
def eraseCtx : Closed := lam (ren some I) ·ₗ B
def dupCtx : Closed := R ·ₗ B

theorem eraseMark : Par eraseCtx I := by
  exact .root (.refl _) (.refl _)

theorem duplicateMark : Par dupCtx (B ·ₗ B) := by
  exact .root (.refl _) (.refl _)

theorem duplicateUnderBinder :
    Par (lam (ren some dupCtx)) (lam (ren some (B ·ₗ B))) := by
  exact .lam (duplicateMark.rename some)

end FrontierResearch.DiagGuard

#print axioms FrontierResearch.DiagGuard.simultaneous_endpoint
#print axioms FrontierResearch.DiagGuard.duplicateUnderBinder
```
