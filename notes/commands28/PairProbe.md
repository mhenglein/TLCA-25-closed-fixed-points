# PairProbe control · Lean input

28 December 2026 · [Reproduction](absence-replay.md)

A separate review control with a different criterion from the final theorem. See [discussion](../../reviews/commands28/absence.md).

SHA-256 `97e76ac281091d8066d0343190a54cf108d5c55bbf7cb2f239ea1d946e754eac`

```lean
import FrontierResearch.Factor
import FrontierResearch.Generator

/-! Controls for the tagged gate.  The extra decoder arguments in the full
    `Clock.drive` are inert here; only the tag slot is relevant. -/
namespace FrontierResearch.ZeroGate
open T FrontierResearch.Factor
local infixl:70 " ·ₗ " => T.app

def I : Closed := lam (var none)

/- The tag-bearing shape is the relevant part of
   `lambda x. x S t D A B (x x)`. -/
def W (t : Closed) : Closed :=
  lam (var none ·ₗ ren some t)

def ExactGate (pick n : Closed) : Prop := n = pick

/- A normality-free exact gate is not closed under residuals. -/
theorem tagStep : Par (I ·ₗ I) I := by
  exact .root (.refl _) (.refl _)

theorem wStep : Par (W (I ·ₗ I)) (W I) := by
  unfold W
  exact .lam (.app (.var _) (tagStep.rename some))

theorem tagNe : I ·ₗ I ≠ I := by
  intro h
  cases h

theorem wNe : W (I ·ₗ I) ≠ W I := by
  intro h
  apply tagNe
  exact Generator.renInj some (fun _ _ => Option.some.inj)
    (T.app.inj (T.lam.inj h)).2

theorem exactGateNotStable :
    ExactGate (W (I ·ₗ I)) (W (I ·ₗ I)) ∧
      Par (W (I ·ₗ I)) (W I) ∧
      ¬ ExactGate (W (I ·ₗ I)) (W I) := by
  exact ⟨rfl, wStep, fun h => wNe h.symm⟩

/- The descendant closure repairs precisely this failure. -/
def DescGate (pick n : Closed) : Prop := ∃ q, Red pick q ∧ n = q

theorem descendantGateKeeps : DescGate (W (I ·ₗ I)) (W I) := by
  exact ⟨_, .step wStep .refl, rfl⟩

theorem descendantGateStable {pick n p : Closed}
    (h : DescGate pick n) (d : Par n p) : DescGate pick p := by
  rcases h with ⟨q, h, rfl⟩
  exact ⟨p, h.trans (.step d .refl), rfl⟩

/- A minimal free-root calculus, enough to expose the administrative
   expansion issue. -/
inductive FreePulse (pick : Closed) : Closed → Closed → Prop where
  | refl (m : Closed) : FreePulse pick m m
  | root {m : T (Option Empty)} {n : Closed} :
      n = pick → FreePulse pick (app (lam m) n) (sub (plug n) m)

inductive FreeRounds (pick : Closed) : Nat → Closed → Closed → Prop where
  | done {m : Closed} : FreeRounds pick 0 m m
  | more {i : Nat} {m n p : Closed} :
      FreePulse pick m n → FreeRounds pick i n p →
      FreeRounds pick i m p

theorem administrativeFree (pick r : Closed) :
    FreeRounds pick 0 (lam (ren some r) ·ₗ pick) r := by
  have h : FreeRounds pick 0 (lam (ren some r) ·ₗ pick)
      (sub (plug pick) (ren some r)) := .more (.root rfl) .done
  simpa only [sub, plug, cancel] using h

end FrontierResearch.ZeroGate

#print axioms FrontierResearch.ZeroGate.exactGateNotStable
#print axioms FrontierResearch.ZeroGate.descendantGateKeeps
#print axioms FrontierResearch.ZeroGate.descendantGateStable
#print axioms FrontierResearch.ZeroGate.administrativeFree
```
