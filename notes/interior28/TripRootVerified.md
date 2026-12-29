# An image zero and an application with zero operator · Lean input

28 December 2026 · [Reproduction](letters-replay.md)

[Independent test](../../reviews/interior28/letters.md). This distinguishes the two predicates for the actual term R.

SHA-256 `08a1784a9e06088ceaad3ecc09610db2592b0e3f041f2ac7603ecafd3341eff8`

```lean
import FrontierResearch.TwoClasses.Return
import FrontierResearch.Injective
import FrontierResearch.OpenLabels.Wait
import FrontierResearch.Recurrence
import FrontierResearch.Probes
import FrontierResearch.WeakHead

namespace FrontierResearch.RootVerified

open T Factor BohmSeed Probes Recurrence
open FrontierResearch.Injective (box boxCongr project subBox)
open OpenLabels.Wait (Zero finalArg slotZero)
open WeakHead (Head Path)

local infixl:70 " ·ₗ " => T.app

/- Exact root-active loop used by SpinIdentity.src. -/
def spin : Closed := lam (lam ((var (some none) ·ₗ var (some none)) ·ₗ var none))
def wheel : Closed := spin ·ₗ spin
def ready : Closed := lam (ren some wheel ·ₗ var none)
def loop (x : Closed) : Closed := wheel ·ₗ x

theorem tick : Head wheel ready := .root
theorem turn (x : Closed) : Head (ready ·ₗ x) (loop x) := .root

theorem stops {x y z : Closed} (d : Path y z)
    (p : y = loop x ∨ y = ready ·ₗ x) :
    z = loop x ∨ z = ready ·ₗ x := by
  induction d with
  | refl => exact p
  | step h _ ih =>
    apply ih
    rcases p with rfl | rfl
    · exact .inr (h.det (.left tick))
    · exact .inl (h.det (turn _))

theorem openLoop {x z : Closed} (a : Red (loop x) z) :
    ∃ l r, z = l ·ₗ r ∧ Red wheel l ∧ Red x r := by
  obtain ⟨_, h, b⟩ := WeakHead.factor a
  rcases stops h (.inl rfl) with rfl | rfl
  · cases b with | app f g => exact ⟨_, _, rfl, f.red, g⟩
  · cases b with | app f g => exact ⟨_, _, rfl, .step tick.par f.red, g⟩

theorem zero (x : Closed) : OpenLabels.Wait.Zero (loop x) := by
  intro b h
  obtain ⟨_, _, e, _⟩ := openLoop h
  cases e

theorem wheel_not_zero : ¬ OpenLabels.Wait.Zero wheel := by
  intro h
  exact h _ (.step tick.par .refl)

theorem active (h : OpenLabels.Wait.Zero l) (d : Red (loop x) (l ·ₗ r)) : False := by
  obtain ⟨_, _, e, g, _⟩ := openLoop d
  cases e
  obtain ⟨_, k, f⟩ := g.confluent (.step tick.par .refl)
  obtain ⟨_, rfl, _⟩ := Shorten.binder f
  exact h _ k

theorem avoids (q : OpenLabels.Wait.Zero l) : ¬ Beta (l ·ₗ r) (loop x) := by
  intro d
  obtain ⟨_, l, r⟩ := churchRosser.mp d
  obtain ⟨_, _, rfl, g, _⟩ := finalArg q l
  exact active (fun _ z => q _ (g.trans z)) r

def Core (x : Closed) := ∃ y, Beta x (loop y)

theorem core_zero {x : Closed} (h : Core x) : OpenLabels.Wait.Zero x := by
  obtain ⟨_, d⟩ := h
  intro b r
  obtain ⟨_, l, t⟩ := churchRosser.mp (d.symm.trans r.sound)
  obtain ⟨_, rfl, _⟩ := Shorten.binder t
  exact zero _ _ l

theorem core_hidden {x p q : Closed} (h : Core x) (a : OpenLabels.Wait.Zero p) :
    ¬ Beta x (p ·ₗ q) := by
  obtain ⟨_, e⟩ := h
  exact fun g => avoids a (g.symm.trans e)

theorem loop_core (y : Closed) : Core (loop y) := ⟨y, .refl⟩

theorem loop_zero (y : Closed) : OpenLabels.Wait.Zero (loop y) := zero y

theorem loop_not_applied_zero (y : Closed) :
    ¬ ∃ p u, OpenLabels.Wait.Zero p ∧ Beta (loop y) (p ·ₗ u) := by
  rintro ⟨p, u, hp, h⟩
  exact core_hidden (loop_core y) hp h

end FrontierResearch.RootVerified
```
