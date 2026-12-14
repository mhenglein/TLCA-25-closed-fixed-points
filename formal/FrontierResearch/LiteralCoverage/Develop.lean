import FrontierResearch.LiteralCoverage.Spine

/-! Canonical open reductions. Every finite reduct can be advanced to
every sufficiently late member of this one sequence. -/
namespace FrontierResearch.LiteralCoverage.Develop
open T Directed.Budget FastestPoint.Development
set_option autoImplicit false
variable {A : Type} {m n : T A} {i j : Nat}

def step : Nat → T A → T A
  | 0, t => t
  | k+1, t => step k (dev t)

theorem path (k : Nat) (m : T A) : Rounds k m (step k m) := by
  induction k generalizing m with
  | zero => exact .done
  | succ _ ih => exact .more (all _) (ih _)

theorem finishAt (r : Rounds i m n) : Red n (step i m) := by
  induction i generalizing m n with
  | zero => cases r; exact .refl
  | succ i ih =>
    cases r with
    | more a b =>
      obtain ⟨_,d,p⟩ := rectangle b (.step (finish a) .refl)
      exact p.trans (ih d)

theorem after (p : Red m n) : ∃ i, ∀ j ≥ i, Red n (step j m) := by
  obtain ⟨i,h⟩ := count p
  exact ⟨i,fun _ g => finishAt (pad h g)⟩

theorem monotone (m : T A) (h : i ≤ j) : Red (step i m) (step j m) :=
  finishAt (pad (path i m) h)

end FrontierResearch.LiteralCoverage.Develop
