import FrontierResearch.OpenDemand.Transport

/-! Ordinary tests need only agree where a positive score is possible.
No equivalence is required for witnesses which cannot score. -/
namespace FrontierResearch.HiddenDemand.Agreement
open OpenDemand OpenDemand.Reserve OpenDemand.Transport DemandedSeeds.Balance
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {P Q : Test} {l r : List Source}

def Includes (n : Nat) (P Q : Test) :=
  ∀ p q, p < q → p < n → P p q → Q p q

theorem monotone (h : Includes n P Q) : score n P ≤ score n Q := by
  by_cases u : score n P = 0
  · omega
  apply greatest
  rcases attained n P with e|⟨p,q,k,a,b⟩
  · exact .inl e
  exact .inr ⟨p,q,h p q (by omega) (by omega) k,a,b⟩

theorem ordinary (h : Includes n P Q) (k : Includes n Q P) :
    value n (.ordinary P) = value n (.ordinary Q) := by
  simp only [value, Nat.le_antisymm (monotone h) (monotone k)]

/-- Use the selected tag's test for marked steps in either list. On the
    other side eval false always fails at those steps. -/
inductive Together (n : Nat) : List Source → List Source → Prop where
  | nil : Together n [] []
  | mark {l r : List Source} {P : Test} : Together n l r → Together n (.special P :: l) (.special P :: r)
  | step {l r : List Source} {P Q : Test} : Includes n P Q → Includes n Q P → Together n l r →
      Together n (.ordinary P :: l) (.ordinary Q :: r)

theorem same (h : Together n l r) : l.map (value n) = r.map (value n) := by
  induction h with
  | nil => rfl
  | mark _ ih => simp only [List.map_cons, ih]
  | step u v _ ih => simp only [List.map_cons, ih, ordinary u v]

theorem pair {x y : List Test} {c : Nat} (h : Together n l r)
    (a : Replay true c l x) (d : Replay false c r (x ++ y)) :
    demand (2*c) (l.map (value n)) ≤ 2*c * hits (l.map (value n)) := by
  have f := project d n
  rw [← same h, List.map_append] at f
  exact bound (project a n) f


end FrontierResearch.HiddenDemand.Agreement
