import FrontierResearch.DemandedSeeds.Tags

/-! Any finite list covering all fixed classes forces every two tagged
solutions to be convertible. This includes arbitrary tags in swapped order. -/
namespace FrontierResearch.DemandedSeeds.Collision
open T Data D Histories ZeroReturn.Search Tags
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

local infixl:70 " ·ₗ " => T.app
variable {F G x y : Closed} {l : List Closed}

def Covers (F : Closed) (l : List Closed) :=
  ∀ X, Fixed F X → ∃ Y ∈ l, Beta X Y

theorem test (G y : Closed) : Histories.Search (fun x => Beta (G ·ₗ x) y) := by
  exact ⟨fun x d => comparison.verify (p (p (p (syntaxOf G) x) (syntaxOf y)) d),
    comparison.build.after (.pair (.pair (.pair (.fixed _) (.left .input)) (.fixed _))
      (.right .input)),fun x => comparison.correct _ _⟩

theorem range (cover : ∀ t, ∃ y ∈ l, Beta (G ·ₗ t) y) (x y : Closed) :
    Beta (G ·ₗ x) (G ·ₗ y) := by
  apply Classical.byContradiction
  intro ne
  have missAll : ∀ u ∈ l, Avoid (fun t => Beta (G ·ₗ t) u) := by
    intro u _
    by_cases h : Beta (G ·ₗ x) u
    · apply avoidable (test _ _) y
      exact fun t e a => ne (h.trans (a.symm.trans (.app .refl e)))
    · apply avoidable (test _ _) x
      exact fun t e a => h ((Beta.app .refl e.symm).trans a)
  obtain ⟨t, m⟩ := miss (finite (Tst := fun u t => Beta (G ·ₗ t) u) l missAll)
  exact m (cover t)

theorem family {v : Closed → Closed} (cover : Covers F l)
    (h : ∀ t, Beta (G ·ₗ t) (v t)) (a : ∀ t, Fixed F (v t)) (x y : Closed) :
    Beta (v x) (v y) := by
  have k : ∀ t, ∃ y ∈ l, Beta (G ·ₗ t) y := by
    intro t
    obtain ⟨w, hw, e⟩ := cover _ (a t)
    exact ⟨w, hw, (h t).trans e⟩
  exact (h x).symm.trans ((range k x y).trans (h y))

theorem any (cover : Covers F l) (x y u v : Closed) :
    Beta (call x y F) (call u v F) := by
  have a := family cover (fun t => first t y F) (fun t => fixed t y F) x u
  have c := family cover (fun t => last u t F) (fun t => fixed u t F) y v
  exact a.trans c

theorem swap (cover : Covers F l) (x y : Closed) :
    Beta (call x y F) (call y x F) := any cover _ _ _ _

end FrontierResearch.DemandedSeeds.Collision
