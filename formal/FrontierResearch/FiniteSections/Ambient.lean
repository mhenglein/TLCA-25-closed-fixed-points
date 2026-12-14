import FrontierResearch.FiniteSections.Labels

/-! The same obstruction at arbitrary twice-deep values. A single
bounded observation isolates a tail of explicit closed fixed points. -/
namespace FrontierResearch.FiniteSections.Ambient
open T Factor Tail FiniteIterates DeedBox.Redex Reach
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

theorem alternative (d : varies F H) (p : twiceDeep F X) (b : Beta (H ·ₗ X) W) :
    IsolatedTail F ∨ Large W := by
  by_cases h : IsolatedTail F
  · exact .inl h
  right
  apply large
  have u : ∀ n, ∃ i, n ≤ i ∧ Repeated F i := by
    intro n
    apply Classical.byContradiction
    intro z
    apply h
    refine ⟨n,fun i a j e => ?_⟩
    exact Classical.byContradiction (fun ne => z ⟨i,a,j,ne,e⟩)
  intro k
  obtain ⟨l,q,nd,r⟩ := many u (k+1)
  exact ⟨F,l,by omega,persists d p b nd (by omega) r⟩

theorem growth (f : ¬ Infinite F) (d : varies F H) (p : twiceDeep F X)
    (b : Beta (H ·ₗ X) W) : Large W :=
  (alternative d p b).resolve_left (fun h => f (tailInfinite h))

theorem isolate (d : varies F H) (p : twiceDeep F X) (b : Beta (H ·ₗ X) W)
    (c : Cofinal width W k) : IsolatedTail F :=
  (alternative d p b).resolve_right (fun h => excludes h k c)

theorem unbounded (d : varies F H) (p : twiceDeep F X) (b : Beta (H ·ₗ X) W)
    (c : Cofinal width W k) : Infinite F :=
  tailInfinite (isolate d p b c)

end FrontierResearch.FiniteSections.Ambient
