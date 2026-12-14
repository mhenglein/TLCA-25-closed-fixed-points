import FrontierResearch.InnerDelay.Paths
import FrontierResearch.Directed.Separate

/-! Require the comparison only at the first abstraction of each fixed
member. Original C025 covers imply this condition at the same cost. -/
namespace FrontierResearch.InnerDelay.After
open Paths
open T Stages Directed Directed.Budget Directed.Project
set_option autoImplicit false

structure Covers (c : Data) (B : Closed → Prop) (b : Nat) : Prop where
  ends : ∀ Z, End c Z → B Z
  step : ∀ Z, B Z → Fixed (classifier c) Z →
    ∃ (u : Body) (U : Closed), WeakHead.Path Z (lam u) ∧ B U ∧
      Compare b (lam u) (Shorten.out (body c) U)

theorem atBinder {c : Data} {B : Closed → Prop} {b : Nat}
    {Z : Closed} {t : Body} (h : Covers c B b) (z : B Z)
    (f : Fixed (classifier c) Z) (r : Red Z (lam t)) :
    ∃ U, B U ∧ Compare b (lam t) (Shorten.out (body c) U) := by
  obtain ⟨u, U, p, y, d⟩ := h.step Z z f
  have s := first p r
  exact ⟨U, y, d.left s⟩

theorem enlarge {c : Data} {B : Closed → Prop} {b : Nat}
    {X : Closed} (h : Covers c B b)
    (x : Fixed (classifier c) X) :
    ∃ k, Covers c (fun Y => B Y ∨ Y = X) k := by
  obtain ⟨k,v,p,d'⟩ := somePrice x
  refine ⟨b + k, ?_⟩
  · constructor
    · intro Z z
      exact Or.inl (h.ends Z z)
    · intro Z z f
      rcases z with z | hZX
      · obtain ⟨u, U, p, y, d⟩ := h.step Z z f
        obtain ⟨W, r, s⟩ := d
        exact ⟨u, U, p, Or.inl y, ⟨W, Budget.pad r (by omega), s⟩⟩
      · subst Z
        obtain ⟨W, r, s⟩ := d'
        exact ⟨v,X,p,.inr rfl,W,Budget.pad r (by omega),s⟩

theorem ofInitial {c : Data} {B : Closed → Prop} {b : Nat}
    (h : Directed.Separate.Covers c B b) : Covers c B b := by
  constructor
  · exact h.ends
  · intro Z z f
    obtain ⟨U, y, d⟩ := h.step Z z f
    obtain ⟨v, p⟩ := headExists f
    exact ⟨v, U, p, y, d.left p.red⟩

end FrontierResearch.InnerDelay.After
