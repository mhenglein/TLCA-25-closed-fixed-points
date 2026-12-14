import FrontierResearch.LiteralCoverage.Menus
import FrontierResearch.LiteralCoverage.Packets

/-! An obstruction on the original fixed classes. Every request includes
the starting representative as well as the new, unreduced tag. -/
namespace FrontierResearch.LiteralCoverage.Result
open T Factor BohmSeed Tail Probes FiniteIterates
open FiniteSections.Live FiniteSections.Tag FiniteSections.Refine FiniteSections.Results
open Packets Menus
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F H X W V : Closed} {m : T Unit}

def Realizes (F W : Closed) (m : T Unit) :=
  (∀ a, Red m a → Shows (compile F) () a ∧ Independent W a) ∧
  ∀ l : List (Closed × Closed), (∀ u ∈ l, Beta W u.1) →
    ∃ i, ∀ j ≥ i, ∀ u ∈ l, Reaches (Develop.step j m) u

theorem base (q : Independent W m) : ConstantOnZeros m W := by
  have e : ren (fun _ : Unit => ()) m = m := by
    rw [renAsSub]
    exact subId _
  exact fun _ _ => q m e _

theorem observed (f : ¬ Infinite F) (d : varies F H) (p : twiceDeep F X)
    (b : Beta (H ·ₗ X) W) : ∃ m, Realizes F W m := by
  have h : Beta (sol F 0) (sol F 1) := by
    rw [← literal,← literal]
    exact same f _ _
  obtain ⟨c,g,v⟩ := atSolution h (by decide) d p b
  let a := useAt c (call F (var ()))
  have guard : FiniteSections.Guard.Safe (compile F) () a := FiniteSections.Guard.secure F c
  have free : Retained a := needs g
  have r : ∀ t, Red a t → Independent W t :=
    fun _ u => allNames f (FiniteSections.Guard.along guard u) (specialize v u)
  exact ⟨a,fun t u => ⟨keep guard free u,r t u⟩,together (base (r a .refl))⟩

theorem fixed (f : ¬ Infinite F) (d : ¬ Unique F) (p : Fixed F X) :
    ∃ m, Realizes F X m :=
  observed f (identityVaries d) (periodDeep ⟨0,p⟩) (identFixed X)

theorem infinite (d : ¬ Unique F) (p : Fixed F X)
    (h : ∀ m, ¬ Realizes F X m) : Infinite F := by
  apply Classical.byContradiction
  intro f
  obtain ⟨m,s⟩ := fixed f d p
  exact h m s

/-- Choose the same open reduct for all pairs from a finite menu.
The packet remains present at every further open reduct. -/
theorem stable (q : Realizes F W m) (l : List (Closed × Closed))
    (b : ∀ u ∈ l, Beta W u.1) :
    ∃ a, Red m a ∧ ∀ t, Red a t →
      Shows (compile F) () t ∧ Independent W t ∧ ∀ u ∈ l, Reaches t u := by
  obtain ⟨i,h⟩ := q.2 l b
  have r := Directed.Budget.erase (Develop.path i m)
  refine ⟨_,r,?_⟩
  intro t e
  exact ⟨(q.1 _ (r.trans e)).1,(q.1 _ (r.trans e)).2,
    fun u v => (h i (Nat.le_refl i) u v).trans (Probes.subRed _ e)⟩

theorem self (q : Realizes F W m) (v : Beta W V) :
    ∃ t, Red m t ∧ Red V (useAt t V) ∧ Generator.Part (marked (compile F) V) (useAt t V) := by
  obtain ⟨t,r,h⟩ := stable q [(V,V)] (by simpa)
  obtain ⟨s,_,g⟩ := h t .refl
  exact ⟨_,r,g (V,V) (by simp),written s V⟩

end FrontierResearch.LiteralCoverage.Result
