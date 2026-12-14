import FrontierResearch.SlotReturns.Avoid
import FrontierResearch.SlotReturns.Demand

/-! Pointwise settlement on all closed inputs can coexist with failure at every scheduled sample. -/
namespace FrontierResearch.SlotReturns.Limit
open T Factor Projection Slots SwapLabels SlotEvaluation Action Route Completion Forecast
open FiniteInterpolation Thin ZeroReturn.Sequence ZeroReturn.Probes Pace Units Demand Avoid
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open FiniteInterpolation.Sequence (Runs)
variable {v : Nat → Nat → Closed} {s : Nat → Nat → Nat} {w : Nat → Closed}

def Settles (q : Nat → Closed) (R : Closed) :=
  ∀ X, Late fun i => Beta (q i ·ₗ X) (R ·ₗ X)

def Imitates (C R : Closed) (q : Nat → Closed) :=
  (∀ i, Lands C (q i) ∧ Fails C (q i)) ∧ ∀ t, Late fun i => Meets C R (q i) t

theorem same (a : Imitates C R q) : Settles q R := by
  intro X
  obtain ⟨k,b⟩ := a.2 (const X)
  exact ⟨k,fun i d => (Beta.app .refl (constApply _ _).symm).trans
    ((b i d).2.trans (.app .refl (constApply _ _)))⟩

theorem runs (a : Imitates C R q) : Runs C q := by
  intro t
  obtain ⟨k,b⟩ := a.2 t
  exact ⟨k,fun i d => (b i d).1⟩

theorem pullMeets (e : Beta X Y) (a : Meets C R Q X) : Meets C R Q Y :=
  ⟨Trial.transport .refl (.app e .refl) a.1,
    (Beta.app .refl (.app e.symm .refl)).trans (a.2.trans (.app .refl (.app e .refl)))⟩

theorem initial (r : Realizes n C) (d : Retracts C R) (u : Units C) :
    ∃ q, Imitates C R q ∧ Free q := by
  let l := fun i => (List.range (i+1)).map prog
  let h := fun i => Demand.choose r d u (l i) (l i)
  have m (i k) (v : k ≤ i) : prog k ∈ l i :=
    List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩
  refine ⟨fun i => Classical.choose (h i),⟨fun i =>
    ⟨(Classical.choose_spec (h i)).1,(Classical.choose_spec (h i)).2.1⟩,?_⟩,
    fun i k b => (Classical.choose_spec (h i)).2.2.2 _ (m i k b)⟩
  intro X
  obtain ⟨k,e⟩ := FiniteInterpolation.Sequence.listed X
  exact ⟨k,fun i b => pullMeets e ((Classical.choose_spec (h i)).2.2.1 _ (m i k b))⟩

theorem defeat (r : Realizes n C) (d : Retracts C R) (u : Units C)
    (a : ∀ j, Universal (v j)) (s : Nat → Nat → Nat) :
    ∃ q, Stable q ∧ Imitates C R q ∧ Misses q v s := by
  obtain ⟨p,g,f⟩ := initial r d u
  obtain ⟨t,h,m,e⟩ := Avoid.thin (s := s) a f
  exact ⟨_,m,⟨fun i => g.1 (t i),fun X => Pace.pull h (g.2 X)⟩,e⟩

theorem ordinary (a : Settles q R) : Main.Represents q (after R) := by
  intro X N
  obtain ⟨k,u⟩ := a X
  exact ⟨N+k,by omega,(afterApply _ _).trans ((Beta.app .refl (u _ (by omega))).trans
    (afterApply _ _).symm)⟩

theorem adapt (a : Settles q R) (d : Retracts C R) (w : Nat → Closed) :
    ∃ s, Timely C q w s ∧ ∀ i, Beta (after (q (s i)) ·ₗ probe (w i))
      (after R ·ₗ probe (w i)) := by
  let k := fun i => Classical.choose (a (probe (w i)))
  have b (i) : Beta (q (k i+i) ·ₗ probe (w i)) (R ·ₗ probe (w i)) :=
    Classical.choose_spec (a _) _ (Nat.le_add_right _ i)
  exact ⟨fun i => k i+i,⟨fun i => Nat.le_add_left i (k i),0,fun i _ => (d.1 _).transport (b i)⟩,
    fun i => (afterApply _ _).trans ((Beta.app .refl (b i)).trans (afterApply _ _).symm)⟩

theorem passes (a : Imitates C R q) (v : Nat → Nat → Closed) :
    ∀ j, Late fun i => ∀ n ≥ i, InRange C (q n ·ₗ probe (v j i)) :=
  fun _ => ⟨0,fun _ _ n _ => (a.1 n).1 _⟩

end FrontierResearch.SlotReturns.Limit
