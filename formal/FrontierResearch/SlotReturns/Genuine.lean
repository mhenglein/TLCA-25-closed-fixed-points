import FrontierResearch.SlotReturns.Schedule

/-! Distinguish varying genuine returns from maps passing a specified finite list. -/
namespace FrontierResearch.SlotReturns.Genuine
open T Factor Projection Slots SwapLabels SlotEvaluation Action Route Completion Forecast
open FiniteInterpolation Thin ZeroReturn.Sequence ZeroReturn.Probes Pace Avoid Demand
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {v : Nat → Nat → Closed} {s : Nat → Nat → Nat} {w : Nat → Closed}

def Few (C : Closed) :=
  ∃ l : List Closed, ∀ R, Retracts C R → ∃ H ∈ l, SameSlots (after R) H

def Actual (C : Closed) (q : Nat → Closed) := ∀ i, Retracts C (q i)

theorem recurrent (h : Few C) (d : Actual C q) (w : Nat → Closed) (b : Nat → Nat) :
    ∃ H, Agrees q w b H := by
  obtain ⟨l,u⟩ := h
  apply Classical.byContradiction
  intro e
  have bad (H : Closed) : Late fun i =>
      ¬ Beta (after (q (b i)) ·ₗ probe (w i)) (H ·ₗ probe (w i)) := by
    have f : ¬ Agrees q w b H := fun a => e ⟨H,a⟩
    obtain ⟨m,t⟩ := Classical.not_forall.mp f
    exact ⟨m,fun i j p => t ⟨i,j,p⟩⟩
  obtain ⟨m,t⟩ := Thin.finite (T := fun H i =>
    ¬ Beta (after (q (b i)) ·ₗ probe (w i)) (H ·ₗ probe (w i))) l (fun H _ => bad H)
  obtain ⟨H,p,g⟩ := u _ (d (b m))
  exact t _ (Nat.le_refl _) H p (g _ ⟨_,_,.refl⟩)

theorem varies (a : ∀ j, Universal (v j)) (s : Nat → Nat → Nat) (h : ¬ Few C) :
    ∃ q, Stable q ∧ Actual C q ∧ Misses q v s := by
  have b (i : Nat) : ∃ R, Retracts C R ∧ ∀ k ≤ i, ¬ SameSlots (after R) (prog k) := by
    apply Classical.byContradiction
    intro e
    apply h
    refine ⟨(List.range (i+1)).map prog,?_⟩
    intro R d
    apply Classical.byContradiction
    intro f
    exact e ⟨R,d,fun k t p => f ⟨prog k,
      List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩,p⟩⟩
  let p := fun i => Classical.choose (b i)
  have free : Free p := fun i k => (Classical.choose_spec (b i)).2 k
  obtain ⟨g,_,u,t⟩ := Avoid.thin (s := s) a free
  exact ⟨_,u,fun i => (Classical.choose_spec (b (g i))).1,t⟩

theorem iffFew (a : Universal w) :
    Few C ↔ ∀ q, Stable q → Actual C q → ∃ H, Agrees q w id H := by
  constructor
  · exact fun u _ _ d => recurrent u d w id
  intro h
  apply Classical.byContradiction
  intro e
  obtain ⟨q,g,u,b⟩ := varies (v := fun _ => w) (fun _ => a) (fun _ => id) e
  obtain ⟨H,v⟩ := h q g u
  exact denies b 0 H ⟨0,fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩ v

end FrontierResearch.SlotReturns.Genuine
