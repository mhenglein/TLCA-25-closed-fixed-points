import FrontierResearch.SlotReturns.Rows
import FrontierResearch.SlotEvaluation.Completion
import FrontierResearch.FiniteInterpolation.Main

/-! Agree with the given return even on the self-dependent test inputs. -/
namespace FrontierResearch.SlotReturns.Demand
open T Factor Projection Slots SwapLabels SlotEvaluation Action Route Completion Forecast
open FiniteInterpolation Thin Units Rows
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {l : List Closed} {t : Closed}

def requests (C R : Closed) (l : List Closed) :=
  l ++ l.map (compose (P C)) ++ l.map (compose L ∘ compose R)

def Meets (C R Q t : Closed) :=
  Trial.Good C Q (t ·ₗ Q) ∧ Beta (Q ·ₗ (t ·ₗ Q)) (R ·ₗ (t ·ₗ Q))

def Lands (C Q : Closed) := ∀ X, InRange C (Q ·ₗ X)

def Fails (C Q : Closed) := ∃ j, ¬ Fixed Q (row C j)

theorem meets (d : Retracts C R) (m : t ∈ l) (a : Response C R X (requests C R l) Q) :
    Meets C R Q t := by
  have h := a.2.1 _ ⟨t,List.mem_append_left _ (List.mem_append_left _ m),.refl⟩
  have v : Mask.Listed (requests C R l) Q (P C ·ₗ (t ·ₗ Q)) :=
    ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)),
      (comp _ _ _).symm⟩
  have b : Mask.Listed (requests C R l) Q (L ·ₗ (Q ·ₗ (t ·ₗ Q))) :=
    ⟨_,List.mem_append_right _ (List.mem_map_of_mem m),
      (Beta.app .refl (h.trans (comp _ _ _).symm)).trans (comp _ _ _).symm⟩
  exact ⟨⟨⟨a.1 _,(a.2.1 _ v).trans (d.2 _ ⟨_,.refl⟩)⟩,
    (a.2.1 _ b).trans (d.2 _ (involution (a.1 _)).1)⟩,h⟩

theorem cancelAfter (a : InRange C (Q ·ₗ X)) (b : InRange C (F ·ₗ X))
    (e : Beta (after Q ·ₗ X) (after F ·ₗ X)) : Beta (Q ·ₗ X) (F ·ₗ X) :=
  (involution a).2.symm.trans ((Beta.app .refl
    ((afterApply _ _).symm.trans (e.trans (afterApply _ _)))).trans (involution b).2)

theorem choose (r : Realizes n C) (d : Retracts C R) (u : Units C)
    (l p : List Closed) : ∃ Q, Lands C Q ∧ Fails C Q ∧
      (∀ t ∈ l, Meets C R Q t) ∧ ∀ H ∈ p, ¬ SameSlots (after Q) H := by
  let a := fun i => response r d u (requests C R l) (witness i)
  let f := fun i => Classical.choose (a i)
  have v (i) : Response C R (witness i) (requests C R l) (f i) :=
    Classical.choose_spec (a i)
  have one (i j : Nat) (H : Closed) (b : SameSlots (after (f i)) H)
      (c : SameSlots (after (f j)) H) : i = j := by
    apply witnessDistinct
    apply separate r (v i) (v j)
    intro k _
    exact cancelAfter ((v i).1 _) ((v j).1 _) ((b _ ⟨_,_,.refl⟩).trans
      (c _ ⟨_,_,.refl⟩).symm)
  obtain ⟨i,_,h⟩ := room p (fun j H => SameSlots (after (f j)) H) one
  obtain ⟨j,_,w⟩ := changes r (v i)
  exact ⟨_,(v i).1,⟨j,w⟩,fun _ m => meets d m (v i),h⟩

end FrontierResearch.SlotReturns.Demand
