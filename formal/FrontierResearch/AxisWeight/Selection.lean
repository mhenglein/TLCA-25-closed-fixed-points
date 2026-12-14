import FrontierResearch.AxisWeight.Leak

/-! Test even an infinite selection by the part consisting of pairs of
    unequal zeros. When it is finite, every selected datum is the same.
    Count the fixed classes on all closed inputs. -/
namespace FrontierResearch.AxisWeight.Selection
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open AnchorRows AnchorRows.Count OpenLabels.Wait
variable {c : Stages.Data} {g : Rule} {s : SetOfPairs} {p q : Pair}

def Small (s : SetOfPairs) := ∃ l : List Pair, ∀ p : Pair,
  s.mem p → Zero p.1 → Zero p.2 → ¬ Beta p.1 p.2 → ∃ q ∈ l, E p q

def Same (c : Stages.Data) (s : SetOfPairs) :=
  ∀ p q, s.mem p → s.mem q → Beta (Z c p) (Z c q)

theorem bound {v : Nat → Pair} (l : List Pair)
    (h : ∀ i j, E (v i) (v j) → i = j) :
    ∃ n, ∀ i, n ≤ i → ∀ q ∈ l, ¬ E (v i) q := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons p l ih =>
    obtain ⟨n,t⟩ := ih
    by_cases a : ∃ i, E (v i) p
    · obtain ⟨j,e⟩ := a
      refine ⟨n + j + 1,?_⟩
      intro i m q f g
      rcases List.mem_cons.mp f with rfl|k
      · have := h i j (transE g (flipE e))
        omega
      exact t i (by omega) q k g
    · refine ⟨n,?_⟩
      intro i m q f g
      rcases List.mem_cons.mp f with rfl|k
      · exact a ⟨_,g⟩
      exact t i m q k g

variable (d : Search c s) (t : Table.Tape c g) (j : Table.Subrow g (rows d))
include t j

theorem selected (w : Leak.Wrong c p) : s.mem p ∧ s.mem diag ∧ Beta (Z c p) (Z c diag) := by
  rcases (Table.kernel t (supply d) j (p := p) (q := diag)).mp w.2.2.2 with k|k
  · have e := Leak.plain w k
    exact (w.2.2.1 (e.1.trans e.2.symm)).elim
  exact k

theorem small (a : Small s) : Same c s := by
  intro p q l h
  apply Classical.byContradiction
  intro n
  obtain ⟨v,w,e⟩ := Leak.infinite d l h n
  obtain ⟨z,r⟩ := a
  obtain ⟨i,b⟩ := bound (v := v) z (fun i k m => e i k (.inl m))
  have u := w i
  obtain ⟨_,m,y⟩ := r _ (selected d t j u).1 u.1 u.2.1 u.2.2.1
  exact b _ (Nat.le_refl _) _ m y

theorem withoutDiagonal (a : ¬ s.mem diag) : Same c s := by
  intro p q l h
  apply Classical.byContradiction
  intro n
  obtain ⟨v,w,_⟩ := Leak.infinite d l h n
  exact a (selected d t j (w 0)).2.1

omit t j

theorem positive (a : Same c s) (l : s.mem p) : target c flipMake p :=
  (flipApp _ _).trans (a _ _ (s.rev l) l)

include d
theorem countAll (a : Same c s) (l : s.mem p) (X : Closed) :
    Fixed (F c) X ↔ Beta X (Z c p) := by
  constructor
  · intro h
    have k : Beta (Call c flipMake X) X :=
      (flipApp _ _).trans ((reverseAll c X).symm.trans h)
    obtain ⟨_,m,_,e⟩ := (pinnedCall d ⟨_,l,positive a l⟩).mp k
    exact e.trans (a _ _ m l)
  · intro e
    exact (action (supply d) ⟨_,l,e⟩).trans
      ((swapped e).trans ((a _ _ (s.rev l) l).trans e.symm))

theorem unique (a : Same c s) (l : s.mem p) : Exactly (Fixed (F c)) 1 := by
  refine ⟨fun _ => Z c p, fun i j _ => Fin.ext (by omega),fun X => ?_⟩
  rw [countAll d a l X]
  exact ⟨fun h => ⟨0,h⟩,fun h => h.choose_spec⟩

end FrontierResearch.AxisWeight.Selection
