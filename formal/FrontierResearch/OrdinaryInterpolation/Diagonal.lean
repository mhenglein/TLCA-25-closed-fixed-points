import FrontierResearch.OrdinaryInterpolation.Table

/-! Prescribe ordinary values on the test family so every closed map misses
    them on a final segment. The values occupy disjoint proper reversal cycles. -/
namespace FrontierResearch.OrdinaryInterpolation.Diagonal
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Copy Prefix Table Thin Sequence ZeroReturn.Sequence
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

def cell (C : Closed) (j i : Nat) :=
  out C (witness (2*j+1)) (witness (2*i+2))

theorem decode (r : Realizes n C) {i j : Nat} (e : Beta (cell C j i) (out C x y)) :
    Beta (witness (2*j+1)) x ∧ Beta (witness (2*i+2)) y := by
  rcases (r _ _ _ _).mp (recover e).1 with h | h | ⟨_,h,_⟩
  · exact h
  · exact (witnessNe (by omega) h.1).elim
  · rcases h with h | h
    · exact (witnessNe (by omega) h.1).elim
    · exact (witnessNe (by omega) h.2).elim

theorem distinct (r : Realizes n C) {k l : Nat}
    (e : Beta (cell C j i) (cell C k l)) : j = k ∧ i = l := by
  obtain ⟨a,b⟩ := decode r e
  have := witnessDistinct _ _ a
  have := witnessDistinct _ _ b
  omega

theorem disjoint (r : Realizes n C) (j i k l : Nat) :
    ¬ Beta (cell C j i) (L ·ₗ cell C k l) := by
  intro e
  have b := decode r (e.trans (exchange .refl))
  exact witnessNe (by omega) b.1

theorem bound (r : Realizes n C) (j : Nat) (t : Closed) :
    ∃ k, ∀ i ≥ k, ¬ Beta (cell C j i) t := by
  by_cases u : ∃ i, Beta (cell C j i) t
  · obtain ⟨i,b⟩ := u
    refine ⟨i+1,?_⟩
    intro l h e
    have := (distinct r (e.trans b.symm)).2
    omega
  exact ⟨0,fun i _ e => u ⟨i,e⟩⟩

theorem many (r : Realizes n C) (j : Nat) (l : List Closed) :
    ∃ i, ∀ t ∈ l, ¬ Beta (cell C j i) t := by
  obtain ⟨k,v⟩ := Thin.finite (T := fun t i => ¬ Beta (cell C j i) t)
    l (fun t _ => bound r j t)
  exact ⟨k,v k (Nat.le_refl k)⟩

def Avoids (E : Closed) (d : Nat → Closed) :=
  ∀ h : Closed, Late fun j => ¬ Beta (d j) (h ·ₗ (E ·ₗ get j))

def Separate (d : Nat → Closed) :=
  (∀ j k, Beta (d j) (d k) → j = k) ∧ ∀ j k, ¬ Beta (d j) (L ·ₗ d k)

theorem targets (r : Realizes n C) (E : Closed) :
    ∃ d, (∀ j, InRange C (d j)) ∧ Separate d ∧ Avoids E d := by
  let ok := fun j => many r j ((List.range (j+1)).map (fun i => prog i ·ₗ (E ·ₗ get j)))
  let d := fun j => cell C j (Classical.choose (ok j))
  refine ⟨d,fun j => onRange _ _ _,⟨fun _ _ e => (distinct r e).1,
    fun _ _ => disjoint r _ _ _ _⟩,?_⟩
  intro h
  obtain ⟨i,e⟩ := FiniteInterpolation.Sequence.listed h
  refine ⟨i,?_⟩
  intro j b u
  exact Classical.choose_spec (ok j) _ (List.mem_map.mpr
    ⟨i,List.mem_range.mpr (by omega),rfl⟩) (u.trans (.app e.symm .refl))

theorem rejected {E : Closed} {q d : Nat → Closed} (m : Avoids E d)
    (v : Writes E (fun i => after (q i)) d) (h : Closed) :
    ¬ FiniteInterpolation.Main.Represents q h := by
  intro r
  obtain ⟨j,u⟩ := m h
  exact u _ (Nat.le_refl j) (agrees r v j).symm

end FrontierResearch.OrdinaryInterpolation.Diagonal
