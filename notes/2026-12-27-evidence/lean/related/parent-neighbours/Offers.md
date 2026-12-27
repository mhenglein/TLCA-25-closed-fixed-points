# Offers.lean

Historical Lean input for related/parent-neighbours. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Can release after earlier mergers plus a lower bound force one row
   with complete printing and no merger? This is a countermodel to
   the proposed numerical implication, not a model of lambda beta. -/
namespace Neighbours
set_option autoImplicit false
abbrev Ledger (A : Type) := A → Nat → Prop
abbrev Schedule (A : Type) := Nat → Ledger A → Ledger A
variable {A : Type}

def join (D R : Ledger A) : Ledger A :=
  fun i h => D i h ∨ ∃ p, R i p ∧ p ≤ h
def history (R : Schedule A) : Nat → Ledger A
  | 0 => fun _ _ => False
  | k+1 => join (history R k) (R k (history R k))
def Recorded (R : Schedule A) : Ledger A :=
  fun i h => ∃ k, history R k i h
def Issued (R : Schedule A) : Ledger A :=
  fun i p => ∃ k, R k (history R k) i p

variable {R : Schedule A} {i : A} {p q h j k : Nat}
theorem advance (x : history R j i h) (e : j ≤ k) : history R k i h := by
  induction e with
  | refl => exact x
  | step _ ih => exact Or.inl ih

theorem earlier (x : history R k i h) :
    ∃ j p, j < k ∧ R j (history R j) i p ∧ p ≤ h := by
  induction k with
  | zero => exact x.elim
  | succ k ih =>
    rcases x with d | ⟨p,o,b⟩
    · obtain ⟨j,p,t,v,w⟩ := ih d
      exact ⟨j,p,by omega,v,w⟩
    · exact ⟨k,p,by omega,o,b⟩

theorem certificates (R : Schedule A) (i : A) (h : Nat) :
    Recorded R i h ↔ ∃ p, Issued R i p ∧ p ≤ h := by
  constructor
  · rintro ⟨k,d⟩
    obtain ⟨j,p,_,o,b⟩ := earlier d
    exact ⟨p,⟨j,o⟩,b⟩
  · rintro ⟨p,⟨j,o⟩,b⟩
    exact ⟨j+1,Or.inr ⟨p,o,b⟩⟩

def Minimal (D : Ledger A) (i : A) (h : Nat) :=
  D i h ∧ ∀ j, D i j → h ≤ j

theorem minimal (D : Ledger A) (d : D i h) : ∃ p, Minimal D i p := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
      classical
      by_cases least : ∀ j, D i j → h ≤ j
      · exact ⟨h,d,least⟩
      have drop : ∃ j, D i j ∧ j < h := by
        apply Classical.byContradiction
        intro miss
        apply least
        intro j e
        exact Nat.le_of_not_gt (fun b => miss ⟨j,e,b⟩)
      obtain ⟨j,v,b⟩ := drop
      exact ih j b v

theorem tight (R : Schedule A) (i : A) (h : Nat) :
    Minimal (Recorded R) i h ↔ Minimal (Issued R) i h := by
  constructor
  · rintro ⟨d,l⟩
    obtain ⟨p,o,b⟩ := (certificates R i h).mp d
    have least : ∀ j, Issued R i j → h ≤ j :=
      fun j u => l j ((certificates R i j).mpr ⟨j,u,Nat.le_refl _⟩)
    exact ⟨(Nat.le_antisymm b (least p o)) ▸ o, least⟩
  · rintro ⟨d,l⟩
    refine ⟨(certificates R i h).mpr ⟨h,d,by omega⟩, ?_⟩
    intro j e
    obtain ⟨p,o,b⟩ := (certificates R i j).mp e
    exact Nat.le_trans (l p o) b

theorem noForcedExample (R : Schedule A) (complete : A → Prop)
    (test : ∀ i, complete i → ∃ p, Issued R i p) :
    ∀ i, complete i → ∃ h, Minimal (Recorded R) i h ∧ Minimal (Issued R) i h := by
  intro i e
  obtain ⟨p,o⟩ := test i e
  obtain ⟨h,k⟩ := minimal (Issued R) o
  exact ⟨h,(tight R i h).mpr k,k⟩

/-- Requiring a cost above the next row at every offer can leave
    every row with an empty ledger. No fairness assumption repairs
    this when all actual offers have the requirement. -/
theorem stops (R : Schedule Nat)
    (pay : ∀ k D i p, R k D i p → ∃ h, D (i+1) h ∧ h < p) :
    ∀ i p, ¬ Recorded R i p := by
  intro i p q
  obtain ⟨k,d⟩ := q
  induction k generalizing i p with
  | zero => exact d.elim
  | succ k ih =>
    rcases d with d|⟨q,o,_⟩
    · exact ih i p d
    · obtain ⟨p,e,_⟩ := pay k _ i q o
      exact ih (i+1) p e

#print axioms tight
#print axioms noForcedExample
#print axioms stops
end Neighbours


```
