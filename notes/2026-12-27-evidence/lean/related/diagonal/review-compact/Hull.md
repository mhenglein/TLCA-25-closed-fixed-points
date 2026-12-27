# Hull.lean

Historical Lean input for related/diagonal/review-compact. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- Risk for the oracle reduction: a missing point has no known last
   zero stage. Do we obtain a known missed *input*, and do the blocked
   tests give sound clauses on every other operator?
   Syntax compilation, effectivity and beta semantics are separate. -/
namespace Hull
set_option autoImplicit false
abbrev PredN := Nat → Prop
def Inc (A B : PredN) := ∀ i, A i → B i
def Choice (A B V : PredN) :=
  (∀ i, V i → A i → B i) ∧ (Inc A B → ∀ i, V i)

def Codes (A : PredN) (c : Nat → Option Nat) :=
  ∀ i, A i ↔ ∃ k, c k = some i
def D (B : PredN) (c : Nat → Option Nat) (s : Nat) :=
  ∀ k, k ≤ s → ∀ i, c k = some i → B i
def Miss (P : PredN) (k : Nat) := ∀ s, k ≤ s → ¬P s
def Often (P : PredN) := ∀ i, ∃ s, i ≤ s ∧ P s

theorem missed {A B : PredN} {c : Nat → Option Nat} (codes : Codes A c)
    {i : Nat} (a : A i) (b : ¬B i) :
    ∃ k, c k = some i ∧ Miss (D B c) k := by
  obtain ⟨k,e⟩ := (codes i).mp a
  exact ⟨k,e,fun s le p => b (p k le i e)⟩

theorem lower {A B V : PredN} {c : Nat → Option Nat} (codes : Codes A c)
    (openLaw : ∀ i, (∃ k, c k = some i ∧ Miss (D B c) k) → ¬V i)
    (exclusion : Often (D B c) → ∀ i, V i) :
    Choice A B V := by
  constructor
  · intro i v a
    apply Classical.byContradiction
    exact fun b => openLaw i (missed codes a b) v
  · intro inc
    apply exclusion
    intro i
    exact ⟨i,Nat.le_refl i,fun k _ j e => inc j ((codes j).mpr ⟨k,e⟩)⟩

theorem upper {A B V : PredN} (h : Choice A B V)
    (A' B' : PredN) (models : ∀ i, V i → A' i → B' i) :
    (∀ i, V i → A i → B i) ∧ (Inc A B → Inc A' B') :=
  ⟨h.1,fun inc i => models i (h.2 inc i)⟩

-- The relativized index test for a c.e.-in-K oracle.
theorem early (trace : Nat → Option Nat) (value : Nat) (cut : Nat)
    (stable : ∀ s, cut ≤ s → trace s = some value)
    (entry : Nat → Prop)
    (forbid : ∀ t, entry t → (∀ u, u<t → ¬entry u) → trace t ≠ some value) :
    (∃ t, entry t) ↔ ∃ t, t<cut ∧ entry t := by
  constructor
  · rintro ⟨n,h⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases a : n<cut
      · exact ⟨_,a,h⟩
      by_cases b : ∃ t, t<n ∧ entry t
      · obtain ⟨t,l,v⟩ := b
        exact ih t l v
      exact (forbid n h (fun u l e => b ⟨u,l,e⟩) (stable n (by omega))).elim
  · rintro ⟨t,_,e⟩
    exact ⟨_,e⟩
#print axioms lower
#print axioms upper
#print axioms early
end Hull

```
