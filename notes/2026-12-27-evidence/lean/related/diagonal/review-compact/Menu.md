# Menu.lean

Historical Lean input for related/diagonal/review-compact. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- Quantifier risk for the domination argument. A genuine transcript
   may leave extra candidates, only one has to cover exactly the survivors.
   The coding of transcripts and the recursion theorem are external. -/
namespace Menu
set_option autoImplicit false
abbrev PredN := Nat → Prop
def Good (D W : PredN) :=
  (∀ x, D x → ¬W x) ∧ ((∀ x, ¬D x) → ∀ x, W x)
def Surv (D : PredN) (W : Nat → PredN) (early : Nat → Nat → Nat → Prop)
    (b : Nat) (g : Nat → Nat) (j : Nat) :=
  j ≤ b ∧ (∀ x, D x → ¬W j x) ∧
  (∀ x, early j x (g x) ∨ ∃ y, y ≤ g x ∧ D y)

theorem noMenu (D S T : PredN) (W R : Nat → PredN)
    (live : ∃ j, S j)
    (ok : ∀ j, S j → Good D (W j))
    (cover : ∀ x, T x → ∀ j, S j → R x j)
    (exactOne : ∃ x, T x ∧ ∀ j, R x j → S j)
    (diag : ∀ x, D x ↔ T x ∧ ∀ j, R x j → W j x) : False := by
  obtain ⟨j,s⟩ := live
  have none : ∀ x, ¬D x := by
    intro x h
    obtain ⟨t,a⟩ := (diag x).1 h
    exact (ok j s).1 x h (a j (cover x t j s))
  obtain ⟨x,t,f⟩ := exactOne
  exact none x ((diag x).2 ⟨t,fun i r => (ok i (f i r)).2 none x⟩)

theorem noClock (D T : PredN) (W R : Nat → PredN) (early : Nat → Nat → Nat → Prop)
    (b j : Nat) (g f : Nat → Nat)
    (ok : Good D (W j)) (le : j ≤ b) (dom : ∀ x, f x ≤ g x)
    (suc : ∀ x, early j x (f x) ∨ ∃ y, y ≤ f x ∧ D y)
    (byStage : ∀ i x t, early i x t → W i x)
    (mono : ∀ i x s t, s ≤ t → early i x s → early i x t)
    (cover : ∀ x, T x → ∀ i, Surv D W early b g i → R x i)
    (exactOne : ∃ x, T x ∧ ∀ i, R x i → Surv D W early b g i)
    (diag : ∀ x, D x ↔ T x ∧ ∀ i, R x i → W i x) : False := by
  apply noMenu D (Surv D W early b g) T W R _ _ cover exactOne diag
  · refine ⟨j,le,ok.1,fun x => ?_⟩
    rcases suc x with a | ⟨y,h,d⟩
    · exact .inl (mono j x _ _ (dom x) a)
    · exact .inr ⟨y,Nat.le_trans h (dom x),d⟩
  · intro i s
    refine ⟨s.2.1,fun empty x => ?_⟩
    rcases s.2.2 x with a | ⟨y,_,d⟩
    · exact byStage _ _ _ a
    · exact (empty y d).elim
#print axioms noMenu
#print axioms noClock
end Menu

```
