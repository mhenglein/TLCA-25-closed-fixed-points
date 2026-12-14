import FrontierResearch.OpenProbe.Carrier
import FrontierResearch.EquationStreams

/-! Distinct closed solutions selected from one term by projections.
    Extra equations are used only to contradict a putative β-equality. -/
namespace FrontierResearch.OpenProbe.Sequence
open T Factor BohmSeed Bohm Cancel Action Carrier
open Equations EquationStreams RawChange.Ground
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B F R Z D X Y : Closed}

/-- The family of answers is represented by one closed term. -/
def family (F R : Closed) : Closed :=
  lam (lam (closedIn (worker F R) ·ₗ state (var (some none)) (var none)))

theorem familyAt (F R P : Closed) :
    Beta (family F R ·ₗ P) (answer F R P) := by
  apply Beta.trans Beta.root
  have e : (some : Empty → Option Empty) = Empty.elim := by funext x; cases x
  simp only [answer,sub,stateSub,closedSub,up,plug,e]
  exact .refl

/-- This range argument works for any map D with two distinguished values.
    Pick Z before the two indices. -/
theorem separate (h : Shields Z (D ·ₗ X) (D ·ₗ Y)) (i j : Nat)
    (eq : Beta (D ·ₗ coord i Z) (D ·ₗ coord j Z)) : i = j := by
  apply Classical.byContradiction
  intro ne
  let w := fun n => if n = i then X else Y
  let t := EquationStreams.fill Z (max i j + 1) w
  have l : Extend Z t (coord i Z) X := by
    simpa only [w,if_true] using prefixEq Z Z w (Nat.lt_succ_of_le (Nat.le_max_left i j))
  have r : Extend Z t (coord j Z) Y := by
    simpa only [w,if_neg (Ne.symm ne)] using
      prefixEq Z Z w (Nat.lt_succ_of_le (Nat.le_max_right i j))
  exact h t (.chain (.apply (.base .refl) (.flip l)) (.chain (.base eq) (.apply (.base .refl) r)))

def solutions (F R Z : Closed) (i : Nat) := answer F R (coord i Z)

theorem many (f : ¬ Erases F) (r : ¬ Erases R) :
    ∃ Z : Closed, (∀ i, Fixed (action F R) (solutions F R Z i)) ∧
      ∀ i j, Beta (solutions F R Z i) (solutions F R Z j) → i = j := by
  let D := family F R
  have d : ¬ Beta (D ·ₗ ident) (D ·ₗ const ident) :=
    fun h => different f r ((familyAt _ _ _).symm.trans (h.trans (familyAt _ _ _)))
  obtain ⟨Z,ok⟩ := shield [(D ·ₗ ident,D ·ₗ const ident)] (by
    intro p m
    obtain rfl := List.mem_singleton.mp m
    exact d)
  refine ⟨Z,fun i => answerFixed _ _ _,?_⟩
  intro i j b
  exact separate (D := D) (X := ident) (Y := const ident)
    (ok (D ·ₗ ident,D ·ₗ const ident) (by simp)) i j
    ((familyAt _ _ _).trans (b.trans (familyAt _ _ _).symm))

theorem infinite (f : ¬ Erases F) (r : ¬ Erases R) :
    Infinite (action F R) := by
  obtain ⟨Z,a,b⟩ := many f r
  exact ⟨solutions F R Z,a,b⟩

end FrontierResearch.OpenProbe.Sequence
