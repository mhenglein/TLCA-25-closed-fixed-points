import FrontierResearch.LiteralCoverage.Menus
import FrontierResearch.FastestPoint.Disjoint

/-! Move the starting term and the open term at the same speed.
For a zero, a fixed lead of complete developments is enough. -/
namespace FrontierResearch.LiteralCoverage.Window
open T Directed.Budget FastestPoint.Development FastestPoint.Disjoint
open FiniteSections.Live Menus Develop
set_option autoImplicit false
variable {A : Type} {m : T Unit} {W X : Closed} {a b : T A} {r : Nat}

theorem advance (p : Rounds r a b) (i : Nat) : Rounds r (step i a) (step i b) := by
  induction i generalizing a b with
  | zero => exact p
  | succ _ ih =>
    apply ih
    exact Directed.Budget.map dev (fun h => first (preserve (separate h))) p

theorem add (i j : Nat) (m : T A) : step i (step j m) = step (j+i) m := by
  induction j generalizing m with
  | zero => rw [Nat.zero_add]; rfl
  | succ _ ih =>
    rw [Nat.succ_add]
    exact ih (dev m)

theorem inside (z : OpenLabels.Wait.Zero X) (m : T Unit) (i : Nat) :
    step i (useAt m X) = useAt (step i m) (step i X) := by
  induction i generalizing X m with
  | zero => rfl
  | succ _ ih =>
    have d : Spine.NoBinder (fun _ : Unit => X) :=
      fun _ _ e => z _ (by rw [← e]; exact .refl)
    rw [step,useAt,Spine.pass d]
    exact ih (fun _ t => z _ (.step (all _) t)) _

theorem slide (h : ConstantOnZeros m W) (z : OpenLabels.Wait.Zero X) :
    ∃ b r, ∀ i, Rounds r (step i W)
      (useAt (step (b+i) m) (step (b+i) X)) := by
  obtain ⟨b,p⟩ := compareIff.mp (h X z)
  obtain ⟨_,u,v⟩ := p
  obtain ⟨r,t⟩ := count (v.trans (finishAt u))
  refine ⟨b,r,fun i => ?_⟩
  have w := advance t i
  rw [add,inside z] at w
  exact w

theorem cover (h : ConstantOnZeros m W) (z : OpenLabels.Wait.Zero X) :
    ∃ b, ∀ i j, b+i ≤ j → ∃ Y, Red X Y ∧ Red (step i W) (useAt (step j m) Y) := by
  obtain ⟨b,_,k⟩ := slide h z
  exact ⟨b,fun i j a => ⟨_,erase (path (b+i) X),
    (erase (k i)).trans (Probes.subRed _ (monotone m a))⟩⟩

end FrontierResearch.LiteralCoverage.Window
