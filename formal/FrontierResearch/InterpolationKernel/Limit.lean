import FrontierResearch.InterpolationKernel.Bounds

/-! Thin the schedule only after saving the pointwise limits. Distinguish
ordinary inputs from fixed classes of expressions involving the varying map. -/
namespace FrontierResearch.InterpolationKernel.Limit
open T Projection Slots Gate FiniteInterpolation Thin Trial Sequence Compose Bounds
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open FiniteInterpolation.Main (CountAt Represents)
open FiniteInterpolation.Count (separate exhaust)
open DeedBox.Missed (post)

theorem beforeAfter (a : Runs C q) : Settles q ↔ Settles (fun i => after (q i)) := by
  constructor
  · intro g x
    obtain ⟨Y,k,t⟩ := g x
    exact ⟨L ·ₗ Y,k,fun i b => (afterApply _ _).trans (.app .refl (t i b))⟩
  · intro g x
    obtain ⟨Y,k,t⟩ := g x
    obtain ⟨j,u⟩ := constant a x
    refine ⟨L ·ₗ Y,k+j,fun i b => ?_⟩
    have d := (involution (u i (by omega)).1.1).2
    exact d.symm.trans (.app .refl ((afterApply _ _).symm.trans (t i (by omega))))

theorem save (a : Runs C q) (g : Settles q) (b : Limited q) {f : Nat → Nat}
    (h : ∀ i, i ≤ f i) :
    Runs C (fun i => q (f i)) ∧ Settles (fun i => q (f i)) ∧ Limited (fun i => q (f i)) := by
  constructor
  · intro t
    obtain ⟨k,e⟩ := a t
    exact ⟨k,fun i w => e (f i) (Nat.le_trans w (h i))⟩
  constructor
  · intro x
    obtain ⟨Y,k,e⟩ := g x
    exact ⟨Y,k,fun i w => e (f i) (Nat.le_trans w (h i))⟩
  · intro i x o
    apply b i x
    intro k
    obtain ⟨j,d,p⟩ := o k
    exact ⟨f j,Nat.le_trans d (h j),p⟩

def Strong (C : Closed) (n : Nat) (q : Nat → Closed) :=
  Stable q ∧ Runs C q ∧ CountAt C q n ∧ Settles q ∧ Settles (fun i => after (q i)) ∧
    Limited q ∧ ∀ H, ¬ Represents q H

theorem make (e : SwapLabels.Realizes n C) (a : Runs C q) (g : Settles q) :
    ∃ r, Strong C n r ∧ ((∀ i, Retracts C (q i)) → ∀ i, Retracts C (r i)) := by
  obtain ⟨m,w⟩ := Print.build
  have keep : ∀ i, Keeps (current m C i) := fun _ => Gate.closed _
  obtain ⟨f,c,h⟩ := schedule keep a
  have l := Compose.limit c g (every w C)
  have b := limited e w a c
  obtain ⟨p,d,v⟩ := settle (mix q (current m C) f)
  obtain ⟨u,y,t⟩ := save h l b d
  refine ⟨_,⟨v,u,⟨separate e _,exhaust e v u⟩,y,(beforeAfter u).mp y,t,noSingle t⟩,?_⟩
  exact fun all i => composed (keep _) (all _)

theorem criterion (e : SwapLabels.Realizes n C) :
    (∃ q, Runs C q ∧ Settles (fun i => after (q i))) ↔ ∃ q, Strong C n q := by
  constructor
  · rintro ⟨q,a,g⟩
    obtain ⟨r,h,_⟩ := make e a ((beforeAfter a).mpr g)
    exact ⟨r,h⟩
  rintro ⟨q,_,u,_,_,h,_⟩
  exact ⟨q,u,h⟩

theorem retracts (e : SwapLabels.Realizes n C) (d : Retracts C R) :
    ∃ q, Strong C n q ∧ ∀ i, Retracts C (q i) ∧ Exactly (Fixed (after (q i))) (n+1) := by
  have h : Runs C (fun _ => R) := fun _ =>
    ⟨0,fun _ _ => ⟨OneContext.Local.full.mpr d _,d.2 _ (involution (d.1 _)).1⟩⟩
  obtain ⟨q,b,r⟩ := make e h (fun x => ⟨R ·ₗ x,0,fun _ _ => .refl⟩)
  have g := r fun _ => d
  exact ⟨q,b,fun i => ⟨g i,unrestricted e (g i)⟩⟩

end FrontierResearch.InterpolationKernel.Limit
