import FrontierResearch.VisibleRecursion.Rates

/-! Two sufficient conditions for infinitely many closed β-fixed classes.
    Neither requires a normal or recurrent point. -/
namespace FrontierResearch.VisibleRecursion.Main
open T BohmView BohmSeed Bohm Directed.Budget Time Rates Transfer
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

/-- A failure of the uniform depth bound, always with the same slope. -/
def Visible (F Z : Closed) : Prop :=
  ∃ h, ∀ b, ∃ (H : Closed) (v : View Empty) (p k : Nat),
    Within p (H ·ₗ Z) v ∧ p+b ≤ h*k ∧ ¬ Reads (H ·ₗ it F k Probes.loopZero) v

theorem depth (z : Tail.twiceDeep F Z) (d : Visible F Z) : Infinite F := by
  apply Classical.byContradiction
  intro a
  obtain ⟨h,w⟩ := d
  obtain ⟨b,c⟩ := sublinear a z h
  obtain ⟨H,v,p,k,u,e,f⟩ := w b
  exact f (c H v p k u e _)

theorem fixedDepth (z : Fixed F Z) (d : Visible F Z) : Infinite F :=
  depth (Tail.periodDeep ⟨0,z⟩) d

/-- Even a missing view counts as a gap. If both points have the view,
    the comparison tests the least cost by excluding every cheaper proof. -/
def Gap (X Y : Closed) : Prop :=
  ∃ r, ∀ b, ∃ (H : Closed) (v : View Empty) (p : Nat),
    Within p (H ·ₗ X) v ∧ ∀ q, Within q (H ·ₗ Y) v → (r+1)*p+b < r*q

theorem separation (x : Injective.Periodic F X) (y : Injective.Periodic F Y)
    (d : Gap X Y) : Infinite F := by
  apply Classical.byContradiction
  intro a
  obtain ⟨r,w⟩ := d
  obtain ⟨b,c⟩ := synchronized a x y r
  obtain ⟨H,v,p,u,e⟩ := w b
  obtain ⟨q,g,f⟩ := c H v p u
  exact Nat.not_lt_of_ge f (e q g)

theorem fixedSeparation (x : Fixed F X) (y : Fixed F Y) (d : Gap X Y) : Infinite F :=
  separation ⟨0,x⟩ ⟨0,y⟩ d

theorem different (d : Gap X Y) : ¬ Beta X Y := by
  intro e
  obtain ⟨r,w⟩ := d
  obtain ⟨j,b⟩ := compareIff.mp e.symm
  obtain ⟨H,v,p,u,f⟩ := w (r*j)
  have z := f _ (shiftTime b u)
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul] at z
  omega

/-- The ordinary view conclusion extends from fixed points to all
    second deep inputs, with no restriction on the observation. -/
theorem share (a : ¬ Infinite F) (z : Tail.twiceDeep F Z) (x : Tail.deep F X)
    (d : Reads (H ·ₗ Z) v) : Reads (H ·ₗ X) v := by
  obtain ⟨p,u⟩ := budget d
  obtain ⟨b,c⟩ := sublinear a z 1
  obtain ⟨t,r⟩ := x (p+b)
  exact Observes.beta (c H v p (p+b) u (by omega) t) (.app .refl r)

end FrontierResearch.VisibleRecursion.Main
