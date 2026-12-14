import FrontierResearch.InterpolationKernel.Gate

/-! The varying map inside a test must be the composite itself. We prepare
two tests on the old map and then select an index for each finite list. -/
namespace FrontierResearch.InterpolationKernel.Compose
open T Projection Slots Gate FiniteInterpolation Thin Trial Sequence
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open DeedBox.Missed (post applyPost)
open OrdinaryInterpolation.Copy (protect)
open OrdinaryInterpolation.Prefix (through)
open ZeroReturn.Sequence (prog)

def Keeps (W : Closed) := ∀ a b, Fixed W (enc a b)
def comp (W : Closed) : Closed := lam (lam (var (some none) ·ₗ (ren some (ren some W) ·ₗ var none)))

theorem compAt (W R : Closed) : Beta (comp W ·ₗ R) (post R W) := by
  apply Beta.trans Beta.root
  rw [sub,sub,sub,sub,Head.shift,cancel]
  exact .refl

theorem composed (p : Keeps X) (r : Retracts C R) : Retracts C (post R X) :=
  OneContext.Local.full.mp fun _ => through _ p (OneContext.Local.full.mpr r _)
    (OneContext.Local.full.mpr r _)

theorem test (p : Keeps X) (a : Good C R y) (b : Good C R (X ·ₗ y)) :
    Good C (post R X) y := by
  refine ⟨through _ p b.1 a.1,?_⟩
  have w := protect p _ (involution b.1.1).1
  have d : Beta (L ·ₗ (post R X ·ₗ y)) (L ·ₗ (R ·ₗ (X ·ₗ y))) := .app .refl (applyPost _ _ _)
  exact (applyPost _ _ _).trans ((Beta.app .refl ((Beta.app .refl d).trans w)).trans
    (b.2.trans d.symm))

theorem localRun (p : Keeps X) (a : Runs C q) (t : Closed) :
    Late fun j => Good C (post (q j) X) (t ·ₗ post (q j) X) := by
  let f := post t (comp X)
  obtain ⟨k,h⟩ := bothLate (a f) (a (post X f))
  refine ⟨k,fun i b => ?_⟩
  have e : Beta (f ·ₗ q i) (t ·ₗ post (q i) X) :=
    (applyPost _ _ _).trans (.app .refl (compAt _ _))
  exact test p (transport .refl e (h i b).1)
    (transport .refl ((applyPost _ _ _).trans (.app .refl e)) (h i b).2)

variable {W : Nat → Closed}
def mix (q W : Nat → Closed) (f : Nat → Nat) (i : Nat) := post (q (f i)) (W i)

theorem schedule (p : ∀ i, Keeps (W i)) (a : Runs C q) :
    ∃ f, (∀ i, i ≤ f i) ∧ Runs C (mix q W f) := by
  have go (i : Nat) := finite
    (T := fun k j => Good C (post (q j) (W i)) (prog k ·ₗ post (q j) (W i)))
    (List.range (i+1)) (fun k _ => localRun (p i) a (prog k))
  let f := fun i => i + Classical.choose (go i)
  refine ⟨f,fun i => Nat.le_add_right _ _,fun t => ?_⟩
  obtain ⟨k,e⟩ := listed t
  exact ⟨k,fun i b => transport .refl (.app e .refl)
    (Classical.choose_spec (go i) (f i) (Nat.le_add_left _ _) k (List.mem_range.mpr (by omega)))⟩

theorem limit {f : Nat → Nat} (a : ∀ i, i ≤ f i) (h : Settles q) (g : Settles W) :
    Settles (mix q W f) := by
  intro x
  obtain ⟨Y,k,t⟩ := g x
  obtain ⟨Z,j,u⟩ := h Y
  exact ⟨Z,k+j,fun i b => (applyPost _ _ _).trans
    ((Beta.app .refl (t i (by omega))).trans (u (f i) (by have := a i; omega)))⟩

theorem fixes (a : Runs C q) (e : InRange C X) : Late fun i => Fixed (q i) X := by
  obtain ⟨Y,p⟩ := e
  obtain ⟨k,h⟩ := constant a Y
  exact ⟨k,fun i b => (Beta.app .refl p).trans ((h i b).1.2.trans p.symm)⟩

end FrontierResearch.InterpolationKernel.Compose
