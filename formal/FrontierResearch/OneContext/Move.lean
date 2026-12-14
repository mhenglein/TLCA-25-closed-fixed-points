import FrontierResearch.OneContext.Families
import FrontierResearch.RawChange.Action

namespace FrontierResearch.OneContext.Move
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Families
open Paths (glue glued)

variable {S T : Families.Set} {x y z u v C R f : Closed}

/-- Keep the old answers on S, even when they differ. The old
    answer on T must be a common value. -/
theorem edit (d : Retracts C R) (k : Paths.Units C)
    (a : Maps C f) (b : At T f x) (l : InRange C x) (r : InRange C y)
    (p : Walk S T x y) :
    ∃ h, Maps C h ∧ (∀ z, S z → Beta (h ·ₗ z) (f ·ₗ z)) ∧ At T h y := by
  obtain ⟨g,_,s,t⟩ := (criterion d k l r).mp p
  obtain ⟨m,e⟩ := k x l
  let H := glue m f g
  refine ⟨plugArg R H,fun _ => (d.1 _).transport (argEq _ _ _),?_,?_⟩
  · intro z i
    have j : Beta (H ·ₗ z) (f ·ₗ z) :=
      (glued _ _ _ _).trans ((Beta.app .refl (s _ i)).trans (e _ (a z)).1)
    exact (argEq _ _ _).trans ((Beta.app .refl j).trans (d.2 _ (a z)))
  · intro z i
    have j : Beta (H ·ₗ z) y :=
      (glued _ _ _ _).trans ((Beta.app (.app .refl (b _ i)) (t _ i)).trans (e _ r).2)
    exact (argEq _ _ _).trans ((Beta.app .refl j).trans (d.2 _ r))

def Possible (C : Closed) (T : Families.Set) (y : Closed) :=
  ∃ H, Retracts C H ∧ At T H y

theorem change (k : Paths.Units C) (a : Possible C T x)
    (l : InRange C x) (r : InRange C y) (p : Walk (InRange C) T x y) :
    Possible C T y := by
  obtain ⟨f,d,b⟩ := a
  obtain ⟨h,m,v,j⟩ := edit d k d.1 b l r p
  exact ⟨h,⟨m,fun x i => (v x i).trans (d.2 x i)⟩,j⟩

theorem atOne (d : Retracts C R) (k : Paths.Units C) (r : InRange C y)
    (p : Walk (InRange C) (fun w => Beta w z) (R ·ₗ z) y) :
    ∃ H, Retracts C H ∧ Beta (H ·ₗ z) y := by
  obtain ⟨h,v,i⟩ := change k ⟨R,d,fun _ e => .app .refl e⟩ (d.1 _) r p
  exact ⟨_,v,i z .refl⟩

/-- A fixed change at one input may preserve every other answer on a set,
    regardless of its cardinality. -/
theorem transport (d : Retracts C R) (k : Paths.Units C) (r : InRange C y)
    (p : Walk S (fun w => Beta w z) (R ·ₗ z) y) :
    ∃ h, Maps C h ∧ (∀ x, S x → Beta (h ·ₗ x) (R ·ₗ x)) ∧ Beta (h ·ₗ z) y := by
  obtain ⟨h,m,v,i⟩ := edit d k d.1 (fun _ e => Beta.app .refl e) (d.1 _) r p
  exact ⟨_,m,v,i z .refl⟩

open RawChange.Action (Both Split left right)

theorem preserves {j : Rel} (theory : Theory j) (e : j z x)
    (a : S x) (b : T z) (p : Walk S T u v) : j v u := by
  induction p with
  | base h => exact theory.base h.symm
  | edge h =>
    obtain ⟨g,s,t⟩ := h
    exact along theory (context theory g e) (t z b) (s x a)
  | chain _ _ i k => exact theory.chain k i
  | apply _ _ i k => exact theory.apply i k

theorem protectedPair {p q : Rel} (h : Both C x y z p q) (s : S x) (t : S y)
    (b : T z) (a : Split C p q u) (e : Walk S T u v) : Split C p q v :=
  ⟨h.first.chain (preserves h.first h.toFirst s b e) a.1,
    h.second.chain (preserves h.second h.toSecond t b e) a.2⟩

end FrontierResearch.OneContext.Move
