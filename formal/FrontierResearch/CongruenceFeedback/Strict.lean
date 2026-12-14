import FrontierResearch.CongruenceFeedback.Certificate

/-! A closed injection that strictly weakens every nontrivial equation, including equations at divergent terms. -/
namespace FrontierResearch.CongruenceFeedback.Strict
open T RawChange.Ground RepresentedActions TestPair Diagonal Partition
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
open ReverseEdge.Descent (Below propagate)

def Trigger (J : Closed) (x y : Closed) := Extend (J ·ₗ x) (J ·ₗ y) x y

theorem search : Searchable Trigger := fun j x y => Certificate.find (app j x) (app j y) x y

theorem stable : Stable Trigger :=
  fun e m n h => Certificate.move h (.app e m) (.app e n) m n

def Strict (J : Closed) := ∀ x y, ¬ Beta x y → Below (J ·ₗ x) (J ·ₗ y) x y

theorem existsStrict : ∃ J, Strict J := by
  obtain ⟨J,p,q⟩ := construct search stable
  have safe (x y) (e : Trigger J x y) : Beta x y := Equations.collapse (p x y e) e
  have inj := q Beta beta safe
  exact ⟨J,fun x y h => ⟨fun e => h (inj x y e),
    context (generated _) _ (.add ⟨rfl,rfl⟩),fun e => h (safe x y e)⟩⟩

theorem injective (s : Strict F) (e : Beta (F ·ₗ X) (F ·ₗ Y)) : Beta X Y :=
  Classical.byContradiction fun h => (s X Y h).1 e

theorem cancel (s : Strict F) (h : Trigger F X Y) : Beta X Y :=
  Classical.byContradiction fun e => (s X Y e).2.2 h

theorem prohibit (s : Strict F) (e : Beta (H ·ₗ (F ·ₗ X)) X)
    (q : Beta (H ·ₗ (F ·ₗ Y)) Y) : Beta X Y :=
  cancel s (by
    unfold Trigger
    exact along (generated _) (context (generated _) H (.add ⟨rfl,rfl⟩)) e q)

theorem post (s : Strict F) (u : ∀ X, Beta (G ·ₗ X) (H ·ₗ (F ·ₗ X))) : Unique G :=
  ⟨point G,pointFixed _,fun Y h =>
    prohibit s ((u Y).symm.trans h) ((u _).symm.trans (pointFixed _))⟩

end FrontierResearch.CongruenceFeedback.Strict
