import FrontierResearch.CongruenceFeedback.Kernel

/-! One layer anywhere around a cycle suffices. A later iterate may use arbitrary additional closed calls. -/
namespace FrontierResearch.CongruenceFeedback.Systems
open T RawChange.Ground Partition Diagonal _root_.FrontierResearch.CongruenceFeedback.Guard Slots
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (Periodic it times itCongr box)
open Equations (Extend)
variable {a b : Closed} {f g : Closed → Closed}

def Guarded (J : Closed) (f : Closed → Closed) := ∀ x y, Layer J x y (f x) (f y)

theorem constant (F X : Closed) : Guarded F (fun _ => X) := fun _ _ => .base .refl

theorem gate (F H : Closed) : Guarded F (fun x => F ·ₗ (H ·ₗ x)) := call F H

theorem apply (m : Guarded F f) (n : Guarded F g) : Guarded F (fun x => f x ·ₗ g x) :=
  fun x y => .apply (m x y) (n x y)

theorem data (m : Guarded F f) (n : Guarded F g) : Guarded F (fun x => box (f x) (g x)) :=
  fun x y => boxEq (generated _) (m x y) (n x y)

theorem slot (m : Guarded F f) (n : Guarded F g) : Guarded F (fun x => enc (f x) (g x)) :=
  fun x y => slots (generated _) (m x y) (n x y)

theorem transport (m : Guarded F f) (e : ∀ x, Beta (f x) (g x)) : Guarded F g :=
  fun x y => along (generated _) (m x y) (e x) (e y)

theorem close (p : Extend X Y x y) : Layer F X Y (F ·ₗ x) (F ·ₗ y) := by
  let test := fun a b => ∀ H : Closed, Layer F X Y (F ·ₗ (H ·ₗ a)) (F ·ₗ (H ·ₗ b))
  have k : Theory test := by
    constructor
    · exact fun h _ => .base (.app .refl (.app .refl h))
    · exact fun h t => .flip (h t)
    · exact fun w h t => .chain (w t) (h t)
    · intro a b u v h q t
      exact .chain
        (along (generated _) (h (plugFn t u)) (.app .refl (fnEq _ _ _)) (.app .refl (fnEq _ _ _)))
        (along (generated _) (q (plugArg t b)) (.app .refl (argEq _ _ _)) (.app .refl (argEq _ _ _)))
  have e : test x y := ReverseEdge.Descent.propagate (fun H => call F H X Y) k p
  exact along (generated _) (e ident) (.app .refl (identFixed _)) (.app .refl (identFixed _))

theorem before (m : Guarded F f) (H : Closed) : Guarded F (fun x => f (H ·ₗ x)) := by
  intro x y
  refine propagateCalls (generated _) ?_ (m _ _)
  intro K
  exact close (context (generated _) K (context (generated _) H (.add ⟨rfl,rfl⟩)))

theorem unique (p : Contractive F) (h : Guarded F f) (u : Beta (f X) X) (v : Beta (f Y) Y) :
    Beta X Y := p _ _ (along (generated _) (h X Y) u v)

theorem powers (p : Contractive F) (h : Guarded F (it G (k+1))) (a : Periodic G X) :
    Beta X (point G) := by
  obtain ⟨m,e⟩ := a
  have v := times e (k+1)
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm,Injective.itAdd] at v
  have t : Guarded F (it G (k+1 + m * (k+1))) := by
    intro x y
    rw [Injective.itAdd,Injective.itAdd]
    induction m * (k+1) with
    | zero => exact h x y
    | succ n ih => exact context (generated _) G ih
  apply unique p t _ (Tail.fixedIter (pointFixed _) _)
  rw [Injective.itAdd]
  exact v

end FrontierResearch.CongruenceFeedback.Systems
