import FrontierResearch.ReverseEdge.Signed

/-! With quietness, replace every nontrivial equation by a strictly weaker nontrivial one. -/
namespace FrontierResearch.ReverseEdge.Descent
open T Factor RawChange.Ground Slots Projection SwapLabels SlotReturns Selector Reset Fiber Perturb Signed
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
variable {g : Rel} {a b s t : Closed}

def Below (a b x y : Closed) :=
  ¬ Beta a b ∧ Extend x y a b ∧ ¬ Extend a b x y

theorem propagate (h : g X Y) (k : Theory g) (e : Extend X Y x y) : g x y := by
  refine least k ?_ e
  rintro _ _ ⟨rfl,rfl⟩
  exact h

theorem trans (p : Below a b s t) (q : Below s t x y) : Below a b x y :=
  ⟨p.1,propagate q.2.1 (generated _) p.2.1,
    fun e => p.2.2 (propagate e (generated _) q.2.1)⟩

theorem entry (k : Theory g) (r : Realizes n C) (p : g a b) : g (label C a b) (alpha C) :=
  k.chain (labels k p (hold k _)) (k.base (Reset.same r .refl .refl))

theorem reset (k : Theory g) (r : Realizes n C) (d : Retracts C R) (h : g a b) :
    g (Signed.test C a b) (R ·ₗ Signed.test C a b) := by
  have u : g (Signed.test C a b) (anchor C) :=
    slots k (hold k _) (entry k r h)
  exact k.chain u (k.flip (k.chain (context k R u) (k.base (d.2 _ (onRange _ _ _)))))

theorem off (r : Realizes n C) (d : Retracts C R) (e : ¬ Beta a b) :
    ¬ Beta (Signed.test C a b) (R ·ₗ Signed.test C a b) :=
  fun p => e (collision r ((Cancel.dataIff r).mp ((d.1 _).transport p)))

def next (C t x y : Closed) := Signed.test C (mark C t x y) (anchor C)

theorem marked (k : Theory g) (r : Realizes n C) (h : g x y) :
    g (mark C t x y) (anchor C) := by
  have j := boxEq k (hold k t) h
  exact slots k (entry k r j) (entry k r (k.flip j))

theorem strict (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (next C t x y)) (e : ¬ Beta x y) :
    Below (next C t x y) (R ·ₗ next C t x y) x y := by
  have v : ¬ Beta (mark C t x y) (anchor C) := fun h => e ((isDefault r).mp h)
  refine ⟨off r d v,reset (generated _) r d (marked (generated _) r (.add ⟨rfl,rfl⟩)),?_⟩
  exact fun h => v (detects r d u (onRange _ _ _) (onRange _ _ _) s (marked (generated _) r h))

end FrontierResearch.ReverseEdge.Descent
