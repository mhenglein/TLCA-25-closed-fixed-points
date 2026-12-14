import FrontierResearch.TheoryReturn.Scalar

/-! One sequence for both constructions. Even an arbitrary assignment
    preserving single equations cannot take the two new labels to prescribed
    earlier targets when a total row distinguishes them. -/
namespace FrontierResearch.TheoryReturn.Consequences
open T Factor Slots Recurrence LiteralReturn Stages SuffixReturn Rules Anchors Projection SwapLabels
local infixl:70 " ·ₗ " => T.app

open Search (Scalar)
open ZeroReturn.Sequence (Universal)
open RawChange.Ground (generated along context)
open Maps (Total Incoming answer answerApply)
variable {C U V X Y : Closed} {w : Nat → Closed} {c d : Data} {f : Family} {j : Nat}

def Miss (C x : Closed) :=
  ¬ Scalar C x ∧ (∀ p, ¬ Beta x (name C p)) ∧
  ¬ Hit C (enc x x) ∧ ¬ InRange C (enc x x)

theorem pins (v : Covers c) : TheoryReturn.Scalar.Pins (op c 0) (op c 1) :=
  ⟨(dataEquations v _ _).1,(dataEquations v _ _).1⟩

theorem joint (u : Universal w)
    (s : Table.ListData c f) (m : Descent.Numbers c) (z : Close c f)
    (h : Requests c f) (v : Covers c) (t : First.Schedule d) (b : Covers d) :
    ∃ n, ∀ i ≥ n, OpenLabels.Wait.Zero (w i) ∧ Fixed L (enc (w i) (w i)) ∧
      Miss (op c 0) (w i) ∧ Miss (op d 0) (w i) := by
  obtain ⟨n,a⟩ := TheoryReturn.Scalar.eventual u (Table.exactKernel s z h v) (pins v)
    (fun k => narrow s m z h v (k _))
  obtain ⟨l,r⟩ := TheoryReturn.Scalar.eventual u (First.kernel t b) (pins b)
    (fun k => wide t (.inr rfl) (.inr rfl) (k _))
  exact ⟨max n l,fun i k => ⟨u.1 i,swap _ _,a i (by omega),r i (by omega)⟩⟩

def Preserves (F : Closed → Closed) :=
  ∀ x y, Equations.Extend x y (F x) (F y)

theorem closed (U : Closed) : Preserves (fun x => U ·ₗ x) :=
  fun _ _ => context (generated _) U (.add ⟨rfl,rfl⟩)

theorem noBridge (k : ¬ Scalar C X) {a b : Closed}
    (l : Equations.Extend X (name C diag) Y a)
    (b' : Equations.Extend X (name C transposed) Y b)
    (r : ∀ Z, ∃ p, Beta (U ·ₗ Z) (name C p))
    (u : Beta (U ·ₗ a) (name C diag))
    (v : Beta (U ·ₗ b) (name C transposed)) : False := by
  obtain ⟨p,d⟩ := r Y
  exact k ⟨p,along (generated _) (context (generated _) U l) d u,
    along (generated _) (context (generated _) U b') d v⟩

theorem noAssignment (k : ¬ Scalar C X) (F : Closed → Closed) (e : Preserves F)
    (r : ∀ Y, ∃ p, Beta (U ·ₗ Y) (name C p))
    (l : Beta (U ·ₗ F (name C diag)) (name C diag))
    (b : Beta (U ·ₗ F (name C transposed)) (name C transposed)) : False :=
  noBridge k (e _ _) (e _ _) r l b

theorem noScalar (s : Table.ListData c f) (m : Descent.Numbers c) (z : Close c f)
    (h : Requests c f) (v : Covers c) :
    ¬ Scalar (op c 0) (op c 1 ·ₗ mixed c diag transposed) := by
  intro k
  exact narrow s m z h v (TheoryReturn.Scalar.applyPins (pins v).1 (pins v).2 k)

theorem noOld (s : Table.ListData c f) (m : Descent.Numbers c) (z : Close c f)
    (h : Requests c f) (v : Covers c) (i : Incoming c f) (t : Total f j)
    (F : Closed → Closed) (e : Preserves F)
    (l : f.graph j (F (name (op c 0) diag)) diag)
    (b : f.graph j (F (name (op c 0) transposed)) transposed) : False := by
  apply noAssignment (noScalar s m z h v) F e (U := answer c j false) _
    (answerApply i l false) (answerApply i b false)
  intro Y
  obtain ⟨p,u⟩ := t Y
  exact ⟨p,answerApply i u false⟩

theorem assignment (r : Realizes 1 C)
    (q : Closed → Pair)
    (p : ∀ a, E (q (Anchors.point C a)) a)
    (s : Preserves (fun x => name C (q x))) (X : Closed) : Hit C X := by
  have e (a : Pair) : Beta (name C (q (Anchors.point C a))) (name C a) :=
    (r _ _ _ _).mpr (p a)
  exact ⟨q X,.chain (s _ _) (.base (e _)),.chain (s _ _) (.base (e _))⟩

theorem needed (k : Realizes 1 C) (h : Laws C U V) (X : Closed) : Scalar C X :=
  TheoryReturn.Scalar.diagonal k (Anchors.necessary h _)

/-- A consequence for the actual proposed maps. Reversal uses exactness,
    including the class with two different orientations. -/
theorem realized (k : Realizes 1 C) (h : Laws C U V) :
    (∀ X, Scalar C X) ∧
    (∀ a b, Beta (V ·ₗ out C a b) (label C b a)) ∧
    Exactly (Fixed (after (assemble U V))) 2 ∧
    ∀ X, Beta (after (assemble U V) ·ₗ (after (assemble U V) ·ₗ
      (after (assemble U V) ·ₗ X))) (after (assemble U V) ·ₗ X) := by
  have r := sufficient k h
  refine ⟨needed k h,?_,unrestricted k r,cube r⟩
  intro a b
  obtain ⟨u,v,l,t⟩ := h.1 (out C a b)
  exact t.trans (SwapLabels.reverse k (l.symm.trans (h.2 a b)))

end FrontierResearch.TheoryReturn.Consequences
