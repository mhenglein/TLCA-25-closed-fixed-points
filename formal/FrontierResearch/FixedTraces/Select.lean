import FrontierResearch.FixedTraces.Track
import FrontierResearch.FixedTraces.Descent

/-! A payload selected in a partially expanded output and the possible
    sources on its opposite side. The node count is taken before closing. -/
namespace FrontierResearch.FixedTraces.Select
open T Stage Recurrence Track Bohm Put
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {c : Stages.Data} {k : Nat} {a b x y r : T A} {D : T A → Prop}
  {u v : T (Option A)}

def Literal (c : Stages.Data) (x : T A) := ∃ k, x = entry c k ∨ x = twice c k

theorem ends (c : Stages.Data) : Ends c (Literal (A := A) c) :=
  fun k => ⟨⟨k,.inl rfl⟩,⟨k,.inr rfl⟩⟩

theorem indexLift (c : Stages.Data) (k : Nat) :
    index (A := A) c k = closedIn (Stages.index c k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [index,ih]; rfl

theorem liftEnd (h : Literal c x) :
    ∃ w : Closed, Stages.Listed c w ∧ x = closedIn w := by
  obtain ⟨i,rfl | rfl⟩ := h
  · refine ⟨Stages.entry c i,⟨i,.inl .refl⟩,?_⟩
    rw [entry,indexLift]; rfl
  · refine ⟨Stages.twice c i,⟨i,.inr .refl⟩,?_⟩
    rw [twice,indexLift]; rfl

inductive Mark (c : Stages.Data) (x : T A) (k : Nat) : T (Option A) → Prop where
  | atHead {R} : Mark c x k (stage c k x R)
  | inside {M R} : Has c x k R → Mark c x k (stage c k M R)

inductive All (c : Stages.Data) (D : T A → Prop) (k : Nat) : T (Option A) → Prop where
  | step {M R} : D M → Tail c D k R → All c D k (stage c k M R)

theorem nest (u1 : Mark c x (k+1) u) (M : T A) (R : T (Option A)) :
    Mark c x k (stage c k M (u ·ₗ R)) := by
  cases u1 with
  | atHead => exact .inside .first
  | inside h => exact .inside (.deep h)

theorem join (d : Ends c D) (u1 : All c D (k+1) u) :
    All c D k (stage c k (entry c k) (u ·ₗ gAt c k)) := by
  cases u1 with
  | step g h => exact .step (d k).1 (.cons g h .nil)

theorem look (d : Ends c D) (a : Mark c x k u) (b : All c D k v)
    (l : Red (lam u) r) (h : Red (lam v) r) :
    ∃ y z, D y ∧ Red x z ∧ Red y z ∧ nodes z < nodes r := by
  obtain ⟨w,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,e,q⟩ := Shorten.binder h
  cases lam.inj e
  have r : Find x D w := by
    cases b with
    | step g t =>
      cases a with
      | atHead => exact (Track.compare d x w).1 (.inl rfl) g t p q
      | inside m => exact (Track.compare d x w).1 (.inr m) g t p q
  obtain ⟨_,_,o,i,j,b⟩ := r
  exact ⟨_,_,o,i,j,by rw [nodes]; omega⟩

theorem closedPayload {r' y' : Closed} (l : Red (lam (item c 0 x)) (closedIn (r' : Closed)))
    (h : Red (lam (item c 0 (closedIn (A := A) y'))) (closedIn r')) :
    ∃ v : Closed, Red x (closedIn v) ∧ nodes v < nodes r' := by
  have d : Ends c (fun z : T A => z = closedIn y' ∨ Literal c z) :=
    fun k => ⟨.inr ((ends c k).1),.inr ((ends c k).2)⟩
  obtain ⟨w,z,e,f,g,i⟩ := look d .atHead (.step (.inl rfl) .nil) l h
  have t : ∃ y : Closed, w = closedIn y := by
    rcases e with e|e
    · exact ⟨_,e⟩
    · obtain ⟨_,_,q⟩ := liftEnd e
      exact ⟨_,q⟩
  obtain ⟨v,rfl⟩ := t
  obtain ⟨a,_,rfl⟩ := unrename v g
  simp only [closedIn,nodesRen] at i
  exact ⟨_,f,i⟩

end FrontierResearch.FixedTraces.Select
