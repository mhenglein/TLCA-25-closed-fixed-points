import FrontierResearch.SlotReturns.Program

/-! A finite list of possibly circular requests can reset the same signal. -/
namespace FrontierResearch.SlotReturns.Mask
open T Factor Projection Slots SwapLabels Reset Program
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {l : List Closed} {t s : Closed}

def Listed (l : List Closed) (Q X : Closed) := ∃ f ∈ l, Beta X (f ·ₗ Q)

def wires (C Q X : Closed) : List Closed → Closed × Closed
  | [] => (witness 0,witness 1)
  | f :: l =>
    let p := wires C Q X l
    (side C X p.1 p.2,side C (f ·ₗ Q) p.1 p.2)

theorem coded (C : Closed) (l : List Closed) :
    Code (fun Q X => (wires C Q X l).1) ∧ Code (fun Q X => (wires C Q X l).2) := by
  induction l with
  | nil => exact ⟨lit _,lit _⟩
  | cons f l ih =>
    have e := Program.apply (lit f) self
    exact ⟨tag C (Program.pair input ih.1) (Program.pair input ih.2),
      tag C (Program.pair e ih.1) (Program.pair e ih.2)⟩

theorem short (r : Realizes n C) :
    Beta (wires C Q X l).1 (wires C Q X l).2 ↔ Listed l Q X := by
  induction l with
  | nil =>
    constructor
    · intro e
      exact (witnessNe (i := 0) (j := 1) (by decide) e).elim
    · rintro ⟨_,h,_⟩
      cases h
  | cons f l ih =>
    unfold Listed at *
    simp only [wires,Reset.either r,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]

def gate (C t : Closed) (l : List Closed) (Q X : Closed) :=
  mark C t (wires C Q X l).1 (wires C Q X l).2

theorem circuit (C t : Closed) (l : List Closed) : Code (gate C t l) :=
  data C (Program.pair (lit t) (coded C l).1) (Program.pair (lit t) (coded C l).2)

theorem reset (r : Realizes n C) : Beta (gate C t l Q X) (anchor C) ↔ Listed l Q X :=
  (isDefault r).trans (short r)

theorem identify (r : Realizes n C) (a : ¬ Listed l Q X)
    (e : Beta (gate C t l Q X) (gate C s l R X)) : Beta t s :=
  Reset.read r (fun h => a ((short r).mp h)) e

end FrontierResearch.SlotReturns.Mask
