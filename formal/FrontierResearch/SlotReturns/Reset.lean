import FrontierResearch.Projection

/-! The diagonal block combines equality tests without deciding equality. -/
namespace FrontierResearch.SlotReturns.Reset
open T Factor Projection Slots SwapLabels
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box project boxCongr)
variable {a b c d t s : Closed}

def anchor (C : Closed) := out C ident ident

theorem cong (C : Closed) (p : Beta a b) (q : Beta c d) :
    Beta (out C a c) (out C b d) :=
  encCongr (.app .refl (boxCongr p q)) (.app .refl (boxCongr q p))

theorem reflect (r : Realizes n C) (p : Beta (label C a b) (label C c d))
    (h : ¬ Beta a b) : (Beta a c ∧ Beta b d) ∨ (Beta a d ∧ Beta b c) := by
  rcases (r _ _ _ _).mp p with e | e | ⟨i,e,f⟩
  · exact .inl e
  · exact (h e.1).elim
  rcases e with e|e <;> rcases f with f|f
  · exact .inl ⟨e.1.trans f.1.symm,e.2.trans f.2.symm⟩
  · exact .inr ⟨e.1.trans f.2.symm,e.2.trans f.1.symm⟩
  · exact .inr ⟨e.1.trans f.2.symm,e.2.trans f.1.symm⟩
  · exact .inl ⟨e.1.trans f.1.symm,e.2.trans f.2.symm⟩

theorem same (r : Realizes n C) (p : Beta a b) (q : Beta c d) :
    Beta (label C a b) (label C c d) := (r _ _ _ _).mpr (.inr (.inl ⟨p,q⟩))

theorem test (r : Realizes n C) : Beta (out C a b) (anchor C) ↔ Beta a b := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro h
    rcases reflect r (recover e).1 h with v|v <;> exact h (v.1.trans v.2.symm)
  · exact fun e => encCongr (same r e .refl) (same r e.symm .refl)

theorem cancelFirst (r : Realizes n C) (e : Beta (out C a b) (out C a d)) :
    Beta b d := by
  by_cases h : Beta a b
  · exact h.symm.trans ((test r).mp (e.symm.trans ((test r).mpr h)))
  rcases reflect r (recover e).1 h with f|f
  · exact f.2
  · exact (h f.2.symm).elim

theorem cancelSecond (r : Realizes n C) (e : Beta (out C a b) (out C c b)) :
    Beta a c := by
  exact cancelFirst r ((exchange (C := C) (a := a) (b := b) .refl).symm.trans (exchange e))

def side (C t a b : Closed) := label C (box t a) (box t b)
def mark (C t a b : Closed) := out C (box t a) (box t b)

theorem either (r : Realizes n C) :
    Beta (side C t a b) (side C s a b) ↔ Beta t s ∨ Beta a b := by
  constructor
  · intro e
    by_cases h : Beta a b
    · exact .inr h
    rcases reflect r e (fun z => h (project z).2) with u | u <;> exact .inl (project u.1).1
  · rintro (e|e)
    · exact .app .refl (boxCongr (boxCongr e .refl) (boxCongr e .refl))
    · exact same r (boxCongr .refl e) (boxCongr .refl e)

theorem isDefault (r : Realizes n C) : Beta (mark C t a b) (anchor C) ↔ Beta a b :=
  (test r).trans ⟨fun e => (project e).2,fun e => boxCongr .refl e⟩

theorem read (r : Realizes n C) (h : ¬ Beta a b)
    (e : Beta (mark C t a b) (mark C s c d)) : Beta t s := by
  rcases reflect r (recover e).1 (fun z => h (project z).2) with p|p <;>
    exact (project p.1).1

end FrontierResearch.SlotReturns.Reset
