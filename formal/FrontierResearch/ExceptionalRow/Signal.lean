import FrontierResearch.ExceptionalRow.Avoid

/-! A recursive test can ask about its own output. Only positive tests on closed classes are used. -/
namespace FrontierResearch.ExceptionalRow.Signal
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard Test Gate
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open RepresentedActions.TestPair
open Injective (fst snd box fstBox sndBox)
variable {P D : Check} {J : Closed}

def onPair (P : Check) (x : Closed) := P (fst x) (snd x)
def check (P D : Check) (u v : Closed) := onPair P u ∨ onPair D v

theorem proof (p : Find P) (d : Find D) : Find (check P D) :=
  CongruenceFeedback.Alarm.union (run (convert p) first) (run (convert d) second)

theorem stable (p : Stable P) (d : Stable D) : Stable (check P D) :=
  fun e f h => h.imp (p (.app e .refl) (.app e .refl)) (d (.app f .refl) (.app f .refl))

theorem read (p : Stable P) (y x : Closed) : onPair P (box y x) ↔ P y x :=
  ⟨p (fstBox _ _) (sndBox _ _),p (fstBox _ _).symm (sndBox _ _).symm⟩

def Mark (C : Closed) :=
  ∀ P : Check, Find P → Stable P → ∃ E : Closed, ∀ y x, Beta (E ·ₗ y ·ₗ x) C ↔ P y x

open SlotReturns.Program in
theorem mark (h : Good J) : Mark (key J) := by
  intro P p t
  obtain ⟨a,b,d⟩ := equation p t
  have u : SlotReturns.Program.Code (gate J a b) :=
    SlotReturns.Program.apply (SlotReturns.Program.lit _) (SlotReturns.Program.pair
      (SlotReturns.Program.apply (SlotReturns.Program.lit _) (SlotReturns.Program.pair self input))
      (SlotReturns.Program.apply (SlotReturns.Program.lit _) (SlotReturns.Program.pair self input)))
  obtain ⟨M,v⟩ := u
  refine ⟨feed (lam M),fun y x => ?_⟩
  have g := (feedAt (lam M) y x).trans (Beta.root.trans (v _ _))
  exact (JointImages.Test.iffOf g .refl).trans ((h.2 _ _).trans (d _ _).symm)

open SlotReturns.Program in
theorem tieAt (E : Closed) :
    ∃ R : Closed, ∀ y x : Closed,
      Beta (R ·ₗ box y x) (E ·ₗ box y x ·ₗ box (R ·ₗ box y x) x) := by
  have u : SlotReturns.Program.Code
      (fun R z => E ·ₗ z ·ₗ box (R ·ₗ z) (snd z)) :=
    SlotReturns.Program.apply (SlotReturns.Program.apply (SlotReturns.Program.lit _) input)
      (SlotReturns.Program.pair (SlotReturns.Program.apply self input)
        (SlotReturns.Program.apply input (SlotReturns.Program.lit _)))
  obtain ⟨R,e⟩ := tie u
  exact ⟨R,fun y x => (e _).trans (.app .refl (Injective.boxCongr .refl (sndBox _ _)))⟩

theorem recursive (h : Mark C) (p : Find P) (s : Stable P) (d : Find D) (t : Stable D) :
    ∃ R : Closed, ∀ y x : Closed, Beta (R ·ₗ box y x) C ↔ P y x ∨ D (R ·ₗ box y x) x := by
  obtain ⟨E,l⟩ := h _ (proof p d) (stable s t)
  obtain ⟨R,g⟩ := tieAt E
  refine ⟨R,fun y x => ?_⟩
  rw [JointImages.Test.iffOf (g y x) (.refl (m := C)),l,check,read s,read t]

end FrontierResearch.ExceptionalRow.Signal
