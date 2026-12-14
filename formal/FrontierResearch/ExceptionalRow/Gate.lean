import FrontierResearch.ExceptionalRow.Test

/-! Compile a searchable predicate of the row index and point into one guarded test. -/
namespace FrontierResearch.ExceptionalRow.Gate
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard RepresentedActions TestPair Test
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Data D Histories JointImages.Test
open Injective (box fst snd fstBox sndBox)
variable {P : Check} {J : Closed}

def Stable (P : Check) := ∀ {a b c d}, Beta a c → Beta b d → P a b → P c d

theorem convert (p : Find P) : Search fun z => P (fst z) (snd z) := by
  obtain ⟨f,h,u⟩ := p
  refine ⟨fun t d => f (D.p (firstD t) (secondD t)) d,
    h.two (.pair (fstBuild (.left .input)) (sndBuild (.left .input))) (.right .input),
    fun x => u (fst x) (snd x)⟩

theorem equation (p : Find P) (s : Stable P) :
    ∃ a b : Closed, ∀ y x, P y x ↔ Beta (a ·ₗ box y x) (b ·ₗ box y x) := by
  obtain ⟨a,b,h⟩ := JointImages.Main.equation (convert p)
    (fun e u => s (.app e .refl) (.app e .refl) u)
  refine ⟨a,b,fun y x => ?_⟩
  rw [← h]
  exact ⟨s (fstBox _ _).symm (sndBox _ _).symm,s (fstBox _ _) (sndBox _ _)⟩

def gate (J a b y x : Closed) := J ·ₗ box (a ·ₗ box y x) (b ·ₗ box y x)

theorem guarded (J a b y : Closed) : Systems.Guarded J (gate J a b y) := by
  intro x z
  have h : Equations.Extend x z (box y x) (box y z) :=
    boxEq (generated _) (.base .refl) (.add ⟨rfl,rfl⟩)
  exact Systems.close (boxEq (generated _) (context (generated _) a h) (context (generated _) b h))

theorem compile (J a b F : Closed) :
    ∃ Q : Closed, ∀ y x, Beta (Q ·ₗ y ·ₗ x) (F ·ₗ gate J a b y x ·ₗ x) := by
  have d : SlotReturns.Program.Code (fun y x => F ·ₗ gate J a b y x ·ₗ x) :=
    by
      have k := SlotReturns.Program.pair SlotReturns.Program.self SlotReturns.Program.input
      exact SlotReturns.Program.apply (SlotReturns.Program.apply (SlotReturns.Program.lit _)
        (SlotReturns.Program.apply (SlotReturns.Program.lit _) (SlotReturns.Program.pair
          (SlotReturns.Program.apply (SlotReturns.Program.lit _) k)
          (SlotReturns.Program.apply (SlotReturns.Program.lit _) k)))) SlotReturns.Program.input
  obtain ⟨M,g⟩ := d
  exact ⟨SlotReturns.Program.feed (lam M),fun y x =>
    (SlotReturns.Program.feedAt _ _ _).trans (Beta.root.trans (g _ _))⟩

end FrontierResearch.ExceptionalRow.Gate
