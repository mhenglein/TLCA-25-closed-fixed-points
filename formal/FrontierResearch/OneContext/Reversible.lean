import FrontierResearch.OneContext.Directed
import FrontierResearch.RawChange.Single

namespace FrontierResearch.OneContext.Reversible
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Paths
open RawChange.Single (Equation)
variable {s t a b x y z C R : Closed}

abbrev Eqn (s t : Closed) := Gen (Equation s t)

/-- The free parameter can be carried in both orders. -/
def Exchange (s t : Closed) := Step s t t s

theorem readLeft (s t : Closed) : Step (box s t) (box t s) s t :=
  ⟨lam (fst (var none)),Beta.root.trans (fstBox _ _),Beta.root.trans (fstBox _ _)⟩

theorem readRight (s t : Closed) : Step (box s t) (box t s) t s :=
  ⟨lam (snd (var none)),Beta.root.trans (sndBox _ _),Beta.root.trans (sndBox _ _)⟩

/-- Both directions of each use, including uses under application. -/
theorem translate (p : Step a b s t) (q : Step a b t s) (e : Eqn s t x y) :
    Path a b x y ∧ Path a b y x := by
  induction e with
  | base h => exact ⟨.base h,.base h.symm⟩
  | add h =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨path p,path q⟩
  | flip _ i => exact i.symm
  | chain _ _ i j => exact ⟨.chain i.1 j.1,.chain j.2 i.2⟩
  | apply _ _ i j => exact ⟨.apply i.1 j.1,.apply i.2 j.2⟩

theorem entail (e : Eqn s t a b) (h : Step a b x y) : Eqn s t x y := by
  obtain ⟨f,l,r⟩ := h
  exact along (generated _) (context (generated _) f e) l r

theorem two (d : Retracts C R) (k : Units C) (l : InRange C x) (r : InRange C y) :
    Eqn s t x y ↔ WithRange C (box s t) (box t s) x y := by
  constructor
  · exact fun e => (Directed.criterion d k l r).mp
      (translate (readLeft _ _) (readRight _ _) e).1
  · have g : Eqn s t s t := .add ⟨rfl,rfl⟩
    exact fun h => entail (boxEq (generated _) g (.flip g)) (forget h)

theorem one (d : Retracts C R) (k : Units C) (l : InRange C x) (r : InRange C y)
    (b : Exchange s t) : Eqn s t x y ↔ WithRange C s t x y := by
  constructor
  · exact fun e => (Directed.criterion d k l r).mp (translate (direct _ _) b e).1
  · exact fun h => entail (.add ⟨rfl,rfl⟩) (forget h)

theorem reversal (d : Retracts C R) (k : Units C) (l : InRange C x) (r : InRange C y)
    (i : InRange C s) : Eqn s (Slots.L ·ₗ s) x y ↔ WithRange C s (Slots.L ·ₗ s) x y :=
  one d k l r ⟨Slots.L,.refl,(involution i).2⟩

end FrontierResearch.OneContext.Reversible
