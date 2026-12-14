import FrontierResearch.ReverseEdge.Search
import FrontierResearch.ReverseEdge.Width
import FrontierResearch.SlotReturns.Avoid

/-! One universal sequence escapes each class, with a cutoff depending on the class. -/
namespace FrontierResearch.ReverseEdge.Escape
open T Factor RawChange.Ground Slots ZeroReturn.Probes ZeroReturn.Sequence FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
variable {w : Nat → Closed} {ts : List Closed}

theorem different (ts : List Closed) :
    ¬ Gamma ts (enc (witness 0) (witness 0)) (enc (witness 1) (witness 1)) := by
  intro h
  exact SwapLabels.witnessNe (by decide : 1 ≠ 0) (recover (Width.rigid rfl rfl h)).1

theorem missing (ts : List Closed) (Z : Closed) :
    ∃ a b, ¬ Gamma ts (enc a b) Z := by
  by_cases h : Gamma ts (enc (witness 0) (witness 0)) Z
  · exact ⟨_,_,fun e => different ts (.chain h (.flip e))⟩
  exact ⟨_,_,h⟩

def Reaches (ts : List Closed) (H Z x : Closed) := Gamma ts (H ·ₗ probe x) Z

theorem test (ts : List Closed) (H Z : Closed) : Histories.Search (Reaches ts H Z) := by
  obtain ⟨f,h,u⟩ := Search.classOf ts H Z
  refine ⟨fun x t => f (Data.D.p (Data.syntaxOf form) x) t,
    h.two (.pair (.fixed _) (.left .input)) (.right .input),?_⟩
  intro x
  refine Iff.trans ?_ (u (form ·ₗ x))
  exact ⟨fun v => .chain (.base (.app .refl (formApply x))) v,
    fun v => .chain (.base (.app .refl (formApply x).symm)) v⟩

theorem loses (k : Universal w) (m : ¬ Gamma ts (H ·ₗ enc u v) Z) :
    Late fun i => ¬ Reaches ts H Z (w i) := by
  refine k.2.2 _ ⟨test ts H Z,Injective.box u v,?_⟩
  intro x t p
  have e := (ZeroReturn.Probes.cong t).trans (cover u v)
  exact m (.chain (.base (.app .refl e.symm)) p)

theorem avoids (k : Universal w) (ts : List Closed) (Z : Closed) :
    Late fun i => ¬ Gamma ts (probe (w i)) Z := by
  obtain ⟨a,b,v⟩ := missing ts Z
  have b : ¬ Gamma ts (ident ·ₗ enc a b) Z := fun e => v (.chain (.base (identFixed _).symm) e)
  obtain ⟨t,u⟩ := loses k b
  exact ⟨t,fun i h e => u i h (.chain (.base (identFixed _)) e)⟩

end FrontierResearch.ReverseEdge.Escape
