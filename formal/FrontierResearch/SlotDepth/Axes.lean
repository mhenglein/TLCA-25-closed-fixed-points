import FrontierResearch.SlotDepth.Transfer
import FrontierResearch.SlotEvaluation.Choice

/-! The two axis equations alone allow failure of genuine slot transfer,
even for an openly idempotent operator. Its fixed count is infinite. -/
namespace FrontierResearch.SlotDepth.Axes
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live Frame Erase
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Carry (Has)
open SlotEvaluation.Choice (expand)
open Transfer (check detects)
variable {a b : T A}

def compose (a b : T A) := lam (ren some a ·ₗ (ren some b ·ₗ var none))
def v : T Bool := var false ·ₗ var true

theorem eta (a : T A) : Beta (J ·ₗ a) (expand a) := .root

theorem returns (a : T (Option A)) : Beta (J ·ₗ lam a) (lam a) :=
  (eta _).trans (.lam (openBinder .refl))

theorem idempotent (a : T A) : Beta (J ·ₗ (J ·ₗ a)) (J ·ₗ a) :=
  (Beta.app .refl (eta a)).trans ((returns _).trans (eta _).symm)

theorem axes (a : T A) :
    Beta (compose a I) (J ·ₗ a) ∧ Beta (compose I a) (J ·ₗ a) :=
  ⟨(Beta.lam (.app .refl .root)).trans (eta _).symm,(Beta.lam .root).trans (eta _).symm⟩

theorem lines (a : T A) : Beta (compose (const I) a) (const I) ∧
    Beta (compose a (const I)) (const (a ·ₗ I)) :=
  ⟨.lam .root,.lam (.app .refl .root)⟩

theorem atConst (a : Closed) : Has (useAt (check v) (const a)) := by
  apply (detects _ _).mpr
  have e : (closedIn (const a) : T Unit) = const (closedIn a) := by
    change lam (ren _ (ren some a)) = lam (ren some (ren _ a))
    rw [renRen,renRen]
    congr 2
  unfold sample v
  rw [sub,sub]
  change ClosedValue (closedIn (const a) ·ₗ var ())
  rw [e]
  exact ⟨_,constApply _ _⟩

theorem misses : ¬ Has (useAt (check v) ident) := by
  intro h
  obtain ⟨W,e⟩ := (detects _ _).mp h
  exact closedNotVar () W (e.symm.trans .root)

theorem weak : Reaches (useAt (check v) ident) := by
  rw [Transfer.reading]
  exact ⟨_,.refl,.layer (.raw _ _)⟩

theorem both (a : Closed) :
    Has (useAt (check v) (compose (const I) a)) ∧
    Has (useAt (check v) (compose a (const I))) :=
  ⟨(atConst _).move (FiniteSections.Tag.cong _ (lines a).1),
    (atConst _).move (FiniteSections.Tag.cong _ (lines a).2)⟩

theorem boundary : Fixed J (const I) ∧ Fixed J ident ∧
    ¬ Preserves (const I) ident ∧ Infinite J := by
  refine ⟨returns _,returns _,?_,witness,fun _ => returns _,witnessDistinct⟩
  intro p
  exact misses ((detects _ _).mpr (p v ((detects _ _).mp (atConst I))))

end FrontierResearch.SlotDepth.Axes
