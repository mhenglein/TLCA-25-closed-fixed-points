import FrontierResearch.Opposite.Compare
import FrontierResearch.LabelFibers.Exclusion
import FrontierResearch.TheoryReturn.Scalar

/-! A missing common label obstructs even one entry at the prescribed
    argument. The map may depend on the argument and fix just two data. -/
namespace FrontierResearch.EntryTest
open T Factor Projection
open TheoryReturn
open TheoryReturn.Anchors (diag transposed Hit name localProof)
open Opposite.Compare (Reads readFromOmega)
open FeedbackReturn.General
open ZeroReturn.Probes (compose comp probe)
open LabelFibers.Hybrid (Compatible TotalSlots Row)
open LiteralReturn (op Covers dataEquations)
open OpenLabels.Wait (Zero)
open Injective (it)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C U X G H z : Closed} {k j : Nat} {sign : Bool}

def FixesBoth (C G : Closed) :=
  Fixed G (Anchors.point C diag) ∧ Fixed G (Anchors.point C transposed)

/-- One raw pair for the two comparisons at X. No other input must enter. -/
theorem localHit (u : Reads C U) (g : FixesBoth C G) (d : InRange C (G ·ₗ X)) :
    Hit C X := by
  obtain ⟨a,b,e⟩ := rangeIff.mp d
  have atX : Beta (compose U G ·ₗ X) (name C (a,b)) :=
    (comp _ _ _).trans ((Beta.app .refl e).trans (u a b))
  have atAnchor (p : SuffixReturn.Rules.Pair) (h : Fixed G (Anchors.point C p)) :
      Beta (compose U G ·ₗ Anchors.point C p) (name C p) :=
    (comp _ _ _).trans ((Beta.app .refl h).trans (u p.1 p.2))
  exact ⟨(a,b),localProof ⟨_,atX,atAnchor _ g.1⟩,localProof ⟨_,atX,atAnchor _ g.2⟩⟩

/-- Even powers avoid any assumption on the label kernel. -/
theorem twoHits (h : Acts C H sign) (o : InRange C (it H j omegaTerm))
    (d : InRange C (it H k X)) : Hit C X := by
  obtain ⟨U,u⟩ := readFromOmega h o
  have fixed (a b : Closed) : Fixed (power H (2*k)) (out C a b) :=
    (powerApply _ _ _).trans (h.even (onRange _ _ _) k)
  exact localHit u ⟨fixed _ _,fixed _ _⟩
    ((advanceRange h d (show k ≤ 2*k by omega)).transport (powerApply _ _ _))

theorem necessary (h : Acts C H sign) (d : Reaches C H) (X : Closed) : Hit C X := by
  obtain ⟨_,o⟩ := d omegaTerm
  obtain ⟨_,x⟩ := d X
  exact twoHits h o x

/-- On the combined list every zero probe is excluded for every G
    fixing the two data. No assumption about G on the other data. -/
theorem combined {c : Stages.Data} {f : LabelFibers.Catalog.Rule}
    (s : LabelFibers.Catalog.Tape c f) (e : Compatible f) (d : TotalSlots f) (m : Row f)
    (w : Covers c) (q : Zero z) (g : FixesBoth (op c 0) G) :
    ¬ InRange (op c 0) (G ·ₗ probe z) := by
  have u : Reads (op c 0) (op c 1) := fun a b => (dataEquations w a b).1
  exact fun v => LabelFibers.Exclusion.noHit s e d m q (localHit u g v)

/-- Failure of the two-equation test persists even without a reader. -/
theorem pull (g : FixesBoth C G) (p : Hit C (G ·ₗ X)) : Hit C X :=
  TheoryReturn.Scalar.applyPins g.1 g.2 p

/-- One failure gives a single tail excluded simultaneously for all
    maps fixing the two specified points. The map may vary with i. -/
theorem tail {w : Nat → Closed} (s : ZeroReturn.Sequence.Universal w)
    (c : SwapLabels.Realizes 1 C) (u : Reads C U) (miss : ¬ ∀ Y, Hit C Y) :
    ∃ n, ∀ i ≥ n, ∀ G, FixesBoth C G →
      ¬ Hit C (G ·ₗ Slots.enc (w i) (w i)) ∧
      ¬ InRange C (G ·ₗ Slots.enc (w i) (w i)) := by
  have l : TheoryReturn.Scalar.Pins C U := ⟨u _ _,u _ _⟩
  obtain ⟨n,a⟩ := TheoryReturn.Scalar.eventual s c l miss
  refine ⟨n,fun i j _ g => ?_⟩
  have v := (a i j).2.2.1
  exact ⟨fun t => v (pull g t),fun t => v (localHit u g t)⟩

end FrontierResearch.EntryTest
