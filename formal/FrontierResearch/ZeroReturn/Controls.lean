import FrontierResearch.ZeroReturn.Interpolation
import FrontierResearch.SuffixReturn.First
import FrontierResearch.SuffixReturn.Controls

/-! Test two different constructions from A076 at the same proper two-cycle.
    The hypotheses on the two classifiers are separate. -/
namespace FrontierResearch.ZeroReturn.Controls
open T Factor Slots SwapLabels Projection
open _root_.FrontierResearch.ZeroReturn.Probes
open Interpolation (Request either localAt bothMiss)
open LiteralReturn SuffixReturn
local infixl:70 " ·ₗ " => T.app
variable {c d : Stages.Data} {f : Rules.Family}

def req (c : Stages.Data) : Request :=
  ⟨op c 0,(witness 0,witness 2),(witness 0,witness 3)⟩

def direct (c : Stages.Data) : Trial := ⟨op c 0,op c 1,op c 2⟩

theorem pinsWork (g : Covers c) : Probes.First (direct c) ∧
    ∀ a b, Good (direct c) (out (op c 0) a b) :=
  ⟨fun a b => (dataEquations g a b).1,fun a b => ⟨a,b,dataEquations g a b⟩⟩

theorem wideWorks (w : First.Wide c) (p : Rules.Pair) (b : Closed) :
    Good (direct c) (enc (label (op c 0) p.1 p.2) b) :=
  ⟨_,_,First.visible w p b⟩

theorem narrowFails (s : Table.ListData c f) (d : Descent.Numbers c)
    (z : Rules.Close c f) (h : Rules.Requests c f) (g : Covers c) :
    Search.Avoid (either (req c)) := by
  apply bothMiss
  let a := (req c).first
  let b := (req c).second
  refine ⟨label (op c 0) a.1 a.2,label (op c 0) b.2 b.1,?_⟩
  rintro ⟨H,k,u,v,p⟩
  have e := Conflict.mixedTest s d z h g (p := a) (q := b) (M := H)
    (X := u) (Y := v) k.1 k.2 p
  exact witnessNe (i := 2) (j := 3) (by decide)
    (LiteralReturn.singleton (j := 2) (by decide) e).2

theorem wideFails (s : First.Schedule d) : Search.Avoid (either (req d)) := by
  apply bothMiss
  refine ⟨ident,ident,?_⟩
  rintro ⟨H,k,u,v,p⟩
  have l := First.forced s (M := H) (j := 2) (u := u) (v := v) (by decide) k.1 p
  have r := First.forced s (M := H) (j := 3) (u := u) (v := v) (by decide) k.2 p
  exact witnessNe (i := 2) (j := 3) (by decide) (l.trans r.symm)

/-- The right-hand map, the other data equations and the global range
    law are all dropped. The remaining local test still fails. -/
theorem joint (s : Table.ListData c f) (m : Descent.Numbers c)
    (z : Rules.Close c f) (h : Rules.Requests c f) (g : Covers c)
    (t : First.Schedule d) (u : Covers d) :
    ∃ x, OpenLabels.Wait.Zero x ∧ ¬ Data (op c 0) x ∧ ¬ Data (op d 0) x ∧
      ¬ either (req c) x ∧ ¬ either (req d) x := by
  have a := Search.union (outside (Table.exactKernel s z h g)) (outside (First.kernel t u))
  have b := Search.union (narrowFails s m z h g) (wideFails t)
  obtain ⟨x,j,k⟩ := Search.zeroMiss (Search.union a b)
  exact ⟨x,j,fun e => k (.inl (.inl e)),fun e => k (.inl (.inr e)),
    fun e => k (.inr (.inl e)),fun e => k (.inr (.inr e))⟩

theorem extraClasses (s : Table.ListData c f) (g : Covers c) (z : Rules.Close c f)
    (h : Rules.Requests c f) :
    Exactly (fun X => InRange (op c 0) X ∧ Fixed (candidate c) X) 2 ∧
    (∀ i, ¬ InRange (op c 0) (escape c i)) ∧ Infinite (candidate c) :=
  ⟨SuffixReturn.Controls.onImage s g z h,SuffixReturn.Controls.infiniteOutside s⟩

theorem constantTest (A : Closed) :
    Laws (const A) (const A) (const A) ∧ ¬ Realizes 1 (const A) :=
  ⟨constantLaws A,noConstant 1 A⟩

theorem rangeOnly {C : Closed} (r : Realizes 1 C) :
    ∃ t : Trial, t.C = C ∧ (∀ X, Good t X) ∧ ¬ Probes.First t := by
  let A := label C ident ident
  let t : Trial := ⟨C,const A,const A⟩
  refine ⟨t,rfl,fun X => ⟨ident,ident,constApply _ _,constApply _ _⟩,?_⟩
  intro k
  obtain ⟨a,b,d⟩ := SwapLabels.proper r
  exact d ((k a b).symm.trans ((constApply _ _).trans
    ((constApply _ _).symm.trans (k b a))))

end FrontierResearch.ZeroReturn.Controls
