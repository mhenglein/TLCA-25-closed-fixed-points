import FrontierResearch.AxisWeight.Term
import FrontierResearch.AxisWeight.Escape

/-! The second item tests equality on the data. The selected feedback
    implication would rule out every other solution. -/
namespace FrontierResearch.AxisWeight.Test
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open Term Escape
variable {c : Stages.Data} {k : Nat} {s : SetOfPairs} {p q : Pair}
  {t r u a x U V : Closed}

def OnInputs (c : Stages.Data) (s : SetOfPairs) (U V : Closed) :=
  ∀ p, s.mem p → Beta (U ·ₗ Z c p) (lab c p) ∧ Beta (V ·ₗ Z c p) (lab c p.swap)

theorem selected (d : Search c s) : OnInputs c s (op c 3) (op c 4) :=
  fun _ h => both (gives d) ((supply d).pin h)

theorem forward (d : Covers c) (p : Pair) :
    Beta (J c (firstTag (Z c p))) (lab c p) :=
  linked (d.forward _ _)

theorem fixes (d : Covers c) (f : Diagonal.First c k u)
    (e : ¬ Beta (t ·ₗ Z c p) u) :
    target c (family c k t ·ₗ (t ·ₗ Z c p)) p :=
  (applyFamily _ _ _ _ _ _).trans (encCongr
    ((Diagonal.erase d f e _).trans (forward d p)) .refl)

theorem observes (d : Covers c) (f : Diagonal.First c k u)
    (b : target c (family c k t ·ₗ r) p) :
    Beta (value c (t ·ₗ Z c p) r) (value c ident ident) := by
  have y := (recover ((applyFamily _ _ _ _ _ _).symm.trans b)).1
  exact Diagonal.read f (y.trans (forward d p).symm)

theorem selectedTarget (o : OnInputs c s U V)
    (e : Solves (family c k t) U V r x) (m : s.mem p) (b : Beta x (Z c p)) :
    target c (family c k t ·ₗ r) p := by
  obtain ⟨l,h⟩ := o p m
  exact (Beta.app (.app .refl (l.symm.trans (.app .refl b.symm)))
    (h.symm.trans (.app .refl b.symm))).trans (e.trans b)

theorem reads (d : Covers c) (f : Diagonal.First c k u) (z : Diagonal.Reflects c)
    (o : OnInputs c s U V) (t a : Closed) :
    ReadsAt (On c s) (family c k t) U V t a := by
  rintro x e ⟨p,m,b⟩
  exact (Beta.app .refl b).trans (z _ _ (observes d f (selectedTarget o e m b)))

def Additional (c : Stages.Data) (s : SetOfPairs) (U V : Closed) :=
  ∃ D, (∃ p, s.mem p ∧ target c D p) ∧
    ∃ x, Beta (D ·ₗ (U ·ₗ x) ·ₗ (V ·ₗ x)) x ∧ ¬ On c s x

theorem extra (d : Covers c) (z : Diagonal.Reflects c) (o : OnInputs c s U V)
    (l : s.mem p) (h : s.mem q) (ne : ¬ Beta (Z c p) (Z c q)) :
    Additional c s U V := by
  obtain ⟨k,u,f⟩ := Diagonal.choose d
  obtain ⟨t,g,i,j⟩ := Guard.outside ne u
  rcases outside g (reads d f z o t _) (reads d f z o t _) with e|e
  · exact ⟨_,⟨_,l,fixes d f i⟩,e⟩
  · exact ⟨_,⟨_,h,fixes d f j⟩,e⟩

theorem none (d : Search c s) : ¬ Additional c s (op c 3) (op c 4) := by
  rintro ⟨H,⟨p,m,v⟩,x,e,h⟩
  exact h (forcedOn d ⟨H,p,m,v,e⟩)

theorem collapse (d : Search c s) (z : Diagonal.Reflects c)
    (l : s.mem p) (h : s.mem q) : Beta (Z c p) (Z c q) :=
  Classical.byContradiction fun n => none d (extra d.covers z (selected d) l h n)

end FrontierResearch.AxisWeight.Test
