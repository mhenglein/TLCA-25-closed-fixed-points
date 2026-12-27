# Cut.lean

Historical Lean input for swarm/LA. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
/- Two complementary blocks, each represented by one closed value.
   A x y returns the first block and B y x returns the second.
   Lean checks the intersection and obstruction, assuming uniqueness
   for reductions using genuine sections and dichotomy for the new cut. -/
namespace LA
open FrontierResearch T
local infixl:70 " •ₗ " => T.app
def cut (A h : Closed) : Closed :=
  lam (ren some A •ₗ var none •ₗ (ren some h •ₗ var none))
def comp (s h : Closed) : Closed :=
  lam (ren some s •ₗ (ren some h •ₗ var none))
theorem cutAt (A h x : Closed) :
    Beta (cut A h •ₗ x) (A •ₗ x •ₗ (h •ₗ x)) := by
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl
theorem cross (s h : Closed) : ∃ x : Closed, Beta (s •ₗ (h •ₗ x)) x := by
  let x := point (comp s h)
  refine ⟨x, Beta.trans ?_ (pointFixed _)⟩
  apply Beta.symm
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl
def Section (A s : Closed) := ∀ y : Closed, Beta (A •ₗ (s •ₗ y) •ₗ y) (s •ₗ y)
variable {A B s h x y : Closed}
theorem hit (a : Section A s) (e : Beta (s •ₗ (h •ₗ x)) x) :
    Fixed (cut A h) x :=
  (cutAt _ _ _).trans ((Beta.app (.app .refl e.symm) .refl).trans
    ((a _).trans e))
theorem same {F u v : Closed} (d : Unique F) (a : Fixed F u) (b : Fixed F v) :
    Beta u v := by
  obtain ⟨_,_,p⟩ := d
  exact (p _ a).trans (p _ b).symm
-- If h solves B everywhere, all solutions on its graph satisfy every A section.
theorem allSections (a : Section A s) (d : Unique (cut A h))
    (p : Fixed (cut A h) x) : Beta (s •ₗ (h •ₗ x)) x := by
  obtain ⟨z,e⟩ := cross s h
  have b := same d (hit a e) p
  exact (Beta.app .refl (.app .refl b.symm)).trans (e.trans b)
-- Every full solution missed by one A section forces infinitely many
-- retained A solutions under every interpolating wire h, with no law on B.
theorem overflow (a : Section A s) (m : ¬ Beta (s •ₗ y) x)
    (u : Beta (A •ₗ x •ₗ y) x) (w : Beta (h •ₗ x) y)
    (d : Unique (cut A h) ∨ Infinite (cut A h)) : Infinite (cut A h) := by
  rcases d with d|d
  · have f : Fixed (cut A h) x :=
      (cutAt _ _ _).trans ((Beta.app .refl w).trans u)
    exact False.elim (m ((Beta.app .refl w.symm).trans (allSections a d f)))
  · exact d
#print axioms cross
#print axioms allSections
#print axioms overflow
end LA

```
