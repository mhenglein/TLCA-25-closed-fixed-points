# Projection at a marker · Lean input

28 December 2026 · [Reproduction](feedback-replay.md) · [Scope](feedback.md)

Independent check of the law, collapse hypothesis, fixed shape, inclusion and projection control. These hypotheses are realized in [Parameters](Parameters.md).

SHA-256 `33bca0465ac9c2d69c09b52e696ab78a748e5c9e6f7f65ab979344a22871309d`

```lean
import FrontierResearch.Injective

namespace Feedback
open FrontierResearch T
open FrontierResearch.Injective (box fst snd fstBox sndBox boxCongr project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {V C H X Y z k : Closed}

def Law (V C H : Closed) : Prop :=
  ∀ X, Beta (H ·ₗ X)
    (box (V ·ₗ snd X ·ₗ fst X) (C ·ₗ box H X))

def Collapse (C k : Closed) : Prop :=
  ∀ h x, Fixed h x → Beta (C ·ₗ box h x) k

theorem fixedTail (law : Law V C H) (collapse : Collapse C k)
    (p : Fixed H X) : Beta (snd X) k := by
  have e := (law X).symm.trans p
  exact (Beta.app e .refl).symm.trans ((sndBox _ _).trans (collapse H X p))

theorem projected (law : Law V C H) (p : Fixed H X) :
    Fixed (V ·ₗ snd X) (fst X) := by
  have e := (law X).symm.trans p
  exact (fstBox _ _).symm.trans (Beta.app e .refl)

theorem candidateEquation (law : Law V C H)
    (zfix : Fixed (V ·ₗ k) z) :
    Beta (H ·ₗ box z k) (box z (C ·ₗ box H (box z k))) := by
  have e := law (box z k)
  have v : Beta (V ·ₗ snd (box z k) ·ₗ fst (box z k)) (V ·ₗ k ·ₗ z) :=
    Beta.app (Beta.app .refl (sndBox _ _)) (fstBox _ _)
  exact e.trans (boxCongr (v.trans zfix) .refl)

theorem candidateIff (law : Law V C H) (collapse : Collapse C k)
    (zfix : Fixed (V ·ₗ k) z) :
    Fixed H (box z k) ↔ Beta (C ·ₗ box H (box z k)) k := by
  constructor
  · intro p
    exact collapse H (box z k) p
  intro q
  exact (candidateEquation law zfix).trans (boxCongr .refl q)

theorem fixedShape (law : Law V C H) (collapse : Collapse C k)
    (p : Fixed H X) : Beta X (box (fst X) k) := by
  have e := (law X).symm.trans p
  have l : Beta (V ·ₗ snd X ·ₗ fst X) (fst X) :=
    (fstBox _ _).symm.trans (Beta.app e .refl)
  have r : Beta (C ·ₗ box H X) k := collapse H X p
  exact e.symm.trans (boxCongr l r)

theorem fixedProjectionInjective (law : Law V C H) (collapse : Collapse C k)
    (p : Fixed H X) (q : Fixed H Y) (d : Beta (fst X) (fst Y)) : Beta X Y := by
  exact (fixedShape law collapse p).trans
    ((boxCongr d .refl).trans (fixedShape law collapse q).symm)

theorem nonemptyProjection (law : Law V C H) (collapse : Collapse C k) :
    ∃ z, Fixed (V ·ₗ k) z := by
  let X := point H
  have p : Fixed H X := pointFixed H
  have t := fixedTail law collapse p
  have e := (law X).symm.trans p
  have l : Beta (V ·ₗ snd X ·ₗ fst X) (V ·ₗ k ·ₗ fst X) :=
    Beta.app (Beta.app .refl t) .refl
  refine ⟨fst X, ?_⟩
  exact l.symm.trans ((fstBox _ _).symm.trans (Beta.app e .refl))

-- Sanity control for the tempting selector V = K: this does not produce a
-- counterexample at z = k, because H's own Curry point forces that class.
open FrontierResearch.Factor
theorem kappa (a : Closed) : Beta (K ·ₗ a) (const a) := by
  apply Beta.trans Beta.root
  change Beta (lam (ren some a)) (const a)
  exact Beta.refl

theorem kappapp (a b : Closed) : Beta (K ·ₗ a ·ₗ b) a :=
  (Beta.app (kappa a) .refl).trans (constApply a b)

theorem projectionControl (law : Law (K : Closed) C H)
    (collapse : Collapse C k) : Fixed H (box k k) := by
  let X := point H
  have p : Fixed H X := pointFixed H
  have t : Beta (snd X) k := fixedTail law collapse p
  have q : Fixed (K ·ₗ snd X) (fst X) := projected law p
  have kk : Beta (fst X) k :=
    q.symm.trans ((kappapp (snd X) (fst X)).trans t)
  have shape : Beta X (box (fst X) k) := fixedShape law collapse p
  have e : Beta X (box k k) := shape.trans (boxCongr kk .refl)
  exact (Beta.app .refl e).symm.trans (p.trans e)

#print axioms fixedTail
#print axioms projected
#print axioms candidateEquation
#print axioms candidateIff
#print axioms fixedShape
#print axioms fixedProjectionInjective
#print axioms nonemptyProjection
#print axioms projectionControl
end Feedback
```
