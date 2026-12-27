# Tags.lean

Historical Lean input for coordinator/feedback-links. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Stages
import FrontierResearch.Projection
namespace FrontierResearch.FeedbackLinks
open T Injective
local infixl:70 " ·ₗ " => T.app
def M := const (const ident)
def dd : Closed := lam (var none ·ₗ var none)
def B (d t : Closed) : Closed := lam
  (var none ·ₗ ren some M ·ₗ var none ·ₗ ren some d ·ₗ ren some t ·ₗ (var none ·ₗ var none))
def P (d t : Closed) := B d t ·ₗ B d t
def H (d t : Closed) := B d t ·ₗ M ·ₗ B d t ·ₗ d ·ₗ t
def C (d t : Closed) : Closed := lam (lam (box (var none)
  (var (some none) ·ₗ var (some none) ·ₗ (ren some (ren some (H d t)) ·ₗ var none))))
def W (d t x : Closed) := C d t ·ₗ C d t ·ₗ x
def S (d t : Closed) := W d t (P d t)
theorem unroll (d t : Closed) : Red (P d t) (H d t ·ₗ P d t) := by
  unfold P
  apply Red.step (Par.root (.refl _) (.refl _))
  simp only [sub,plug,cancel,H]
  exact .refl
theorem emit (d t x : Closed) :
    Red (W d t x) (box x (W d t (H d t ·ₗ x))) := by
  unfold W
  apply Red.step (Par.app (Par.root (.refl _) (.refl _)) (.refl _))
  apply Red.step (Par.root (.refl _) (.refl _))
  simp only [sub,subBox,up,plug,cancel,BohmSeed.shift]
  exact .refl
theorem shift (d t : Closed) : Beta (box (P d t) (S d t)) (S d t) := by
  exact (boxCongr .refl (Beta.app .refl (unroll d t).sound)).trans (emit d t _).sound.symm
theorem different (d : Closed) : ¬ Beta (B d dd) (B d ident) := by
  intro b
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  obtain ⟨_,rfl,u⟩ := Shorten.binder l
  obtain ⟨_,g,v⟩ := Shorten.binder r
  cases T.lam.inj g
  obtain ⟨_,a,z⟩ := WeakHead.factor u
  obtain ⟨_,c,w⟩ := WeakHead.factor v
  cases a with
  | step a => cases a with | left a => cases a with | left a => cases a with | left a => cases a with | left a => cases a with | left a => cases a
  | refl =>
    cases c with
    | step c => cases c with | left c => cases c with | left c => cases c with | left c => cases c with | left c => cases c with | left c => cases c
    | refl =>
      cases z with | app z _ =>
        cases z with | app _ a =>
          cases w with | app w _ =>
            cases w with | app _ c =>
              have one : Rigid (ren some ident) := by intro n t; cases t with | lam p => cases p; rfl
              have two : Rigid (ren some dd) := by
                intro n t
                cases t with | lam p => cases p with | app i j => cases i; cases j; rfl
              cases (two.eq a).symm.trans (one.eq c)
#print axioms shift
#print axioms different
end FrontierResearch.FeedbackLinks

```
