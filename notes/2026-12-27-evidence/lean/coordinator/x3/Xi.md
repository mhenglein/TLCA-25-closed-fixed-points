# Xi.lean

Historical Lean input for coordinator/x3. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Bohm
namespace FrontierResearch.X3
open T Factor BohmSeed
local infixl:70 " ·ₗ " => T.app
variable {A B : Type}

-- For the literal MPSS operator, does the source bottom fail, and do
-- all the proposed tagged replacements actually solve the beta equation?
def xi : Closed := lam (lam
  (var (some none) ·ₗ (var (some none) ·ₗ (K ·ₗ var none)) ·ₗ ren some (ren some omegaTerm)))
def body (z : T A) : T A := lam
  (ren some z ·ₗ (ren some z ·ₗ lam (var (some none))) ·ₗ ren some (Bohm.closedIn omegaTerm))
def halfX (i : Nat) : T A :=
  lam (const (body (var none ·ₗ var none ·ₗ tag i)))
def u (i : Nat) : Closed := halfX i ·ₗ halfX i ·ₗ tag i

theorem action (z : Closed) : Beta (xi ·ₗ z) (body z) := by
  apply Beta.trans Beta.root
  simp only [body,sub,up,plug]
  exact .lam (.app (.app .refl (.app .refl .root)) .refl)

theorem substitute (s : A → T B) (z : T A) : sub s (body z) = body (sub s z) := by
  simp only [body,sub,shift,Bohm.closedSub,up]
  rfl

theorem solves (i : Nat) : Fixed xi (u i) := by
  apply Beta.trans (action _)
  apply Beta.symm
  unfold u
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [const,sub,shift,substitute,sub,sub,sub,tagSub]
  exact constApply _ _

theorem toLam {x y : T A} (r : Red x y) (a : ∃ t, x = lam t) : ∃ t, y = lam t := by
  induction r with
  | refl => exact a
  | step h _ ih =>
    obtain ⟨_,rfl⟩ := a
    cases h with
    | lam => exact ih ⟨_,rfl⟩

theorem sourceBottom : ¬ Fixed xi omegaTerm := by
  intro f
  obtain ⟨y,h,r⟩ := churchRosser.mp ((action _).symm.trans f)
  obtain ⟨_,e⟩ := toLam h ⟨_,rfl⟩
  rw [omegaControl.2.1 _ r] at e
  cases e

theorem sourceI : Fixed xi ident := by
  apply Beta.trans (action _)
  apply Beta.lam
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans (Beta.app Beta.root .refl)
  exact Beta.root
#print axioms solves
#print axioms sourceBottom
#print axioms sourceI
end FrontierResearch.X3

```
