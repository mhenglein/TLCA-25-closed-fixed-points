# Tester.lean

Historical Lean input for coordinator/stream-tester. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Links
import FrontierResearch.Projection
namespace FrontierResearch.StreamTester
open T Injective
local infixl:70 " ·ₗ " => T.app
def outer : Stages.Data := ⟨const ident,ident,ident,ident⟩
def J (x : Closed) := lam (Stages.item outer 0 x)
def key (a b : Closed) := J (box a b)
def half (d : Closed) : Closed :=
  lam (var none ·ₗ ren some (const (const ident)) ·ₗ var none ·ₗ ren some d ·ₗ
    ren some ident ·ₗ (var none ·ₗ var none))
def head (d : Closed) := half d ·ₗ const (const ident) ·ₗ half d ·ₗ d ·ₗ ident
theorem literal (d : Closed) :
    sub (plug (half d))
      (var none ·ₗ ren some (const (const ident)) ·ₗ var none ·ₗ ren some d ·ₗ
        ren some ident ·ₗ (var none ·ₗ var none)) =
      head d ·ₗ (half d ·ₗ half d) := by
  simp only [sub,plug,cancel,head]
theorem inject (x y : Closed) : Beta (J x) (J y) ↔ Beta x y := by
  have t : ∀ i, Beta (Stages.entry outer i) (Stages.twice outer i) :=
    fun i => (constApply ident (Stages.index outer i)).trans
      (constApply ident (ident ·ₗ Stages.index outer i)).symm
  have a := Links.applyBody outer x
  have b := Links.applyBody outer y
  exact ⟨fun h => (Links.injectiveIff outer).mpr t x y (a.trans (h.trans b.symm)),
    fun h => a.symm.trans ((Beta.app .refl h).trans b)⟩
theorem both (a b c d : Closed) :
    Beta (key a b) (key c d) ↔ Beta a c ∧ Beta b d := by
  unfold key
  rw [inject]
  exact ⟨project,fun h => boxCongr h.1 h.2⟩
def dd : Closed := lam (var none ·ₗ var none)
theorem tester (u k E : Closed)
    (test : ∀ x y, Beta (E ·ₗ x ·ₗ y) k ↔ Beta x y) :
    (∀ x y, Beta (key u (E ·ₗ x ·ₗ y)) (key u k) ↔ Beta x y) ∧
    ¬ Beta (key u (E ·ₗ ident ·ₗ dd)) (key u k) := by
  have h (x y : Closed) : Beta (key u (E ·ₗ x ·ₗ y)) (key u k) ↔ Beta x y :=
    (both _ _ _ _).trans ⟨fun w => (test _ _).mp w.2,fun w => ⟨.refl,(test _ _).mpr w⟩⟩
  refine ⟨h,fun t => ?_⟩
  have a : Rigid ident := by intro n t; cases t with | lam p => cases p; rfl
  have b : Rigid dd := by
    intro n t
    cases t with
    | lam p => cases p with | app l r => cases l; cases r; rfl
  cases rigidBeta a b ((h _ _).mp t)
#print axioms literal
#print axioms both
#print axioms tester
end FrontierResearch.StreamTester

```
