# A new bound name in an unrestricted clash · Lean input

28 December 2026 · [Reproduction](visible-replay.md)

[Review](../../reviews/interior28/visible.md). This control uses an auxiliary relation. The version for the actual relation with a closed input is at the end of HaloFinal.

SHA-256 `4c8c77bf2e5e846fdd30fe1b069383e3a83dee839522ef52e1b6c1986f799c40`

```lean
import FrontierResearch.FiniteTemplates.Guard
import FrontierResearch.ClosedChoices.Mark

namespace FrontierResearch.Binder23Trial1
open T Bohm BohmSeed
open FiniteTemplates.Guard (guard guardRen)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A : Type} {i : Nat} {f : A}

def turn (x : T A) : T A := lam (var none ·ₗ ren some x)
def mark (x : T A) : T A := lam (var none ·ₗ var none ·ₗ ren some x)

def Absent (_ : T (Option Empty)) : Prop := True

def copy (f : A) (m : T (Option Empty)) : T A := ren (fun _ => f) m

inductive Clash (i : Nat) : {A : Type} → A → T A → T A → Prop where
  | v {A : Type} {f x : A} : Clash i f (var x) (var x)
  | ap {A : Type} {f : A} {m n p q : T A} :
      Clash i f m p → Clash i f n q → Clash i f (m ·ₗ n) (p ·ₗ q)
  | abs {A : Type} {f : A} {m n : T (Option A)} :
      Clash i (some f) m n → Clash i f (lam m) (lam n)
  | lost {A : Type} {f : A} {m n : T A} :
      Clash i f (var f ·ₗ m) (guard i ·ₗ n)
  | made {A : Type} {f : A} {m n : T A} :
      Clash i f (guard i ·ₗ m) (var f ·ₗ n)
  | cross {A : Type} {f : A} {a : T (Option Empty)} {n : T A} :
      Absent a → Clash i f (var f ·ₗ copy f a) (var f ·ₗ n)

theorem renSome_ne_varNone (y : T A) :
    ren some y ≠ (var none : T (Option A)) := by
  intro e
  induction y with
  | var x => simp only [ren] at e; cases e
  | app l r ihl ihr => simp only [ren] at e; cases e
  | lam b ih => simp only [ren] at e; cases e

theorem renSome_ne_appVarNone (y : T A) (a : Option A) :
    ren some y ≠ (var a ·ₗ var none : T (Option A)) := by
  induction y with
  | var x => simp only [ren]; intro e; cases e
  | app l r ihl ihr =>
    simp only [ren]
    intro e
    exact renSome_ne_varNone r (T.app.inj e).2
  | lam b ih => simp only [ren]; intro e; cases e

theorem turnCounterexample (i : Nat) (f : Unit) :
    ∃ x n, Clash i f (turn x) n ∧
      ¬ ∃ y, n = turn y ∧ Clash i f x y := by
  let x : T Unit := guard i ·ₗ var f
  let n : T Unit := lam (var none ·ₗ (var (some f) ·ₗ var none))
  have hr : Clash i (some f) (ren some x)
      (var (some f) ·ₗ var none) := by
    unfold x
    simp only [ren, guardRen]
    exact Clash.made
  have h : Clash i f (turn x) n := by
    unfold turn
    apply Clash.abs
    apply Clash.ap
    · exact Clash.v
    · exact hr
  refine ⟨x, n, h, ?_⟩
  rintro ⟨y, eq, _⟩
  have bodyEq := T.lam.inj eq
  have rightEq := (T.app.inj bodyEq).2
  exact renSome_ne_appVarNone y (some f) rightEq.symm

theorem markCounterexample (i : Nat) (f : Unit) :
    ∃ x n, Clash i f (mark x) n ∧
      ¬ ∃ y, n = mark y ∧ Clash i f x y := by
  let x : T Unit := guard i ·ₗ var f
  let n : T Unit := lam ((var none ·ₗ var none) ·ₗ (var (some f) ·ₗ var none))
  have hr : Clash i (some f) (ren some x)
      (var (some f) ·ₗ var none) := by
    unfold x
    simp only [ren, guardRen]
    exact .made
  have h : Clash i f (mark x) n := by
    unfold mark
    apply Clash.abs
    apply Clash.ap
    · apply Clash.ap <;> exact Clash.v
    · exact hr
  refine ⟨x, n, h, ?_⟩
  rintro ⟨y, eq, _⟩
  have bodyEq := T.lam.inj eq
  have appEq := T.app.inj bodyEq
  have rightEq := appEq.2
  exact renSome_ne_appVarNone y (some f) rightEq.symm

end FrontierResearch.Binder23Trial1
```
