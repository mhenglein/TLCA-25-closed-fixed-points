# Two different absorbing terms · Lean input

28 December 2026 · [Reproduction](letters-replay.md)

[Proof](loop.md). Includes a section and retraction both fixing two absorbers. It does not assign a finite total to any operator.

SHA-256 `e5ec16e95f4ba6a0edf70870ec5c86cfa3753b1ce3d02c6b795609cb3e192b90`

```lean
import FrontierResearch.Size13Audit.Cycles
import FrontierResearch.ZeroReturn.Sequence
import FrontierResearch.Generator
import FrontierResearch.Probes

namespace FrontierResearch.CounterexampleTower
open T Factor Generator Bohm
local infixl:70 " ·ₗ " => T.app

def omega : Closed := Factor.omegaTerm

theorem noOmega_var {A : Type} (x : A) : ¬ Part omega (var x) := by
  intro q
  cases q

def delta : Closed := lam (lam (var (some none) ·ₗ var (some none)))
def a : Closed := delta ·ₗ delta

inductive Tower : {A : Type} → T A → Prop where
  | base {A : Type} : Tower (closedIn a : T A)
  | more {A : Type} {m : T (Option A)} : Tower m → Tower (lam m)

theorem deltaPar {A : Type} {q : T A} (h : Par (closedIn delta) q) : q = closedIn delta := by
  cases h with
  | lam h =>
    cases h with
    | lam h =>
      cases h with
      | app l r =>
        cases l
        cases r
        rfl

theorem noOmega_delta {A : Type} : ¬ Part omega (closedIn delta : T A) := by
  intro q
  cases q with
  | under q =>
    cases q with
    | under q =>
      cases q with
      | left q =>
        apply noOmega_var _
        simpa only [ren] using q
      | right q =>
        apply noOmega_var _
        simpa only [ren] using q


theorem towerPar {A : Type} {m n : T A} (h : Tower m) (p : Par m n) : Tower n := by
  cases h with
  | base =>
    cases p with
    | app l r =>
      have l' : _ = closedIn delta := deltaPar l
      have r' : _ = closedIn delta := deltaPar r
      exact l'.symm ▸ r'.symm ▸ .base
    | root l r =>
      cases l with
      | lam l =>
        have r' : _ = closedIn delta := deltaPar r
        cases l with
        | app l r =>
          cases l
          cases r
          rw [r']
          change Tower (lam (closedIn a : T (Option A)))
          exact .more .base
  | more h =>
    cases p with
    | lam p => exact .more (towerPar h p)

theorem towerRed {A : Type} {m q : T A} (tm : Tower m) (h : Red m q) : Tower q := by
  induction h with
  | refl => exact tm
  | step p _ ih => exact ih (towerPar tm p)

theorem aTower {q : Closed} (h : Red a q) : Tower q :=
  towerRed .base h

theorem towerNoOmega {A : Type} {m : T A} (h : Tower m) : ¬ Part omega m := by
  induction h with
  | base =>
    intro q
    cases q with
    | left q =>
      exact noOmega_delta q
    | right q =>
      exact noOmega_delta q
  | more h ih =>
    intro q
    cases q with
    | under q => exact ih q

end FrontierResearch.CounterexampleTower

namespace FrontierResearch.CounterexampleDirect

open T Factor Bohm Generator
local infixl:70 " ·ₗ " => T.app

def cin (m : Closed) {A : Type} : T A := ren Empty.elim m

def delta : Closed := lam (lam (var (some none) ·ₗ var (some none)))
def a : Closed := delta ·ₗ delta
def omega : Closed := Factor.omegaTerm
def d : Closed := lam (lam (lam
  ((var (some (some none)) ·ₗ var (some (some none))) ·ₗ var (some none))))
def dd : Closed := d ·ₗ d
def b : Closed := dd ·ₗ omega
def b1 : Closed := lam (cin b : T (Option Empty))
def lift2 (r : Closed) : T (Option (Option Empty)) :=
  ren (Empty.elim : Empty → Option (Option Empty)) r

theorem a_head : Beta a (lam (cin a : T (Option Empty))) := by
  unfold a delta cin
  apply Beta.trans Beta.root
  exact .refl

theorem a_absorbs (u : Closed) : Beta (a ·ₗ u) a := by
  have h : Beta (a ·ₗ u) (lam (cin a : T (Option Empty)) ·ₗ u) :=
    Beta.app a_head .refl
  exact h.trans (Beta.root.trans (by exact .refl))

theorem dd_head : Beta dd
    (lam (lam ((lift2 dd) ·ₗ var (some none)))) := by
  unfold dd d
  apply Beta.trans Beta.root
  simp [lift2, sub, up, plug, ren]
  exact .refl

theorem b_head : Beta b b1 := by
  have h : Beta (dd ·ₗ omega)
      ((lam (lam ((lift2 dd) ·ₗ var (some none)))) ·ₗ omega) :=
    Beta.app dd_head .refl
  apply h.trans
  apply Beta.root.trans
  simp [b1, cin, b, lift2, sub, up, plug, ren]
  exact .refl

theorem b_absorbs (u : Closed) : Beta (b ·ₗ u) b := by
  have h : Beta (b ·ₗ u) (b1 ·ₗ u) := Beta.app b_head .refl
  exact h.trans (Beta.root.trans (by exact .refl))

theorem omega_rigid : Rigid omega := Bohm.omegaRigid

theorem separate_if
    (no : ∀ q, Red a q → ¬ Part omega q)
    (keep : ∀ q, Red b q → Part omega q) :
    ¬ Beta a b := by
  intro e
  obtain ⟨q, l, r⟩ := churchRosser.mp e
  exact no q l (keep q r)

end FrontierResearch.CounterexampleDirect

namespace FrontierResearch.CounterexampleDirect
open T Factor Bohm Generator
open FastestPoint.Development (dev devRen)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def layer (x : Closed) : Closed := lam (ren some x)
def stages : Nat → Closed
  | 0 => b
  | n+1 => layer (stages n)

theorem progress (n : Nat) : Red (dev (stages n)) (stages (n+1)) := by
  induction n with
  | zero => exact Red.step (Par.root (.refl _) (.refl _)) .refl
  | succ n ih =>
    change Red (lam (dev (ren some (stages n)))) (layer (stages (n+1)))
    rw [devRen]
    exact (ih.map (fun d => d.rename some)).lam

theorem marked (n : Nat) : Part omega (stages n) := by
  induction n with
  | zero => exact .right (partSelf _)
  | succ n ih => exact .under (partRen ih some)

theorem separated : ¬ Beta a b := by
  intro h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  obtain ⟨i,p⟩ := Size13Audit.Cycles.cofinal stages progress r
  exact CounterexampleTower.towerNoOmega (CounterexampleTower.aTower (l.trans p)) (marked i)

#print axioms a_absorbs
#print axioms b_absorbs
#print axioms separated

open OpenLabels.Wait (Zero slotZero)
variable {U V J K Z : Closed}

def applyTo (J : Closed) := lam (var none ·ₗ (ren some J ·ₗ var none))
theorem applied (J x : Closed) : Beta (applyTo J ·ₗ x) (x ·ₗ (J ·ₗ x)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel]
  exact .refl

theorem pair (J : Closed) : Fixed (applyTo J) a ∧ Fixed (applyTo J) b :=
  ⟨(applied _ _).trans (a_absorbs _),(applied _ _).trans (b_absorbs _)⟩

theorem reflect (z : Zero Z) :
    Beta (applyTo J ·ₗ Z) (applyTo K ·ₗ Z) ↔ Beta (J ·ₗ Z) (K ·ₗ Z) := by
  constructor
  · intro h
    exact (ZeroReturn.Sequence.cancelBoth z z
      ((applied _ _).symm.trans (h.trans (applied _ _)))).2
  intro h
  exact (applied _ _).trans ((Beta.app .refl h).trans (applied _ _).symm)

theorem oneProbe (z : Zero Z) :
    Beta (applyTo ident ·ₗ (Z ·ₗ U)) (applyTo (const (Z ·ₗ V)) ·ₗ (Z ·ₗ U)) ↔ Beta U V := by
  rw [reflect (slotZero z _)]
  constructor
  · intro h
    exact (ZeroReturn.Sequence.cancelBoth z z
      (Beta.root.symm.trans (h.trans (constApply _ _)))).2
  intro h
  exact Beta.root.trans ((Beta.app .refl h).trans (constApply _ _).symm)

def left : Closed := lam (var none ·ₗ lam (var none))
def right : Closed := lam (lam (var (some none)))

theorem leftAbs (x : Closed) : Beta (left ·ₗ x) (x ·ₗ ident) := .root
theorem rightAbs (x : Closed) : Beta (right ·ₗ x) (lam (ren some x)) := .root

theorem split (x : Closed) : Beta (left ·ₗ (right ·ₗ x)) x := by
  apply Beta.trans (leftAbs _)
  apply Beta.trans (Beta.app (rightAbs _) .refl)
  apply Beta.trans Beta.root
  rw [cancel]
  exact .refl

theorem anchors : Fixed left a ∧ Fixed left b ∧ Fixed right a ∧ Fixed right b := by
  refine ⟨(leftAbs a).trans (a_absorbs _),(leftAbs b).trans (b_absorbs _),?_,?_⟩
  · exact (rightAbs a).trans a_head.symm
  exact (rightAbs b).trans b_head.symm

theorem proper : ¬ Beta right ident ∧ ¬ Beta left ident := by
  have u : ¬ Beta right ident := by
    intro h
    have d := (rightAbs omega).symm.trans ((Beta.app h .refl).trans Beta.root)
    obtain ⟨_,l,r⟩ := churchRosser.mp d
    rw [omega_rigid.eq r] at l
    obtain ⟨_,e,_⟩ := Shorten.binder l
    cases e
  refine ⟨u,?_⟩
  intro h
  have g : Beta (right ·ₗ omega) omega :=
    Beta.root.symm.trans ((Beta.app h.symm .refl).trans (split omega))
  obtain ⟨_,l,r⟩ := churchRosser.mp ((rightAbs omega).symm.trans g)
  rw [omega_rigid.eq r] at l
  obtain ⟨_,e,_⟩ := Shorten.binder l
  cases e

#print axioms pair
#print axioms oneProbe
#print axioms anchors
#print axioms proper
#print axioms split
end FrontierResearch.CounterexampleDirect
```
