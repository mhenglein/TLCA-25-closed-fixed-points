# An unrestricted print need not be productive · Lean input

28 December 2026 · [Reproduction](certificates-replay.md)

[Review](../../reviews/interior28/certificates.md). The input constructs the arbitrary data and excludes even one productive reading at the indicated literal content. There is no certified decoder here.

SHA-256 `3703ca974233f99b412fa9ffafa4414f8b7cad3091f837b4365f38fd3adbcfef`

```lean
import FrontierResearch.FixedTraces.Shell
import FrontierResearch.FixedTraces.Put
import FrontierResearch.FiniteTemplates.Guard
import FrontierResearch.Factor
import FrontierResearch.DuplicationGroups.Unary

namespace FrontierResearch.PrintSlotTry2
open T Bohm Factor Stages
open FrontierResearch.FixedTraces
open FrontierResearch.FixedTraces.Stage
open FrontierResearch.FixedTraces.Shell
open FrontierResearch.FixedTraces.Put
open FrontierResearch.FiniteTemplates.Guard
open FrontierResearch.DuplicationGroups.Unary
open FrontierResearch.Choices
open FrontierResearch.Injective (it)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def packT {A : Type} (x : T A) : T A := lam (var none ·ₗ ren some x)

def printBody (i : Nat) (c : Stages.Data) : Stages.Body :=
  guard i ·ₗ Shell.L c (packT (var none))

noncomputable def install (i : Nat) (c : Stages.Data) (b : Stages.Body) : Stages.Body :=
  Put.put (printBody i c) none b

def cOmega : Stages.Data :=
  { e := lam (Bohm.closedIn (Factor.pack Factor.omegaTerm))
    s := lam (var none)
    d := lam (var none)
    t := lam (var none) }

theorem entryOmegaAt (k : Nat) :
    Red (Stage.entry (A := Empty) cOmega k)
      (Bohm.closedIn (Factor.pack Factor.omegaTerm)) := by
  simp only [Stage.entry, Stage.liftClosed, cOmega,
    Bohm.closedIn, ren]
  exact .step WeakHead.Head.root.par .refl

theorem betaSubRed {A B : Type} {s : A → T B} {m n : T A} (h : Beta m n) :
    Beta (sub s m) (sub s n) := by
  obtain ⟨r,l,r'⟩ := churchRosser.mp h
  exact (Probes.subRed s l).sound.trans (Probes.subRed s r').sound.symm

theorem installProductiveRoot {b : Stages.Body} (h : Productive b) :
    ∃ q, Beta (install 0 cOmega b) (guard 0 ·ₗ q) := by
  obtain ⟨t, ht⟩ := appears h
  have hr : Beta (install 0 cOmega b)
      (install 0 cOmega (var none ·ₗ t)) := by
    unfold install
    exact betaSubRed (s := Put.set none (Bohm.closedIn (lam (printBody 0 cOmega))))
      ht.sound
  have e : install 0 cOmega (var none ·ₗ t) =
      Bohm.closedIn (lam (printBody 0 cOmega)) ·ₗ install 0 cOmega t := by
    unfold install
    rw [Put.appPut, Put.putF]
  have r : Red (install 0 cOmega (var none ·ₗ t))
      (Put.out (printBody 0 cOmega) (install 0 cOmega t)) := by
    rw [e]
    exact Put.supply _ _
  rw [Put.out, printBody] at r
  exact ⟨_, hr.trans r.sound⟩

theorem noInstallOmega {b : Stages.Body} (h : Productive b)
    (q : Red (install 0 cOmega b) (Bohm.closedIn Factor.omegaTerm)) : False := by
  obtain ⟨u, r⟩ := installProductiveRoot h
  obtain ⟨z, l, rr⟩ := churchRosser.mp (r.symm.trans q.sound)
  obtain ⟨u', a, _⟩ := FrontierResearch.FiniteTemplates.Guard.parts l
  have omegaOpenRigid : Rigid (Bohm.closedIn Factor.omegaTerm : T (Option Empty)) := by
    intro n e
    simp only [Bohm.closedIn, Factor.omegaTerm, Factor.self, ren] at e ⊢
    cases e with
    | app l r =>
      rw [rigidLam (rigidSpine none 1) l,
        rigidLam (rigidSpine none 1) r]
      change (lam (spine none 1) : T (Option Empty)) ·ₗ lam (spine none 1) =
        lam (var none ·ₗ var none) ·ₗ lam (var none ·ₗ var none)
      rfl
    | root l r =>
      cases rigidLam (rigidSpine none 1) r
      cases rigidSpine none 1 l
      rfl
  have b0 : z = Bohm.closedIn Factor.omegaTerm := Rigid.eq omegaOpenRigid rr
  rw [a] at b0
  cases b0

end FrontierResearch.PrintSlotTry2
```
