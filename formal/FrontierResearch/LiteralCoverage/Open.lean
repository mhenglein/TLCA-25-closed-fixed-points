import FrontierResearch.ZeroReturn.Search
import FrontierResearch.FiniteSections.Results

/-! Search for a reduct of an open term whose instance is reached from W.
The reduction scripts operate on closed terms, so bind the one free name. -/
namespace FrontierResearch.LiteralCoverage.Open
open T Data D
set_option autoImplicit false

def closeName : Unit → Option Empty := fun _ => none

def close (m : T Unit) : Closed := lam (ren closeName m)

theorem closeRed {m n : T Unit} (h : Red m n) : Red (close m) (close n) := by
  exact .lam (Generator.renameRed h closeName)

theorem codeSub {a : T Unit} (Y : Closed) :
    Moves.subst0 (r (syntaxOf (close a))) (syntaxOf Y) =
      syntaxOf (sub (fun _ : Unit => Y) a) := by
  simp only [syntaxOf, close, enc, Data.r]
  rw [Moves.substOk,subRen]
  rfl

theorem search (E : T Unit) (W : Closed) :
    Histories.Search (fun Y : Closed =>
      ∃ a : T Unit, Red E a ∧ Red W (sub (fun _ => Y) a)) := by
  let cE : Closed := close E
  let check := fun x s =>
    EnumData.eqD (Scripts.run (r s) (syntaxOf W))
      (Moves.subst0 (r (Scripts.run (l s) (syntaxOf cE))) x)
  have hW : Build (fun d : D => Scripts.run (r (r d)) (syntaxOf W)) :=
    Scripts.runBuild.two (.right (.right .input)) (.fixed _)
  have hE : Build (fun d : D => Scripts.run (l (r d)) (syntaxOf cE)) :=
    Scripts.runBuild.two (.left (.right .input)) (.fixed _)
  have hTarget : Build (fun d : D =>
      Moves.subst0 (r (Scripts.run (l (r d)) (syntaxOf cE))) (l d)) :=
    Moves.substBuild.two hE.right (.left .input)
  refine ⟨check, EnumData.eqBuild.two hW hTarget, ?_⟩
  intro Y
  constructor
  · rintro ⟨a, hEa, hWa⟩
    obtain ⟨sE, hsE⟩ := Scripts.runComplete (closeRed hEa)
    obtain ⟨sW, hsW⟩ := Scripts.runComplete hWa
    refine ⟨p sE sW, ?_⟩
    unfold check
    rw [Data.l, Data.r, hsE, hsW]
    exact (EnumData.eq_ok _ _).mpr (codeSub Y).symm
  · rintro ⟨s, hs⟩
    obtain ⟨A, hA, hcodeA⟩ := Scripts.runSound (l s) cE
    obtain ⟨B, hB, hcodeB⟩ := Scripts.runSound (r s) W
    obtain ⟨c, hAeq, hAc⟩ := Shorten.binder hA
    obtain ⟨a, hEa, hc⟩ := Recurrence.unrename E hAc
    have hcodeA' : Scripts.run (l s) (syntaxOf cE) = syntaxOf (close a) := by
      rw [hcodeA, hAeq, hc]
      rfl
    have heq : EnumData.eqD (Scripts.run (r s) (syntaxOf W))
        (Moves.subst0 (r (Scripts.run (l s) (syntaxOf cE))) (syntaxOf Y)) = z := hs
    have heq' := (EnumData.eq_ok _ _).mp heq
    rw [hcodeB, hcodeA', codeSub] at heq'
    exact ⟨a, hEa, (syntaxInj heq') ▸ hB⟩

end FrontierResearch.LiteralCoverage.Open
