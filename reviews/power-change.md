# Review of the pointwise power test

16 December 2026 · [Argument](../notes/power-change.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7769302230) · base 2e0cb7532e2eba9c056ccd0897d2d551f4351b71

## Adversarial checks

* A proof by comparing only outermost guards works with B closed in §3. Independent review supplied the counterexample with T and Z when B can depend on c. It has permanent internal guards. The proof instead compares a naked c in a particular parent application. A final argument c in a marked call has a different parent. Endpoints with multiple copies or counterfeit tags were checked separately.
* Independent checks of the power extension covered substitution of arbitrary nonnormal bodies, the reading under the half before r is supplied, survival of original tags by projecting to a fresh variable and alignment in a further reduct of a join. Identical halves are convenient and are obtained by full development. The argument needs only closed halves at the final comparison.
* Agreement on application alone does not justify either the injection into solutions or uniqueness. Separate review checked the cofinal exclusion of a closed operator with final argument c, the finite-range argument in the erasure case and lifting the single closed Ω test. No proof of (1) for general F is assumed.

## Computation

Run `python3.12 experiments/power-change/trace.py | diff - results/power-change/check.json`. The [script](../experiments/power-change/trace.py) uses no random choices. Its [result](../results/power-change/check.json) records 12,510 contractions checked with both de Bruijn and named substitution. Tested powers 2 through 6 at four choices of b, including a free variable. The comparison of completed readings with concrete reductions runs four rounds on seven bodies, including a duplicator, divergence and a whole counterfeit tag. There are 38 completed calls. For six nonerasing bodies times the labels I,K,Ω, the exact tag occurs at all endpoints through six individual steps (4,968 distinct endpoints summed over cases). The labels are rigid under reduction here. The Ω control also checks equality after an application of the η pair and persistence of both original spellings under full development.

The first attempted delayed erasure control λu.u I y keeps y at every power. The failed check led to λu.u (y L) in §4. Review found that the initial script's reading developed the original body once per round, adequate only for the original controls. The revised script advances the body itself each round and adds (I I) y, whose first development still has a redex. The computations do not quantify over all reductions.

## Lean stdin

**Question.** In the actual pure β library does cofinal avoidance of every closed operator with final fresh argument suffice to infer X = λc.b from X c = b? Yes. Run from formal with `LEAN_NUM_THREADS=1 lake env lean --stdin`, Lean 4.33.1. The first draft of the induction used the wrong generalized variable and omitted the generalized premise of the induction hypothesis. The following corrected check reported only `[propext, Quot.sound]` for recover. It checks this implication given the cofinal premise. The reading, protection test and theorem are ordinary arguments.

```lean
import FrontierResearch.SlotEvaluation.Choice
namespace PowerChange
open FrontierResearch T
abbrev Body := T (Option Empty)
def test (X : Closed) : Body := app (ren some X) (var none)
theorem expose {X : Closed} {a : Body} (p : Red (test X) a)
    (q : ∀ U : Closed, a ≠ test U) : ∃ b, Red X (lam b) := by
  generalize e : test X = m at p
  induction p generalizing X with
  | refl => exact (q X e.symm).elim
  | step l _ ih =>
    rw [← e] at l
    unfold test at l
    generalize h : ren some X = z at l
    cases l with
    | app u v =>
      cases v
      rw [← h] at u
      obtain ⟨Y,g,rfl⟩ := Recurrence.unrenameStep _ u
      obtain ⟨b,f⟩ := ih (X := Y) q rfl
      exact ⟨b,.step g f⟩
    | root u v =>
      cases X with
      | var | app => contradiction
      | lam b => exact ⟨b,.refl⟩
theorem recover {X : Closed} {b : Body} (p : Beta (test X) b)
    (q : ∀ a, Red b a → ∃ d, Red a d ∧ ∀ U, d ≠ test U) : Beta X (lam b) := by
  obtain ⟨a,l,r⟩ := churchRosser.mp p
  obtain ⟨d,g,h⟩ := q a r
  obtain ⟨c,f⟩ := expose (l.trans g) h
  have u : Red (test X) c := Generator.openRed f
  exact f.sound.trans (.lam (u.sound.symm.trans p))
#print axioms PowerChange.recover
end PowerChange
```
