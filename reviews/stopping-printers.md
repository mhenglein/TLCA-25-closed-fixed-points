# Review of stopping the printers

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7781283855) · [Argument](../notes/stopping-printers.md) · Base 4d04e258d7b32b8469938ed8660ed4b7c997500b on codex/tlca-25-20261214.

**Status.** Informal results, focused Lean check below. No solution to Q001. No formal library edits, full build or publication work.

## Proof audit

* An independent review of §§1–2 checked the guard count, movement inside nonnormal tags, exact stopping at the binder, the cost c on the right and recovery of a reduct of the unnormalized raw end. It supplied the enlargement by predecessors for each finite period. The control requires its extra mandatory link.
* Another reviewer checked §§3–4 including indices which still contain redexes, the recursion on program indices, the cycle prices with different names for a key and the missing requirement one might suspect on q Dᵢ. A uniformity issue was corrected. The first compiler uses syntax for z. The note now gives the version with a separate argument z too. Internal reductions during a guard round affect both the key and the tag in that version.
* A separate attempt on feedback observed that the cycles collapse at every accepted level, yielding the small kernel and the restriction on predecessors. To check the converse direction, the Ω input cannot be a fixed value, and an equality of its output with the image of B(z) needs a nonreflexive link at this very key. The conclusion does not decide whether such a link exists from the levels alone.
* The directed criterion was checked against [Budget](../formal/FrontierResearch/Directed/Budget.lean) and [Project](../formal/FrontierResearch/Directed/Project.lean). The second comparison in the triangle starts at the previous right source, even if the common reduct was very far from it. The exact head stop at V in §1 is important. Simply returning C J₀ applied to the recursive call could leave a further application after consuming the tag. A pending tag argument on the other side would then be insufficient for the argument. In §3, replacing an arbitrary right field by an equal decoded term would have the wrong direction. Dispatch to the first binder supplies that field literally.
* For §5 the quantifiers range over finite proofs, including invalid strings. The lower bound construction always gives one of the two counts it distinguishes. It says nothing about which other finite counts occur. Check the projection to injective operators against [Universal](../formal/FrontierResearch/CongruenceFeedback/Universal.lean).

## Lean question

Does the escape from the menu of §1 require symmetry of the price or a uniform bound for nonfixed members? No. With the library's untagged delayed point the following passed via Lean 4.33.1, from the formal directory with the pinned toolchain and LEAN_NUM_THREADS=1, using `lake env lean --stdin`. The axiom report was propext and Quot.sound. The first recursion attempt left the decreasing index implicit at the wrong binder and failed. The explicit {i : Nat} below fixes the declaration.

```lean
import FrontierResearch.Directed.Criteria
namespace FrontierResearch.Frozen
open T Directed Directed.Budget
local infixl:70 " ∙ " => T.app
variable {f : Closed} {u : Closed → T (Option Empty)}
    {pool : Closed → Prop} {b h : Nat}
theorem escape
    (expose : ∀ x : Closed, Red (f ∙ x) (lam (u x)))
    (step : ∀ y, pool y → Fixed f y →
      ∃ z, pool z ∧ Compare b y (lam (u z)))
    (read : ∀ k x z, pool z → Compare k (lam (u x)) (lam (u z)) →
      ∃ w, pool w ∧ Compare k x w)
    (lt : b < h) {i : Nat} {y : Closed} (mem : pool y)
    (cmp : Compare i (Delay.point h f) y) : False := by
  have fy := Payload.fixedOfBeta (Delay.fixed h f) cmp.sound
  obtain ⟨z, hz, q⟩ := step _ mem fy
  obtain ⟨_, a, c⟩ := cmp.right q
  obtain ⟨_, rfl, _⟩ := Shorten.binder c
  obtain ⟨k, e, r⟩ := Delay.spent a
  have l := (Compare.left ⟨_,r,c⟩
    ((Delay.restart h f).trans (expose (Delay.point h f))))
  obtain ⟨w, hw, next⟩ := read _ _ _ hz l
  exact escape expose step read lt hw next
termination_by i
decreasing_by omega
#print axioms escape
end FrontierResearch.Frozen
```

Here `Compare` is an actual parallel comparison of terms, `Fixed` uses β, and `Delay.spent` counts serial guards. The check takes exposure, the bound for fixed members and the reading as hypotheses. The reading here is required for all x. For the §2 application one can include all later raw ends too, since none of them is fixed. This does not check tag separation, list compilation, the forest reading, variable-key steps or the complexity conclusions.

## Finite traces

Run `python3 -B experiments/stopping-printers/trace.py | diff - results/stopping-printers/check.json` at the root. [Source](../experiments/stopping-printers/trace.py) and [output](../results/stopping-printers/check.json). Python 3.13.13, no random inputs, cap of 500 head iterations in the accumulator test. Exceeding it is inconclusive and raises an exception.

* 54 cases with periods 1,2,3 at all phases, labels I, Ω, Ω K, and 1,4,13 guards. The label first has an extra I application around the whole tag which is reduced during the delay. The smaller guard samples check syntax alone. The decoded example uses the literal layer ⟨I x,Ω⟩. The I redex on x must still be present.
* 18 dispatch cases, counts 0 through 5 with three spellings each. The keys and evaluator have redexes that must remain. All 2,217 contractions checked by agreement of fresh names and de Bruijn substitution. These finite traces test local formulas only. No enumeration of fixed terms, search for nonequivalence or simulation of the self-referential trial program was used.

SHA-256 at the run

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
36b64dd981a388c3d0d7397fca6ec1c044334a4611b24398166a0baa5ab202ca  experiments/stopping-printers/trace.py
270c4d55e9206b72bb308520b6e6cfdc7c148dce997106360d07de68654dc2fa  results/stopping-printers/check.json
```
