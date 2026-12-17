# Checking delayed sites

17 December 2026 · [Argument](../notes/finite-sites.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7816830310) · branch `codex/tlca25-captured-arguments-20261217`, based on main b93cc680 after [2371a7c7](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2371a7c7feab1aa7770e6bc833510016256b26cd).

## What could go wrong

* **Forced ticks.** A spine delay alone is insufficient if the self-application is already present under a pending lambda. The guard h in front of the leftmost s makes that application impossible until the release. For the last binder the entire unreleased body is normal. The literal restart has to use h again as the last operand. The guard is part of the reduction proof, not an opaque primitive.
* **Dropping a layer.** It would be wrong to subtract K from a general comparison to G(Wₖ) and simply rename its source Wₖ. Each charged child in §2 starts from the original Wₖ by definition. One round under a substitution can advance an argument and copy the result, with no contraction requiring a new step inside that result. A one-sided minimum is essential. An unrestricted charge on the opposite arm could exceed the saving. An independent early review identified these points. `Machine.expensive` checks the directed argument.
* **What is free.** A newly exposed Wₖ can still be pending. A free weak head path from it is justified in the proof only if it contains a proper closed zero. Blindness of the open operator then gives the path, as tested by `continuation`. The lower bound is sharp for R=G(Wₖ), reaching R after K compulsory steps. At that point the child Wₖ needs K rounds to reach any reduct of R. If one goes on to release the child itself its new spelling has price zero against R. This rules out carrying the lower bound over arbitrary later reductions.
* **One spelling at a time.** A mark surviving an exterior step gives an actual reduct of its old spelling. This does not identify an incoming supplier from the receiver of a projected step. No backwards alignment is used, including in the presence of the [five-step counterexample](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/8743c016b6c7dbbb9f01adf308d9d18506f9424b/notes/returning-supplies.md#6-why-not-align-an-incoming-supplier-directly).
* **Overlapping colours.** A separate early review pointed out that replacing nested sites simultaneously by free letters is impossible. Use one actual closed history and a separate projection of that history for every colour. The outer reading ignores work inside the outer mark. The inner one sees all the gap contractions. If the two roots ever coalesce, the gap had a reduction to the inner variable. Thus every position counted *before* the openings is a distinct application, even at positions separated by long runs of lambdas. The test with transparent identity wrappers prevents counting arbitrary β-expansions. The nested rightmost control rules out using a prefix-free bound without disjointness.
* **Repeated inputs.** One live descendant of a group need not give the group's entire open equation. For example Ω z z has two distinct live leaves. Changing only one is not the diagonal. Sections 2–4 keep the entire group through all copies and erasures. The singleton additional hypothesis in §5 licenses the reduction to one actual mark by joint erasure. No bound on the other variable is required.
* **Choice of the subsequence.** Finitely many occurrences per class would not by itself justify an algorithm for avoiding earlier classes. The extra semidecision uses actual disjoint positions and open β-proofs. The cutoff argument requires maximality, established on the tail selected with two fixed natural constants. It does not decide an arbitrary maximum.
* **Literal sites at a join.** Independent review challenged the step from a β-equality to a literal pending subterm. An arbitrary equivalence gives no such step, as Ω versus (λx.Ω) I shows. Section 6 now gives the forward restart induction explicitly. Both arms end at the same actual tree. The source carrying a pending mark follows its own arm, and the mark is renewed by literal syntax on its last tick. Similarly the tree insertion is a conversion followed by a join. No proof uses a reduction reversing a prior arm.
* **Several replacements.** Section 6 needs only congruence inside closed contexts and tests one address at a time. A group may be ineffective when changed just inside one child. Minimality permits deleting that change, keeping the others outside the child. No common answer is inferred on a union of independently effective groups.

## Computational checks

Run from the root.

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/sites_check.py | diff -u results/captured-arguments/sites.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.OpenLabels.Fill FrontierResearch.Directed.Delay
python3.12 -B ../experiments/captured-arguments/sites_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [nameless test](../experiments/captured-arguments/sites_check.py) uses Python 3.12.5 and the [previous syntax and single-step routines](../experiments/captured-arguments/background_check.py). No randomness or external input. The [result](../results/captured-arguments/sites.json) uses seven normal decoders, including a duplicator, an eraser, both together and copies below binders. With k in {0,1,4,11,35} the tests cover 462 pending forms. For proper closed parts the direct head evaluator verifies an exposed lambda within k+8 steps. The full parallel choices on each pending stage give just stuttering and one tick.

The seven finite open graphs were exhausted, with 114 states and 260 immediate contractions in total. The 40,000-state guard aborts a nonexhausted run. For k in {0,1,4} fill each free occurrence independently at stage 0, 1 or k+2. One evaluator computes all parallel targets of this closed term by recursive substitution. Another colours the original occurrences separately and combines an open parallel round with either zero or one tick at each original occurrence. All 1,962 cases give the same sets. Their cardinalities sum to 28,422. The open checks include 147 copied and 18 erased label instances. They also compare the closed and open head contraction. The final control uses the previously proved nonempty rightmost chains and removable identity gaps up to length nine. It does not decide transparency for general terms.

## Lean boundaries

The [Lean generator](../experiments/captured-arguments/sites_lean.py) tests one specific risk. Does the actual parallel substitution calculus allow the layer cost deduction for a forced closed restart, even under nested copying? `Layer` allows different closed zero fillings at different occurrences. Its syntax lemmas adapt [OpenLabels.Fill](../formal/FrontierResearch/OpenLabels/Fill.lean), with a predicate on the children in place of unbounded reduction. `charge` permits changing that predicate by one tick under a parallel step. `forFree` and `continuation` lift the open head steps. The price proof uses the [actual comparison](../formal/FrontierResearch/Directed/Budget.lean#L54) and the [dummy-argument routines](../formal/FrontierResearch/Directed/Delay.lean).

With Lean 4.33.1, `charge`, `forFree`, `continuation`, `Machine.advance`, `Machine.gratis`, `Driver.go`, `Driver.fixedHere` and `Driver.allTicks` use propext and Quot.sound. `Machine.expensive` and `Driver.price` also use Classical.choice. The last theorem assumes Q normal, Wₖ a zero, a head step available at every reduct of G(z), β-equality to R and no R-reduct at any pending form. The formal blocking condition also excludes the intermediate binder rows with **any** number of remaining dummies, even more than k. These have no proper closed zero by the same prefix argument. The proof returns one concrete joint reduct with a genuine open layer and the forward price exclusion for every child, including weak head continuations of released children. The test checks fixedness separately under the assumption Q I →* F.

The discharge of the blocking and head hypotheses, the marked-site arguments, effective selection and infinitude conclusions are ordinary proofs. No additions to the formal library or publication. SHA-256 hashes follow.

```text
67b1717c2cb4c6233dce212baae6a2b253079fb7a40aef15d5e5b7690521de5c  sites_check.py
99fcb65e5196f440a678842e8cf52e83e5da4475c2532ddc960c340de6245815  sites_lean.py
1cde714dab2b5f396935e8f6b839f01c053a6736fa85be75ef21a17be6054c3b  sites.json
```
