# Author checks for the universal attempt

20 December 2026 · [Draft](../notes/universal-dec20.md) · [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7877115124) · base `2bc131d9373a716dadbb27160c5318b5f3fa0674`.

**Status.** Ordinary arguments for review. The author performed these checks. Independent mathematical review is pending. No proof of [Q001](../research/problem.md), count above one, new formal module, paper or publication is claimed.

## Scope of the checks

**Return at a clean zero, §8.** The order of quantifiers is important. Fix the finite table and the families of programs **before** the clean p and the sequence of w. Every Q,L, power, preimage and pair of listed inputs and outputs can be selected afterwards. The finite table supplies a pin that blocks all the relevant triples. In the equal-input-output case use a second actual fixed class. In the different-input-output case testing the predicate at that input already exhibits a failed pin. This uses no decision procedure on β-classes.

* I first tried two simultaneous histories and had no exclusion for a single exceptional solution. Check [the original diagram](../notes/return-obstruction.md#3-comparing-several-possible-returns) with just one history. First **restore the exterior** w marks. All r marks then take the same free y, so the resulting equation is exactly P(y). Next take the K fillings and leave the exterior name free. The final list variable is this name, regardless of how often it is used. If w and r coincide at a site, K is the identity there. It would be wrong to replace that outer occurrence twice. If a whole w mark encloses a proper r mark, clean the former first and continue tracking both.
* The preimage r is not assumed to be a zero on a reply. Injectivity at the permanently clean p gives r = p **after** the reply. This rules out the first event and supplies the hypothesis of the clean reading at every K in the second. In the permanent case some actual r witnesses membership in the image. It either reaches an abstraction or is a zero, covering both events. Injurious effects of changing a wait after the search are avoided by requiring the open equations as certificates in the event itself.
* The case of no sites would give a constant P in (20), already excluded by the fiber condition. The list calculation still works with no sites. For an empty list it never invokes a decoder.
* Every needed expression C is obtained by λ-abstraction and application. It is essential that the first reading hold at free y. An equality at p alone would give no value at the distinct d. It suffices that P fix d, not the entire table. For G = F, inserting extra powers into L gives all m ≥ 1 without a uniform bound. The value at w is in the image of the **output** power. Lowering that power by one really does admit the specified control.
* The Ω control has arbitrary fixed outputs and still fails the test on the whole fixed set. In the normal-order comparison before exposing Ω, the two redexes in the driver are the self-application followed by its remaining binder. Reductions under that binder cannot alter the last operand. After consuming it the new head is the zero Ω. At a common endpoint the two sides must be in the same case. Peeling the prefix in the latter case therefore does give a smaller join. Thus the proposed general positive test in §8.1 would need an additional premise. For example one could look for a return on a carefully chosen **presentation with the same finite count**, as opposed to asserting it for every operator with two fixed points.

**The arithmetic and the axes, §§1–2.** The two test cells at x = a coincide. The first pair of calculations in (4) uses c and c after G. Replacing c by c after J uses the order J after G in the fourth test. No commutation was assumed. In the forest model the use of [Cross readings (1)](../notes/cross-readings.md#3-a-theorem-about-open-equations) requires the axes *openly*, including the inactive branches at their own centre. The use of (5) is at a whole depth d. There is no claim that the reading D is a λ-program. In checking (6) I kept both possible values of the indicator for J a = b and checked that the conclusion does not assume such a choice actually occurs. In (8) the recurrence gives a positive, unbounded integer coefficient at b for v and for u at all large depths. A periodic H-input would have bounded coefficients by cancellation around its cycle. No new fixed point is counted there.

**Replay, §§3–4.** After a substitution a copied node must be present at its old position **and** pass the gate at the variable that received it. The copy inherits a wrapper at that variable only at its root. On an early implementation the weight of the variable reached every node in the copy. Swapping the two components of a pair revealed the failure. The corrected projection is checked on single columns at every endpoint, and by comparing whole terms with multiple nonzero weights. A root of the body that is itself the substituted variable receives both additions. Erasing a subtree at an omitted redex skips the entire step. A kept operator application needing the binder cannot omit it.

The maximal Horn cut need not admit *one* filling giving back the original answer. The diagonal classifier example has infinite fixed count. Positive integer weights recover the original answer at I. For the word argument, the τ calculation first runs at an independent variable z. This forces the final τ symbols outside the whole substituted payload. Merely counting symbols in a reduct of a binder would not suffice. The two histories at Ω allow independent replacement only at disjoint or coincident copies. The conclusion is about local word equations. It does not turn a comparison of arbitrary endpoints into those equations.

The untagged self-application at Ω gives only the zero vector for this replay, even though the fixed count is infinite. All 29 sites are forced to zero by successively removing columns forced by rows of one sign. Adding a final tag to the repeated call permits a weight at that tag, with injectivity as in §8.5. The separate [open-template draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d3a92f6ff33b62049f22f7e736971c20179660a0/notes/open-min-dec20.md) minimizes over different objects. Its free leaves can be split using open equations. No such splitting of a shortest **closed** spelling is assumed here.

**Test rules, §§5–6.** The extra rules are alternatives. Combining the two readers at E would already permit different readings. The proof uses a shortcut consuming one operand in the *parallel* relation to close the peak with β. It uses only finite paths of the chosen ordinary relation. In the state case the control with a faulty second payload is not in general x-headed. The blocked-call grammar must include fully supplied occurrences of this control. For the loop display a preliminary λ prefix may remain from a turn. Those binders already have operands. Reading their pending substitutions and appending the held extra slots is necessary to recover the correct length. The proof allows changes under those pending binders. With zero emission, equality of two different shifts need not synchronize them. The nonemitting swap also disproves an unrestricted perpendicularity principle for equality of two expressions.

**Canonical choices, §7.** Check that each stage really costs one round, including under binders and after insertion into an exterior expression. The argument counts only the L successive applications of one designated call. Arbitrarily many other redexes may be contracted in the same round. The last contraction creates the next use. A proper overlap of the two tracked calls occurs in data, never at a shorter control prefix. An equality used for the budget must be fixed independently of m. The cost from Fᵖ(Tₘ(K X) F) to the required point grows no faster than 2 + q(p+m)/d in the charged direction. This is why the strict inequality q < Ld occurs. An initial attempt using K X directly would have required it to agree with a deep unfolding at a **free operator**. The assumption is only at the one closed F. The length test uses the relaxed grammar during the change of data and restores a literal display by finishing the frames and taking one further turn. The protected label argument is needed only for the exact W test. In particular this is no general recognition of equality. For C022 the result concerns all the indicated observations. It does not assert that a family using a literal code for F is canonical.

## Local tests

Use Python 3.12.5, one process at a time, in the root of the branch. No random seeds, extra packages, stored census outputs or network access are used by these tests.

```sh
export PYTHONHASHSEED=0
for test in check charges words readers loops delays one_history replay
do
  python3.12 -B "experiments/universal-dec20/$test.py" || exit 1
done
```

| File | What ran and what it checked |
| --- | --- |
| [check.py](../experiments/universal-dec20/check.py) | All 4,096 subsets of the twelve formal parity rows. Exactly one inconsistent sum. Direct expansions of 108 formal scores. |
| [replay.py](../experiments/universal-dec20/replay.py) | 2,224,216 masks over ten examples, combining unrestricted cuts and cuts only at subterms larger than two nodes. Direct replay without origins gave the predicted least retained set in each case. |
| [charges.py](../experiments/universal-dec20/charges.py) | 29,728 multisets of one to three placements. Single-column projection on each arm and a targeted four-placement cancellation on the swap. |
| [words.py](../experiments/universal-dec20/words.py) | Marked syntax through size 8 in the script's grammar, 12,287 terms and 20,069 parallel branches. Eight wrappers, 585 words through length three, 4,660 pairs sharing a result of seven developments. In the separate change-of-parameter test 224 successes gave 1,243 comparisons. **576 bounded misses are UNKNOWN** at the head budget of 100. |
| [readers.py](../experiments/universal-dec20/readers.py) | 630 triangle tests and 2,358 branches. At most eight steps to a mask, on 207, 207 and 12,157 masks in the three modes. A larger uncapped nested product was interrupted for memory, hence UNKNOWN. The rerun bounds the cache and the nested payloads. |
| [loops.py](../experiments/universal-dec20/loops.py) | Nine cases through depth six, 3,501 terms counted within cases, 1,218 central steps and 8,672 others. 28,988 masks on the small controls, 28,258 free heads and 730 displays. |
| [delays.py](../experiments/universal-dec20/delays.py) | L from 2 through 6 for the pending calls. 2,160 calls and 17,765 parallel successors. Separate head, nesting and truncation checks through 450 stages in total. |
| [one_history.py](../experiments/universal-dec20/one_history.py) | 801 diagrams with 17 empty lists, 68 coincident, 1,436 strictly internal and 592 unchanged sites. 801 exterior marks. 12,825 contractions also checked by [fresh named substitution](../experiments/fixed-descent/control.py). 203 listed triples. An initial guard rejected valid deeply bound variables and was replaced by a lexical scope check. |

These are bounded positive checks, comparisons and controls. The programs do not decide β-conversion. A failed bounded search would be UNKNOWN.

## Targeted Lean questions

Temporary files outside the repository imported only Std. The tests used Lean 4.33.1 with one thread, no builds. These are reports of auxiliary checks. The temporary files are not formal dependencies.

1. Does the abstract integer test at the three cells imply the claimed formula for arbitrary m? Yes. `CensusReturn.localTest` used propext and Quot.sound. `CensusReturn.obstruction` additionally used Classical.choice. I first needed to distribute the products over subtraction for linear arithmetic. Source SHA-256 `b22c167488c86b736867ccf2b8bada3b8c33af7e609c6224e4fcdc321826d04d`.
2. Given the exact two readings, fiber condition on the hit, clean alternative and absence of a decoder, do the two arms give the forbidden pair even when no sites survive? Yes. For arbitrary types, `OneHistory.fill` and `OneHistory.both` used propext. `OneHistory.prevent` used no axioms. Source SHA-256 `71b69b58f909eddc59e02af255434b8bf0850285ec74019b12342a1c9ce1ceb3`.

In particular neither file verifies the general β arguments, the self-referential searches, the uniform tests or the finite-count question. No repository Lean build or audit was run.

## Source checksums

SHA-256 values below refer to the tested scripts and the external named-substitution control.

```text
c1ca3fbfb8ad88c038d6dbc46d46e4393e16a7be11fe07a33199104ba01363c8  experiments/universal-dec20/charges.py
fcee1c9545eabf048cb0351726d53a3d3104139ea74b52f31d6c849f796bf417  experiments/universal-dec20/check.py
10d070beed1f9dd5bdc9d2a03d2049ed0dcd73c08820b875ed57a3293905d4ca  experiments/universal-dec20/delays.py
8f4061e413dd2b67e22ec707c98417af0feefd1058d0a3f7544f27d0e43a9301  experiments/universal-dec20/loops.py
04db5e233d144b40b5a6d12a4b26fa1c0014f17180ac9819efcf763ca94e06b6  experiments/universal-dec20/one_history.py
4148584e5327746ffa552ec7e73cf70b8929155b13b36cfdd874aaae95030623  experiments/universal-dec20/readers.py
6c05db6332da5c5f8f1c26477ea2774ac10bedc5fead247f86716ba9c5e8fad4  experiments/universal-dec20/replay.py
ecdfcd15a4e2199b26874d815a103b8bfffb00bdd4fc770975f04992d27a7bf2  experiments/universal-dec20/words.py
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
```
