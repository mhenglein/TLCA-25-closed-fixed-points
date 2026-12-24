# Review of the changing-argument cost test

17 December 2026 · [Proof](../notes/active-arguments.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7818512515) · branch `codex/tlca25-captured-arguments-20261217`, base b93cc680, after [e9b11900](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e9b119009a47667e8db1a6ab8aed27f67064fae3).

## Attempts to break the proof

1. **A lambda in a dead slot really can fire.** A reviewer gave the instance λu.Ω ((λq.x) (x I)) with the argument A=λu.Ω A up to β. The sole live x is never applied. The other x can supply a lambda to the I application. Projecting a parallel step through *all* fillings fails. The new proof drops dead occurrences before charging. The `Clean` predicate in the [Lean experiment](../experiments/captured-arguments/active_lean.py) is required only on that pruned input to one round. It need not be preserved by that round.
2. **Liveness after a copy.** An entire labelled group could be needed without any one position being needed if individual erasures could not be combined. For variable occurrences the erasures lift to joint naming, then ordinary confluence gives joint erasure. A surviving position is always tested with a private name. A second check of the argument noted that after pruning, bounded depth of a dead occurrence will not give the required bound on a *live* occurrence. We now use the latter in this extension. The earlier [zero-valued result](../notes/finite-sites.md) still allows dead sites.
3. **Two kinds of erasure.** The [joint lemma](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819017656) in §6 permits different arbitrary original fillings at disjoint cuts. It does not permit projecting indefinitely through all new applications at once. The [alternating example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819050373) rules out that inference from individual tests. Section 2 uses a separate open record for each colour. An absorbed application is allowed to change only where its free head is erasable, so it cannot supply one of the positions counted.
4. **A gap that changes as other copies are lost.** To exclude actual coincidence after a further reduction, examine each surviving outer copy separately. A position needed locally in a filling stays needed inside a live outer site by the marked step argument, even when opening that position changes the filling. If the relevant alternative for the outer mark uses a zero, opening a part cannot create a binder reduct. Thus global pruning cannot drop a locally needed descendant in that copy. This argument rules out subsequent equal addresses. It does not assert that a forbidden gap to one of several descendants of the same original is always preserved backwards.
5. **Only one direction is paid.** The example (λx.λu.x) A reduces to λu.A, but need not reduce to A, even when A = λu.A. The review correctly rules out inferring an ordinary path to A by stripping the binder. This is why the new price is defined on shifted *spellings*. Adding and deleting vacuous prefixes are operations in that definition, subject to equality of classes, never appeals to reverse reduction. The witness of its minimum is an actual reduct of Rᵢ. One can always push a bounded number of rounds through an uncharged continuation on the same arm. This is the point of the rectangle in §3.
6. **A pending mark below another one.** Being unable to exclude proper *function* subterms would invalidate the previous proof. Before the release every proper part of the guarded driver normalizes, which excludes the nonnormalizable observed class. Applied prefixes of an observation are a separate matter. The [first version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7818849472) mentioned just the stack for the child. We need the [two-end condition](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7818867711) in the zero alternative. One end blocks a pending minimizing term and the other blocks a pending new mark containing an old one. An unused lambda prefix changes neither observation.
7. **Are the arguments really active?** For the introductory operator, supplying S to an actual fixed function makes the selector K. The result follows directly from the fixed equation, without normalizing the other field. The x I in the calculation with K is an erased application. A separate two-row instance is F z = λs.s (R(z S)) (R(z K)), with R,K,S as in the introduction. Applying z to K and S gives the successive observations. In either row E(x)=R(x), so both have a live x at depth one while the only shorter prefix, A, has an abstraction reduct. In both examples every class occurs at only finitely many delays.
8. **No uniform prices assumed.** If there is an infinite path, all witnesses in the mean statement are selected before varying k. Changing the witnesses with k and then taking means would not give that conclusion. Finiteness of mᵢ here is a mathematical hypothesis and not a procedure for recognizing a maximal family.

## Computational evidence

Run from the root.

```sh
set -e -o pipefail
python3.12 -B experiments/captured-arguments/active_check.py | diff -u results/captured-arguments/active.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch.OpenLabels.Fill FrontierResearch.Directed.Delay
python3.12 -B ../experiments/captured-arguments/active_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [finite test](../experiments/captured-arguments/active_check.py) uses Python 3.12.5 with the previous [nameless syntax](../experiments/captured-arguments/background_check.py) and [parallel evaluator](../experiments/captured-arguments/sites_check.py). No randomness. In the reachability tests the 2,000-state limit aborts a nonexhausted graph. Live occurrences are computed by renaming individual free leaves and exhausting the finite graph, independently of the projected parallel step. An early test reused a private name already present elsewhere. It incorrectly made a dead residual live. The repaired test relabels all unrelated positions before assigning fresh names to the descendants.

The [data](../results/captured-arguments/active.json) include 51 states from twelve starting expressions, 75 live and 45 dead positions and 94 live descendants in the single-step test. Six closed test fillings, including functions and Ω, give 306 comparisons of sets of one-round results. Each agrees after pruning. There are 130 disagreements if all slots are treated as protected instead. Each trial filling is normal or has only a stuttering parallel step. This finite part does not test different simultaneous developments of a nontrivially reducing filling. The Lean substitution test is unrestricted in that respect.

On 370 assignments to 13 patterns, including 18 that use a binder in scope, 201 allow joint erasure and 122 allow some but not all individual erasures. The alternating control takes ten iterations in each of three settings. Delays 0,1,5,17 with five stacks and prefix lengths 0,1,4 give 525 forced-step checks. In addition 227 proper spine prefixes were checked for a literal normal form within k+5 steps. The example checks use the explicit finite head paths, with a small pair as a control for the selector. No exhaustive test of fixed classes is claimed.

## Lean scope

With Lean 4.33.1, `Active.project`, `finish` and `cleanCharge` test the actual parallel substitution rule for lambda-valued fillings on a clean source. Finishing a filling can require several more steps. `rounds` pushes the remaining budget through that continuation. The `Row` statements assume a family of prices with the one-round property and a price-zero seed β-equal to the given old term. The extra `Blocked` hypothesis is precisely that any priced meeting costs at least the delay and has an appropriately cheaper next-row representative with a bounded directed comparison. The conditional consequences use the actual directed β comparison, including a free second arm. The `Charges` results test a forced step below an arbitrary number of unused binders and with an arbitrary list of closed normal operands.

Of twelve printed dependency checks, `activeBinder` and `Charges.args` use propext. `Row.edge`, `Row.chain` and `Row.cycle` use propext, Classical.choice and Quot.sound. The other seven use propext and Quot.sound. The alignment of the live openings, pruning, the application of the shifted budgets, the discharge of `Blocked` and the resulting infinitude claim remain ordinary proofs. No library or publication changes.

SHA-256 hashes follow.

```text
ad63606c398ec5f867779e039d76e7d92ce70d472ca27c7194c7aa7de7f1020c  active_check.py
d948e0df748a24274b4c202d301e9b07fea3a221ab976e5124f99e817c81e934  active_lean.py
956c3d645d33110bb5910789fb67d8381e406538ebabaf863cb4318ae1ee0a54  active.json
```
