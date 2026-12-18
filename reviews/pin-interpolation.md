# Review of simultaneous interpolation

18 December 2026 · [Proof](../notes/pin-interpolation.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7851688359) · [Replay](../experiments/pin-interpolation/replay.py)

Base d287c490f280abbb401c295caeb6558e4224d47c on `codex/tlca-25-20261214`. This is a local research checkpoint. The exact fixed-point count applies to §6's implementations. The general problem remains open.

## Attempts to break the proof

* The original two tests from [Diagonal chains](../notes/diagonal-chains.md) cannot use incompatible assignments on disjoint sets of positions if the remaining arguments are arbitrary. The three intersecting pairs on three positions test the stronger common-position condition. The extra conditional row permits these pairs. Every choice of two rows of different colours still puts incompatible labels in a shared mandatory field. This is why an arbitrary third operand does not spoil separation.
* An independent check of §§2–4 tested an unfinished supply, a wildcard containing the very labels being defined, a blank before a hit and an infinite succession of unlabelled tests. It found no failure. In particular compactness or a limit in an outcome model would not justify the reverse implication in (3). The actual smaller join to a label in the last slot does so. In §4 the edited wildcard generally changes the printed B. Use one more front to isolate this payload and compare both resulting child stages with a common answer.
* A separate check of §§5–6 followed nested marks. A right mark strictly containing a left one can have its original tag destroyed. Only the form with the same Q and arbitrary new tags is needed. Moreover the exponent must cover generations on the path **after** the first cut. For each input in D₁ at this step we need a predecessor at one sufficiently large finite depth.
* At a mixed application stop the final argument of the open body of P is x x, with a bound occurrence that cannot disappear. The tuple's final argument is closed. In the example m=1 I initially called the named fixed points labels. The reviewer caught that the outputs are **one-entry tuples** of labels. This changes the names and no count.
* An additional independent check of direct use of the search passed, with a request to spell out the literal call shape. Bare conversion from some other implementation to the search does not preserve a particular common reduct. We establish the injection for one literal implementation, and β-equivalent operators then have the same fixed classes.
* The first direct-search replay accidentally reused the half's recursion name as a tag binder. The exact endpoint assertion failed. Fresh tag binders fixed this error in the test and are explicit in the proof. The previous table and front/back controls still pass.

The closest internal comparison is [Selector feedback](../notes/selector-feedback.md), which uses strict gates. It has no row permitting an arbitrary operand on one side. [Fixed descent](../notes/fixed-descent.md) gives the two changes with a more restrictive test on the surviving calls. The arbitrary-tag overlap, second depth condition, and strict treatment of the later searches are used here. A search on Intrigila, closed fixed counts, Plotkin terms and parallel conditionals located the [published normal-point result](https://doi.org/10.1017/S0960129500003091) and [work on other theories](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/lambda-theories-allowing-terms-with-a-finite-number-of-fixed-points/A0A2C202F8EB9D6AD67C7A97FB30AE9E). We rely on neither for the new count. No priority claim.

## Checks

From the repository root, Python 3.12.4 and Lean 4.33.1, one thread. No new Lean source files.

    python3.12 -B experiments/pin-interpolation/replay.py
    cd formal
    python3.12 -B ../experiments/pin-interpolation/replay.py --stdin | LEAN_NUM_THREADS=1 lake env lean --stdin

The Python replay printed

    tables, orders, queries including tail choices 773 10931 236239
    distinct small functions, pairs, unresolved 91 8281 8205
    nonempty families, consistent 32767 1375
    normal generators, exact front and back joins 8 4
    weak head steps to the literal tuple 21
    search calls with input unchanged through every supply 2

The direct matcher tests all sets of up to four different rows on two positions and two labels. On consistent tables check every order with intervening blanks, all partial queries, all tail labels or no label on a hit, and no label at the finite cutoff on a miss. The last choice is a finite control only. For pairs of tables take functions realized with at most two rows. Compare iteration from below against all partial starting tuples. For the support test use four positions and two labels. The literal test uses a sample joint choice at each of four states, including a guarded divergent wildcard, and the [changing arguments](../experiments/changing-arguments/trace.py) substitution checkers. It does not simulate the unbounded enumerator.

Lean passes for three questions on the logical steps, without any added axioms. Can a determined label pass earlier agreeing or definitely mismatched tests? `earlier` uses propext. At one stage without a hit must a labelled result come from the tail? `required` uses no axioms. If such comparisons always give smaller endpoints at the next stage, can any have occurred? `noLabel` uses no axioms. These probes assume the relevant branch semantics or descent hypothesis. They do not certify the λ-calculus arguments.

**Next test.** Can actual finite exhaustion supply an observation with two distinct protected answers? At a single canonical call, (5) would already force the same protected answer at every fixed input. Thus a route based only on implementing ordinary tables of protected labels has to overcome a restriction on **obtaining** label-valued responses from the proposed fixed classes.
