# Review of observations through two lists

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7793487360) · [Proof](../notes/delayed-observations.md) · base `137e2589fdb7a6b6971ee26bf86b11a0d8e06df6`

**Result.** In the stopped case, equations among a prescribed finite set of fixed classes cannot identify sufficiently delayed probes with normal tags. The hypothetical separated candidate admits exactly the stated partial tables of fixed answers. Even without separation the operator admits a directly indecomposable cancelling extension with infinitely many additional fixed classes. All results about reductions are ordinary proofs. No original β return has been found in those new classes. [TLCA 25](../research/problem.md) remains open.

## Falsification and review

* Encoding a fixed input as a tag really can carry an identification to a new delayed class. Those tags contain nonnormal fixed terms, so the clean presentation argument for normal tags does not apply to them. The test also keeps the finite source tuple fixed when increasing the delay.
* Independent readers checked the applied bodies in §3. Ignoring the first operand of the wrapper would be unsound. Restoring it uses an open reduction on a fresh name, via the guard headed by t. The result applies under all the pending binders. Outer marks can hide inner ones, including in operands copied to other positions.
* Two paths to different variables need only agree **up to β** at each common child. Counting open unprinted classes avoids assuming the reductions align literally. Changed local names are kept free for this comparison. Separate checks of the C012 axes and the converse found no reason for the mixed value to be fixed. This excludes the proposed inference from finite count to closure of those axes, conditional on separation here.
* For cancellation the original wrapper test gave only agreement on pairs at the second list. A reader proposed applying to I first and scoring whole fields. This lets the old field depend on the substituted wrapper. Two checks of the proof verified the normal generator comparison, the independence of the thread copies modulo R and the necessary premise on generating equations. In particular when just one history shift is imposed we take the **least cancelling** extension, using all translates. We have no proof that a single shift in the ordinary generated theory implies the next shift.
* Further reviews checked the cutoff on actual texts and the sign of the time record in §7. On a miss we can unfold one more level while increasing both time and display length by one. At a capture the new child is one step later than the replacement, cancelling exactly one more step in the length. A finite weak-head view cannot inspect the operands of a divergent body.
* [Local erasure §6](../notes/local-erasure.md#6-simultaneous-changes-to-tagged-calls) previously gave a cancellation theorem for a different set of generators. [Complete orbits §1](../notes/complete-orbits.md#1-extending-an-action-on-names) gives independent histories on names. Here the specific literal programs allow tracking arbitrary contexts all the way to the exact induced equivalence on their positions.

## Executable checks

From the repository root with Python 3.12.4, and then from `formal/` with Lean 4.33.1 and one thread, run

```sh
python3.12 experiments/delayed-observations/trace.py | diff - results/delayed-observations/check.json
cd formal
python3.12 ../experiments/delayed-observations/trace.py --stdin | lake env lean --stdin
```

The [control](../experiments/delayed-observations/trace.py) has no random seed. On 12 misses and 12 hits it checks 1,740 literal β contractions against both named and de Bruijn substitution. It supplies the Boolean result, with two copies of the next call under existing redexes on a miss. It tests the decoder, numeral update and cutoff syntax, omitting implementation of the universal search and list programs. On partial tables of arities 0 through 3, explicit choices of one path per successful answer agree with the subset test in all 6,654 cases. The counts of total tables are 2, 3, 4, 5. These controls do not decide λ-definability.

**Lean question.** Does the elementary alternative at one lifted display imply the exact identification test, even through arbitrary chains and with shifts in either direction? The stdin proof of `HistoryCheck.exactOnNames` uses the repository terms, β and substitution in a one-hole context. It assumes a position naming, invariant equivalence and observation relation with the base, time, β and one-replacement properties. For this interface allow a terminal at a negative time too. Expand it to the corresponding number of F layers ending at zero before applying §3, adding those layers to the count of extra waves. Negative terminals are also allowed as the restored child. The proof checks both directions including the index arithmetic under those assumptions, using propext and Quot.sound. The λ-calculus lifting and cancellation arguments are outside this kernel check.

**Resume.** For a further test in pure β, determine whether an arbitrary closed operator fixing two different positions of these very histories must fix an infinite family. A capture from one history to itself has to occur at the first layer by the time calculation. To get equality of the whole output this needs an independent second-field argument, including arbitrary operands of the wrapper.
