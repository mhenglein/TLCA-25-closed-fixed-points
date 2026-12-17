# Review of synchronization and marked reducts

17 December 2026 · [Proofs and limitations](../notes/synchronous-phase.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7822911710) · codex/tlca-25-20261214 from 90e64afda91e1533a3a153bce13f3c5b1223767a. Exact revision and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Adversarial checks

* The initial argument used two different printed releases in the [fixed-proof list](../notes/moving-phase.md#1-two-schedules). In fact even one repeatable print of a tagged call carrying both colours suffices. Selectively advance different colours in its two occurrences. Independent review suggested the stronger simultaneous test of every positive power. The argument in §§1–3 needs no assumption on the prints. It forces the separated slots from two different colours in the same fixed class using the large delay on one side alone.
* The older [later-link obstruction](../notes/ordered-links.md#3-a-restriction-on-an-arbitrary-finite-count) concerns addresses that can read an old input. [Join cost](../notes/join-cost.md#5-a-fixed-target-iteration-and-a-limit-of-the-test) gives high prices on new representatives. Here both prices grow together **below every spelling** of one class. No positive asymptotic rate follows from this estimate since the spelling can depend on the bound.
* Independent checks of the observation extension flagged two possible losses. Charge the L side of the second open join too, included as c, and advance to an arbitrary spelling by joining with both zero marks open. With concrete zeros one must follow the varying advances of the marked copies in the two rectangles. The note does this by parallel steps on indexed constants. Only tracked copies are assigned to particular slots. A further independent read found no gap in §§1–3.
* E must preserve need on arbitrary inputs for the given proof. Merely needing z in E[z] fails. Take E[z] = z (λx y.y). This projection erases the old operand of L(M) when supplied for the wrapper head. For F[z] = L(E[z]) the open square reduces to a closed literal S, the only fixed class of F. For every reduct R of S, F²[R] reduces to S and hence to R. This violates (1).
* Separate checks of §§4–5 covered staggered development offsets, the old crossings at the minimizing certificate, the order of the two compulsory prefixes and guard removal, and the sum estimate. Both independent cheap comparisons can have different endpoints. Treating two charges as one was the proposed shortcut. The lower bound in §5 is conditional on an actual collapse and does not exclude it.

## Checks

```sh
python3.12 experiments/synchronous-phase/trace.py | diff - results/synchronous-phase/check.json
cd formal
python3.12 ../experiments/synchronous-phase/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/synchronous-phase/trace.py) 3326fd7f667cb6c576207389a724038b091d2905498ae3da4f99092a51d803e7
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/synchronous-phase/check.json) 3aafb821e51d47bacb4792b8992e8fb7d9f73b12fa6b01b7486d0ffe2c0ba9e1

Python 3.12.4 PASS. Capture-rejecting substitution on closed examples. The script enumerates the next-round possibilities from both markers at depths 0 through 23, and the compulsory starts of 32 calls through h=16. It checks literal unfolding and the erasing projection on a list with constant prints and bare payload. This tests the guard mechanism, without implementing the installed dispatcher or its charges. It also verifies 343 combinations of n and both offsets through six against breadth-first search in the register example. No random choices.

Lean 4.33.1 stdin PASS with one thread. Does reaching a comparison with a complete development at known prices impose the bound (3) even when the template uses its input actively? Sync.synchronize proves it for functions preserving one parallel step. The only reported axioms are propext and Quot.sound. The two-mark proof, arbitrary-power conclusions, literal examples and collapse bounds are ordinary arguments. The fixed count for the square is open.
