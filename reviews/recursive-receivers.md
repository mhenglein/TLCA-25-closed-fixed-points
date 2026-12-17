# Review of recursion in the receiver

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7796597244) · [Note](../notes/recursive-receivers.md) · base `069296318f82d8a43ce15bb18fbbe87e0e0b05f7`

## Tests of the argument

* First try taking two different observations of solutions of X = J(p) X. This fails completely as a separator. The closed W implements an injective encoding on **all** terms into that equation. Even changing the state arbitrarily each time cannot give finite counts for the stated systems. Independent review checked that a later packet need only have the specified second projection. Its other contents are unrestricted.
* Comparing a uniform receiver in two stages does not by itself handle an input that changes just one occurrence. The stronger §1 statement follows any one occurrence. The unfinished stops need both comparisons under the remaining binders and separate comparisons of the actual arguments. An independent proof checked these cases with fresh variables and the neutral tail. No comparable claim is made for a zero in an arbitrary field operand.
* For §4 a root-active mark covering an active letter must cover just that letter or a whole stage. In lifting the conclusion to F it matters that a higher level can be the starting level of the extracted stage. Finishing the prints may use confluence, since equality of a program output with a prescribed endpoint does not require reduction to that literal endpoint.
* The argument for the guarded hit must first restore the receivers. Expanding too early would give arbitrary applications in place of the standard classifier. Independent review checked §§4–7 including all tails in the joint theory. In the unguarded case the conclusion about a decoder requires a single finite exponent. Take a common multiple only on a **finite** collection.
* In §8 the last operand of a masked call can be a zero. Its apparent opponent at an exposed stage can also have changed. A proof by the last operand alone would fail. A second risk is to advance the **uncharged** member of a directed comparison for free. The chosen proof instead follows a finite deterministic prefix through each parallel round and waits for the same arity-five event on the common endpoint. Independent checking supplied this simplification. Only when the charged call has not begun at all do we need to distinguish a pending stop, using the two binders of Δ.
* Independently tracking the head demands in (5) confirms that the second v and the last q of the forwarded Δ can require another iteration. The changed packet can mention freshly opened variables. The price argument therefore quantifies over open packets, two independent programs and changed code reducts. It recovers the program **before** imposing the literal update rule on the packets. Suppressing that distinction would amount to assuming that the masked argument had already been restored.

## Reproduction

Use Python 3.12.4 and the pinned Lean 4.33.1 with one thread. From the repository root run

```sh
python3.12 experiments/recursive-receivers/trace.py | diff - results/recursive-receivers/check.json
cd formal
python3.12 ../experiments/recursive-receivers/trace.py --stdin | lake env lean --stdin
```

The [driver](../experiments/recursive-receivers/trace.py) uses the generators and independent substitution checkers from [Open payloads](../experiments/open-payloads/trace.py). It tests both formats, a raw redex and a divergent raw packet with I or Ω as payload. It checks the exposure and fixed equation for the unchanged update and the copied packet under the changed update λh.h i w r. The latter test does not assume a fixed point. These give 16 instances.

With the raw redex I K and payload I the driver separately tests every single contraction at each of the five front stops for both updates. It compares the actual next copied front with the set computed by developing all possible subsets of the redexes of the original copied front. The first replay incorrectly assumed that simply exhausting the remaining binders always reached arity five. Eight paths had already fired the next block's first redex under those binders. Continuing the trace through those four extra steps repairs the test. All 294 contractions agree with the price prediction. The [output](../results/recursive-receivers/check.json) counts 1,096 individual contractions including preparation, head steps and budget checks, with agreement between de Bruijn and fresh-name substitution. These are finite checks.

**Lean question.** Does passage through the deterministic prefix preserve the exact comparison bound even when both prefix lengths can change? `Receivers.across` checks the commutation on actual terms. `Receivers.project` checks the comparison rule for any display relation that transports one parallel step to another display after some weak head steps, moving the reading by one parallel round, and reads the same value at comparable displays. Its conclusion is [Compare](../formal/FrontierResearch/Directed/Budget.lean) at the **original budget**. Lean reports only `propext` and `Quot.sound`. The front instance of the hypotheses, induction (6), syntactic forcing and all count conclusions are ordinary arguments.

SHA-256 of the driver is `88d99449bee15e7dc0aede6f1e45d2f585a4b5e0f8046692401ee072d914c439`. Output SHA-256 is `0e9f1aa87d29a8774ab7bd4d4178d9cb7a5a068dbb65dac89b349d7db089523f`.

**Next test.** Can a head computation without any prescribed list presentation yield a comparison between two inequivalent fixed inputs through data carried at late events? The unrestricted spectrum is open.
