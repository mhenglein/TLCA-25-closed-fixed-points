# Review of the late split and the full count

17 December 2026 · [Proof](../notes/first-split.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7819307568) · codex/tlca-25-20261214 from 1b0ec8e5c98e21453b60eb0d8f5b7b4de1f7e55d. Release and clean verification on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Adversarial checks and changes

* The initial attempt to force an early split charged both arms of a fixedness comparison. An independent counterexample used a register with one seed, allowing the proof to move the stream before choosing the stored value. Another check found the one-round shift of the actual sequence of contexts. An incomplete first context is necessary to obtain the stated price. Completing the front for the walk is a distinct step. The experiment tests just this transition independently of any self-reference.
* The first seed could not be decoded eagerly to its entire large payload without knowing the very number being computed. Emitting the guarded reader first and leaving the pairing operations unguarded resolves this. A further check located the need to bound the time of the auxiliary proofs separately. An additional seed one layer shorter supplies them by the link at 1 without any reader calculation. This uses two explicit exceptions to the proposed negative test. The result concerns the total schedule of Nested cuts. It does not refute a bound which assumes the proof of approval at **each** earlier instruction, or one which needs semantic totality even to halt.
* Independent checks covered the finite comparisons, including the U arm used to calculate M, the possible Q stops, and strictness of the threshold comparison. The number 2k is an upper bound on the first seed's minimum. It need not be the minimum when W is present. Use 1+ρ as the alternative there and on the other seed.
* For the count the prefix must be tracked under the waiting binders. The unbounded case in the normalization proof cannot be dismissed merely by counting redexes in a term. Use a truncation with a free variable and the persistent old path. The blocked case allows a partial generation in addition to three completed ones. Independent review checked the delay and proposed allowing arbitrary tags. With the new Q′ the head reduction gives the literal field before stopping at a binder. This removes any need to identify tags by their normal forms. In particular a divergent tag is carried as an operand into the recursive call.
* A final independent read of §§6–7 checked the second bound of (6) and the exact first-binder argument. The N+6 in that test gives one more choice than the maximal N+5 loss. A minimum raw display exists whenever the tag represents S. It is not necessary to assume any bound on proving the input fixed.

## Reproduction

Use Python 3.12 and one Lean thread in the pinned environment.

```sh
python3.12 experiments/first-split/trace.py | diff - results/first-split/check.json
cd formal
python3.12 ../experiments/first-split/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/first-split/trace.py) 05915e0099349f52bf0f576641a6d063f56fd460b811e4c0478b590a2ece6cc5
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Results](../results/first-split/check.json) 993e18c2ee4f062250502a0e1ca75d72a5be2ec08dfe15d3f48bd3c89d33403c

Python 3.12.4 PASS. The six closed controls use a normal six-argument front and fixed finite readers. The register uses a simpler terminal and there is a dummy back. The script records redex positions directly on B[W] and W, then checks the terms after simultaneous contraction by comparison with separately assembled endpoints. Early versions missed the step at the final guarded binder and tried to move a whole subterm across work in its own child. Now only redex positions are recorded and nested ones act inside first. Separate tests compare both orders of evaluation of the guarded reader on a unary cell layer and check the shifted entries in z and W₂. The arithmetic runs 1,944 cases with M supplied, including both extremal values of ρ permitted by the assumed threshold estimate. For n=4,7,12 the actual delayed head paths use a divergent tag. The finite state test explores 118,048 combinations of first obstructed spine positions and root boxes. These controls do not implement the self-referential program or decide conversion.

Lean 4.33.1 stdin PASS. Can one shift every context with the stream in one parallel round? Spread.slide and Spread.price give the actual parallel reduction and directed comparison given the two endpoint paths. How much of a tagged recursive call can n parallel rounds force us to open? Slow.overtake allows an arbitrary closed tag, an arbitrary normal code and any n rounds, and continues the result to that code applied to I and the new call at a reduct of the tag. The initial proof attempt needed a substitution lemma commuting a lifted substitution with renaming. The final three axiom checks report propext and Quot.sound. The full-count proof and the negative certificate are ordinary arguments.
