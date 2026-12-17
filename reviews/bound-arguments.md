# Review of fixed points carrying their arguments

17 December 2026 · [Proof](../notes/bound-arguments.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820215711) · codex/tlca-25-20261214 from b35dba8ca0d7f0b6835e3cfe7da9248940d88311. See [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) for the exact checked revision and release.

## Proof checks

* Independent analysis found the rotation and the one-input lemma. Open agreement of all raw prints with S is essential to the cancellation. The proof uses the old fields on both sides. If they disagree on the slot, both old payloads agree with S at their respective states. Even an input-dependent selector must then agree globally with the selected fixed solution if it agrees on just one input.
* An independent attempt to break the reflection found a necessary convention. Copies of a state reduce independently. Literal survival of every copy of a(I I) is false. With free head a, replacing the whole residual by a fresh variable works. Marks cannot enter the closed part of a terminal. The r=0 exception in the test matters. For a general context λs.X(s) s and the specified closed tag Ω there is a depth-zero hit after applying the context to Ω. On a free variable its initial tag is that variable and all later stops after the first dummy have too few operands. The context itself is not assumed fixed. This tests only the danger of reversing substitution without its hypothesis.
* Independent review checked the signed inequality, chains of charges, collision and distinctness proofs, including divergent tags. Originally n was at least four. The argument only requires two decoding rounds for one charge and the largest later arity after supply is four. We checked the boundary n=2 and reduced the assumption.
* The controller was an independent falsification of the proposed agreement of paths. Storing terms already applied at the old state would require predicting the names. Storing functions instead passes the future argument directly to each selected entry. The seed programs emit syntax before the reader computes k. They use exceptions to the filter. A final review of §4 corrected the cost to a minimum for fixed h, since one can continue opening P through old choices. Even the full count in this case does not exclude a finite count in the general construction.

## Reproduction

Use one Lean thread in the pinned environment.

```sh
python3.12 experiments/bound-arguments/trace.py | diff - results/bound-arguments/check.json
cd formal
python3.12 ../experiments/bound-arguments/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/bound-arguments/trace.py) b55c153f6954b077f5d2e6ad479a28ce73d638ff0f1592c840ad63561fa036ff
* [Stream routines](../experiments/first-split/trace.py) 05915e0099349f52bf0f576641a6d063f56fd460b811e4c0478b590a2ece6cc5
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Results](../results/bound-arguments/check.json) 534ec869a1f1495e531e82059cf1560d188c6d86829f1a94967c4808c758ad6b

Python 3.12.4 PASS. Four finite cases check a seven-argument front, ten spliced layers, the register advance and both slides on actual redex positions in the nested terms. These tests use fixed projection counts, a simpler recursive terminal, a dummy back and a protected finite front. They include small k where the minimum formula under the large-k hypothesis is not asserted. The script reads 9,408 state positions under fresh names using a variable, I I and Ω as starting states. It tests the delayed driver at four delays and the signed comparison on 16,978 boundary cases. This does not check the universal compiler, the self-reference, or exhaust all reductions.

Lean 4.33.1 stdin PASS. Can we reflect the given number of parallel rounds across independent reductions in the arguments of a fresh head? State.Mark relates a variable a to a box a u with u arbitrary, allows unchanged variables, and descends below applications and binders. State.inst checks simultaneous substitution keeping the distinguished variable rigid. State.reflectAll gives a path with the same number of rounds and endpoints related by Mark. This uses the head itself as the replacement variable. It reports no axioms. Identifying the closed terminal and field skeleton in that relation and the full count argument are ordinary proofs.
