# Review of input erasure along finite prefixes

17 December 2026 · [Argument](../notes/transient-input.md) · [Issue claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7821658184) · codex/tlca-25-20261214 from 6ab8b9b7ce3cff8b39c44f8e1bd2689e90cdbe4b. Exact revision and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks on the proof

* The earlier proof in [Growing prefixes](../notes/growing-prefix.md#4-an-obstruction-for-the-original-operator) used a variable head around each recursive result. Here using children as operators is allowed. An independent derivation for the one-cell update located the enclosing calls before substituting the probe. I use a normal half with a final tag operand to remove a possible ambiguity at an application endpoint.
* An early formulation required each field to forget the input separately. An independent check of the stronger argument caught a risk with restarting the erasure test on a suffix. The projection example in §4 refutes that inference. The revised proof keeps the original history through the local extension, with a depth chosen afterwards. One must also distinguish the replacement of a whole marked call from the later renaming of just its free variables.
* A fresh read-through of §§1–5 and the test checked the generalization to finitely many children. Substitution of different leaf terms at the copies of h works by tracking their separate origins from the expanded tree. Only the free h in the **terminal** was used to perform that erasure. At an overlap the other marking has a member strictly inside the chosen state, so no ancestor mark can consume the state during work confined to it.
* The theorem supplies the lower bound by a closed injection on arbitrary closed tags, with no enumerable choice of distinct classes required. Finite syntax gives the matching upper bound. The criterion for a finite count is necessary within the stated scope. It supplies neither a candidate with a finite count above one nor a proof that every operator with two fixed points meets the hypotheses.

## Reproduction

Use the pinned toolchain with one Lean thread.

```sh
python3.12 experiments/transient-input/trace.py | diff - results/transient-input/check.json
cd formal
python3.12 ../experiments/transient-input/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/transient-input/trace.py) b0fcd333aeb33d91def5586c7bd311392ad0a1ca9443477d0ee658cdd92e2da3
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/transient-input/check.json) 77f4d1ef7492e88e52ccc2262dc70c6846f5fee67412275ba596017ed6888d9e

Python 3.12.4 PASS. The two alternating examples run through length 18. In the first one the code enumerates all individual step positions through nine steps, including under binders, for three tags I,K,I Ω. An independent operator search gives 28,391 terms. The literal recognition test checks 29,577 endpoints with a free argument, of which 1,186 still show a site outside recognized applications. It compares the reading to the direct ten-field calculation with a neutral final call by reducing both, leaving Ω untouched. The example uses one child, a normal update template and no random choices. A failed comparison would require investigation, since the evaluator is incomplete.

Lean 4.33.1 stdin PASS. Does firing a precomputed application leave a strictly shorter path to the exact body even with tag work in the same round? Transient.spend assumes a normal half body and code and the specified head route after the first contraction. Transient.fired supplies that route for the literal cell λd.d I n. Both leave exactly one less parallel round, with padding allowed. The first proof attempt needed constructor injectivity for the binder equality and explicit renaming below the binder. Both theorems report only propext and Quot.sound. The occurrence argument, substitution of probes, injection and count are ordinary mathematics.
