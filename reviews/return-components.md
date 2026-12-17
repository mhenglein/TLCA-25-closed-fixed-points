# Review of isolation at an unlisted return

17 December 2026 · [Proof](../notes/return-components.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7813495622) · codex/tlca-25-20261214 from ddd7ac19d9a328bc3f20a61190633f9d0b7881f0. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks and corrections

* The initial aim was to vary any unlisted periodic solution through a family of solutions. The program of §1 refutes this even with the much weaker requirement of arbitrarily deep pointwise preimages. One cannot directly use a half containing the whole literal list body. Under its binder the generators may expand before the half is used. This is also why the proof does not give an obstruction to the [family through Curry’s point](../notes/exception-test.md#2-a-family-through-an-unlisted-answer). In the new term all pending operands are normal. In particular the whole code is a normal operand and the terms on an identity spine are associated to the left.
* An independent traversal review checked the head paths through J and SKI, including the encoded leaf under the discarded operand of K. An early count of three activations missed the second recursive d in the operand half. Its first use as an operator is during activation four, giving the sharp cut of §2. The proof retains the later operand separately and tests its own recursive spine when that operand becomes active.
* An independent review of the list comparison checked retention of the old wrapper even when fresh prints are damaged. It suffices to apply [the exterior test](../notes/closed-images.md#4-what-can-be-damaged-outside-a-packet) to the masked side. All printed alternatives tested for the old value are on the intact side, so the stronger decoder from that note is unnecessary. The same review suggested the factor h+2. There is just one redex per pending stop down to T D Q and then T D remains the only redex. Complete the activation in that last wave. After substituting D in T we cannot continue charging single serial steps in this way, since a further D I can now run inside the pending operand.
* The period review checked both budgets and the post-binder cost. Advancing the left side arbitrarily is free only for the one-sided price. For the total-price test one must pay on the other arm. Here the head has reached a binder from the tested code on an unchanged recursive argument. The remaining cost is bounded with that argument free. In particular m and the operator are chosen before h. The proof of disjointness as h increases needs only a computable subsequence.
* The assumption of unlistedness is discharged for the [rate schedule](../notes/moving-phase.md#3-protecting-all-the-cycles-by-a-rate-test). It is not discharged for all fixed-proof releases. In particular X with m = 1 is automatically covered in that schedule. No computable classifier on arbitrary fixedness proofs follows.

## Reproduction

Run with the pinned toolchain.

```sh
set -e -o pipefail
python3.12 experiments/return-components/trace.py | diff - results/return-components/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/return-components/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script and stdin](../experiments/return-components/trace.py) 80d65aafb1d3a9c168e411046112df869a6aef69193beec585d873ffbadb0e36
* [Evaluator](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Results](../results/return-components/check.json) 62c84adf6d897c7e73cf7ce0fbf9b1d9c4bd28f6d24c2f30620180458dc4315d

Python 3.12.4 PASS. Test the rigid unary B at m = 1,2,3 and h = 1,5. Use the short SKI spelling S (K (S I)) K and composition by S (K S) K. Normalize one block with a free continuation and check the literal return context. Replace each single syntax site by an inert variable and count how many full blocks still expose their layers. The four columns correspond to zero through three blocks, with totals 852, 354, 48 and 6 across 1,260 cuts. Each last case is checked again with the actual change of §2 at I and Ω. The head test stops on a binder, a literal neutral head or a literal Ω spine, and raises on fuel exhaustion. It does not enumerate the list or infer any general β-inequality.

Lean 4.33.1 stdin PASS. Does this particular controller return the literal application even at a nonnormal closed operator? ReturnChecks.forward proves Red (value h F) (F applied to value h F) for every natural h and closed F, using [the existing compiler](../formal/FrontierResearch/Generator.lean#L52). The series in Lean starts at the variable for index zero, so the number of copies in the proof note is one more than this Lean index. The axiom readback is propext and Quot.sound. The compiler uses literal forward reduction. The result checks neither costs nor the universal mask argument, isolation or least period. No new Lean file or full formal build.
