# Review of proof costs after arbitrary reduction

17 December 2026 · [Proof](../notes/proof-order.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815264158) · codex/tlca-25-20261214 from e8ccae312b1a7c4ba7d6e2ecccb87b9374a60a10. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks on the argument

* An independent approach found how to precompute the successive parts of a later activation. The exact upper bound needs the common spelling at two adjacent indices with slots Aᵢ,Aᵢ₊₁,S. The hole on one arm is the first, and on the other it is the second. The numerical cost on the first arm would exceed the required slope if one performed all the earlier blocks sequentially.
* A separate adversarial check covered the lower bound at p = 1, including unfinished stages, the extension to whole waves and the joint descent. First use arbitrary endpoints for the rough bound. Only then switch to whole waves to charge also for creating a front. The rough lower bound makes the maximum over violating indices finite. Neither the rough bound nor a growth comparison alone proves the strict result at equal slopes.
* For general p the same joint descent uses the additional p−1 identity arguments at zero and p at each successor. The pending-address comparisons, literal adjacent join and cost of index normalization still apply. For doubling use the fresh-slot bound only. The successor then need not normalize in one round. Normalize only fresh indices in the cofinal waves and use free advance on the priced side when working with a raw print in the rough bound.
* No claim about the equality of a pair of candidate solutions is inferred from changing the generator. These examples have a tagged injection on divergence. The positive machine tests in §4 require the additional price check on the actual program obtained by the same index construction. Every β-fixed y has a finite proof with a finite B price and hence occurs in an eligible trial after a halt.
* The one-sided bound allows any amount of work in the other direction. We do not know a small common two-sided budget at a reduct of a large-index call. The use of later links while preparing that reduct also prevents an inference about a decoder that must already supply such a proof. These λ-comparisons are ordinary arguments.

## Reproduction

Use a clean checkout with the pinned toolchain and one Lean thread.

```sh
python3.12 experiments/proof-order/trace.py | diff - results/proof-order/check.json
cd formal
python3.12 ../experiments/proof-order/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script and stdin](../experiments/proof-order/trace.py) c305986a673e72ec61536450b797d711a817ef74bc97e46ebe49322a307c187c
* [Generator](../experiments/delayed-register/trace.py) 470ae108c77502a897c03219687b4d7d7a40c1837757068d4595187460400fe4
* [First driver](../experiments/certified-histories/trace.py) 4062d25874e7b8d8333b0a6f2f7629adbe569ea36c158bdfd07f42110a18aec1
* [Second driver](../experiments/history-cycles/trace.py) 3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf
* [Evaluator](../experiments/regular-separation/probe.py) d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
* [Independent checker](../experiments/fixed-descent/control.py) 1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
* [Results](../results/proof-order/check.json) 53b39fab8c4e0826207bcf497830ae5c531b1603deb3a7ed9368c5b59001755e

Python 3.12.4 PASS. Use the permanently negative literal test selector at p = 1. For i = 0 through 4 compare the nested preparations with ordinary sequential front moves. Check initial redexes before each parallel group and check contractions against fresh names. Prepare both open arms of (3) and check exact equality on the specified fillings. The priced arm takes respectively 18, 25, 27, 29 and 31 rounds. The empty prefix at zero saves five. There were 430 contractions in all, counting also sequential checks and work on the other arm. This tests the adjacent equality and preparation, without building the large nested witness or proving any lower bound.

Lean 4.33.1 stdin PASS. Does the simultaneous descent exclude equality of slopes? Do the proposed n and the doubled growth allow the required budgets? ProofOrder.noWitness uses the given descent alternative and checks the size induction and its invariant. enoughChunks and room check the two numerical estimates. The axiom readback is propext and Quot.sound. The initial draft needed correction of a redundant simplification and the name Nat.pow_succ. No new axioms or formal λ proof.
