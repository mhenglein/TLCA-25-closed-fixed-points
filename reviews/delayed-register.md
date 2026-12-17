# Review of an uncomputable wait with ordinary stage arguments

17 December 2026 · [Argument](../notes/delayed-register.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814679191) · codex/tlca-25-20261214 from 082501e4e4fe7153ba5a11f137aff35472dd7ae4. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Audit

* An initial construction with an extra parameter in the list was already covered by [Certified histories](../notes/certified-histories.md). The present control removes that argument even in the auxiliary. Its normal generators receive the local field name explicitly, keeping the printed terms closed when installed. One controller supplies a new old input to the next field on each failed trial.
* An independent construction check found the failed-address step and the advantage of protecting the last address. A separate falsification check identified the fresh-print alternative even on failure. The cost of staying on old inputs can exceed the actual minimum at the auxiliary. The calculation separates the cases at the whole input. Using u ≥ 3 buys a strict comparison to every route with a fresh print, even for k = 1.
* Final reviews checked the four modes, pending arguments, dependency on the next link, projection through unfinished stages and directed budget. Installed R can contain redexes. These cannot advance the left identity spine. A nonexistence proof in a different list without those links would be insufficient. Bound (3) applies inside the installed list, where (2) supplies actual conversions.
* The register with exposed cells uses literal B powers. The equality F x = B[x] alone does not give forward reduction from P to F P. Contract the new F application in each next stream argument during exposure, so the joins and the shifted entry paths work in the required direction.
* The negative branch uses arbitrary tags in a fixed-point family. The positive branch tests each closed proof of fixedness. Neither gives finite count above one. The halting argument requires totality on negative cases too. The λ-results are ordinary proofs.

## Reproduction

From a clean checkout with the pinned toolchain and one Lean thread

```sh
python3.12 experiments/delayed-register/trace.py | diff - results/delayed-register/check.json
cd formal
python3.12 ../experiments/delayed-register/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script and stdin](../experiments/delayed-register/trace.py) 470ae108c77502a897c03219687b4d7d7a40c1837757068d4595187460400fe4
* [First driver](../experiments/certified-histories/trace.py) 4062d25874e7b8d8333b0a6f2f7629adbe569ea36c158bdfd07f42110a18aec1
* [Second driver](../experiments/history-cycles/trace.py) 3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf
* [Evaluator](../experiments/regular-separation/probe.py) d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
* [Independent checker](../experiments/fixed-descent/control.py) 1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
* [Results](../results/delayed-register/check.json) 2e89b145cbb7cebd62e2d789546d663a9c32e243f6a0ad9e7468cd036c097c73

Python 3.12.4 PASS. The reduced test program uses a threshold at 1 or 2 or a permanently negative answer. Its two branches fail to the next address or read at the current one. With u = 3 the checks include generator normality, S and P exposures, both expansions at each index from 0 through 2, six failed calls and eleven shifted or ordinary reads. Total 2,037 de Bruijn contractions, each checked by a fresh-name implementation. The code omits the universal proof trials. A separate shortest path calculation compares 95 finite graphs with 2k+1 for k = 1 through 19, u = 3 through 7 and addresses through 2k+1. It includes fresh departures and failure transitions. Unbounded depths and all larger addresses require the proof.

Lean 4.33.1 stdin PASS. Does the lower bound from the success route have the claimed unique minimizing index, and does the smaller-endpoint alternative imply j+3? DelayedRegister.price and forwardBound prove the arithmetic and induction respectively, assuming the price expressions and the transition alternative in the note. Axiom readback gives propext, Classical.choice and Quot.sound across the two checks. An initial attempt required an explicit argument to Nat.mul_sub and correction of the strong induction name. No reduction semantics or general computability claim was formalized here.
