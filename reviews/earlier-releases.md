# Review of the moving stage

17 December 2026 · [Proof](../notes/earlier-releases.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7816541659) · codex/tlca-25-20261214 from 63c302f89f97c95ff398726197e6f6756f372663. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks and corrections

* An independent construction also moved a stage through its own child by three substitutions. On its own this produces arbitrarily large visible indices, with no reason a shortest display would take one. For the stronger result the stage also stores a stream at insertion, with the age of that stream differing from the final address. The installed generators never receive an extra argument.
* A separate review of the actual projections found the distinction between J and W. Following the original direct display transfers a P that has already been opened in the stream. The stored slot at the projected choice contains W and gives uk layers on P. A fresh minimum uses another sequence of continuations. No equality of minimum and transported length is assumed.
* A review of arbitrary reductions checked the positive Scott representation of zero-based addresses, and the arity argument for the three substitutions. Write the constant function on I as a literal abstraction, since K I would violate normality. For unfinished joins, the pending child has an argument reaching an abstraction whereas the usual stage has a tail with no abstraction reduct. The tag injection argument uses only the actual stored streams. It would fail for unrestricted payloads permitted to return tagged calls. In particular it is not the proof of the upper bound for the variant with data after success.
* The noncomputable bound concerns inputs where some depth may be infinite. The procedure to be excluded must also return a bound on these instances. No noncomputability assertion is made for a partial search allowed to diverge exactly when no display exists.
* The controlled test permits an explicit read on P. A successful data branch allowing arbitrary proof dependencies was used only for the optional count change. No inference about separation of the unrestricted negative-test operator follows. Even in §6 the stored computation is accessible under the closed guard. The λ proofs are informal.

## Reproduction

Use the pinned environment with one Lean thread.

```sh
python3.12 experiments/earlier-releases/trace.py | diff - results/earlier-releases/check.json
cd formal
python3.12 ../experiments/earlier-releases/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script and stdin](../experiments/earlier-releases/trace.py) fa4041bd3f64afab69a0ddbd438967ad827bc2225d0398e3690e31f1f70f0409
* [First driver](../experiments/certified-histories/trace.py) 4062d25874e7b8d8333b0a6f2f7629adbe569ea36c158bdfd07f42110a18aec1
* [Second driver](../experiments/history-cycles/trace.py) 3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf
* [Evaluator](../experiments/regular-separation/probe.py) d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
* [Independent checker](../experiments/fixed-descent/control.py) 1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
* [Results](../results/earlier-releases/check.json) e145eb9f06c92f19077c33f67d87472565c1c336b7bca29cb4487072f1282e01

Python 3.12.4 PASS. With u = 5 compare the two arms of (1), the first fixedness split and subsequent stages, checking both stream paths of (2). At the last stage inspect every stored slot by head reduction, once from the direct stream and once after the projections. A negative selector at two stages and the positive selector k = 1 at three stages with each guard gave 2,787 β contractions, each checked against fresh names. The positive choices reach P and B⁵[P] respectively. An initial test tried to contract a guard already removed and was corrected. These are literal finite comparison and endpoint tests. The script does not implement arbitrary Turing machine simulation or a general residual labelling algorithm.

Lean 4.33.1 stdin PASS. Does (5) have a unique minimizing pair for arbitrary previous transfers, and does the fixed original choice have the claimed cost after transfer? EarlierReleases.lower, attain and transfer check these numerical assertions using the stated relationship between the stored slot and depth. Axiom readback across all three gives propext, Classical.choice and Quot.sound. The identification of actual choices with those numbers remains an ordinary proof.
