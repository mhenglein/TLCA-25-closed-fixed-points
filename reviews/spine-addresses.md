# Review of the free and closed address arguments

17 December 2026 · [Proof](../notes/spine-addresses.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817485160) · codex/tlca-25-20261214 from f728562dab70ffe135bbec396d8f210110854d67. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Proof risks

* A free head need not have normalizable operands. The two-address test uses normality only after closing, when each operand is taken as a whole. Before the application to C crosses, all five operands remain present. An internal reduct of the chosen display cannot have this shape. Arity is counted after erasure.
* An independent review of the thinning argument identified the risk of trying to remove the same boxes in the original display. This is impossible in general because deletion choices can be independent in duplicated copies. Two independent trials produced minimum six by moving past the second gate and deleting different decorations in the two copies of D. Six is the bound for the terminal calculation, with no assertion of sharpness for the address theorem.
* In the upper bound check the intermediate state with r still pending. The slot can have fired Q at r while r is still free. It can advance no further in that state. In the case of three actual supplies all steps of the recurring circuit would already be enabled. Arbitrarily many old binders would then have to persist through the presumed normalization. The ordinary three-choice argument applies only after allowing for a partially exposed old slot when thinning.
* A review of the closed argument verified the first weak head step inside an argument with no abstraction reduct, provided it occurs below only the permanent first binder. It also suggested including the payload stops of all selected spines **before** the single normalization. At first depth a residual step there could be exactly the displayed P. Opening the terminal once first makes the parent binder of the new P different from the first binder. This is the reason for the depth-two threshold. The early unrestricted operands need not have normal forms and cannot simply be replaced by the final payloads.

## Reproduction

Use one Lean thread in the pinned environment.

```sh
python3.12 experiments/spine-addresses/trace.py | diff - results/spine-addresses/check.json
cd formal
python3.12 ../experiments/spine-addresses/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/spine-addresses/trace.py) 261c5f4c7127a615fdbda8890b0c769031c2a66762b181cfc7eee40af45d8c92
* [Base and projection definitions](../experiments/normal-inputs/trace.py) dbe16c10318388e253e75800c611aad3e7d166b094f65cb67ef0d77ed36f1fc1
* [List](../experiments/earlier-releases/trace.py) fa4041bd3f64afab69a0ddbd438967ad827bc2225d0398e3690e31f1f70f0409
* [First driver](../experiments/certified-histories/trace.py) 4062d25874e7b8d8333b0a6f2f7629adbe569ea36c158bdfd07f42110a18aec1
* [Second driver](../experiments/history-cycles/trace.py) 3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf
* [Evaluator](../experiments/regular-separation/probe.py) d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
* [Independent checker](../experiments/fixed-descent/control.py) 1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
* [Results](../results/spine-addresses/check.json) 54d18cdc9ce806f59463cfe4792cfddb8aa4534c8452e14673f1c91dcafcdc45

Python 3.12.4 PASS. The two normalization runs on the literal example use 13 and 18 contractions. The check of the intermediate deletion counts four removed boxes. Exact equality after erasure and the endpoint with five fields around D I D were tested. Overall 79 contractions were checked against fresh names. This supplies evidence for the lower example only.

Lean 4.33.1 stdin PASS. Can every simultaneous crossing on the original term be simulated from **any** thinning with the smaller result still a thinning? NormalInputs.simulate uses the actual T, sub and Par, and Cross and Trace of [the base check](normal-inputs.md). Thin discards only applications of the reserved boxing variable. The conclusion is an existential mixed trace and a thinning of the given target. Axiom readback gives no axioms for simulate. An initial draft needed a qualified constructor and induction arguments corrected. The upper and lower bounds, passage to a slot and closed argument are ordinary proofs.
