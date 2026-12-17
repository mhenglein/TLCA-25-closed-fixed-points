# Review of shared endpoints and padding

17 December 2026 · [Proof](../notes/shared-endpoint.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7815916082) · codex/tlca-25-20261214 from 167e9bc8ddfc1e1342a6bbc138da9f2646ae7a79. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks and limits

* Two independent checks found or verified a three-slot version. After i fronts use two more fronts to give slots Aᵢ, Aᵢ₊₁, x, or a front then a back at its child to give Aᵢ, Aᵢ₊₁, S with the middle slot supplied from B[Aᵢ₊₁]. Thus Aᵢ reduces to the first context filled with S. The recorded proof shortens this to two slots by starting one call earlier. It uses single rounds for the inner sequence and groups only on the outside. The forward arm now costs one.
* A separate challenge to the padding lower bound located the last compulsory guarded test for matching indices. Freely advance to the penultimate field. This avoids charging successive calls additively. It requires the specified guard. In the other cases the unpriced arm can divert into the fresh slots of the charged arm. Choosing a violation of minimum m in (1) excludes that. A further read of §§1–3 checked the constants and the unequal-index descent. Keep both marks through a common continuation, including for a higher index on the charged side. The strict result at c = p+1 uses the earlier joint descent on a larger cone.
* The lower bound charges d(Z,Y). This can be much smaller than the length of the actual preparation and is zero in the opposite direction. The proof of the upper result for a changing machine requires the joint price check on the actual installation. In §5 even when u or k is large, the power is lifted as a fixed context, so that no steps opening these layers are needed.
* The transfer applies to arbitrary finite λ proofs under the displayed context hypotheses. The hole of a general operator can interact with the outside. Nothing establishes those laws for all operators, or a bound for obtaining a prepared spelling from a decoder. Neither the preparation nor the padding theorem implies a new fixed class.

## Reproduction

Use the pinned environment and one Lean thread.

```sh
python3.12 experiments/shared-endpoint/trace.py | diff - results/shared-endpoint/check.json
cd formal
python3.12 ../experiments/shared-endpoint/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script and stdin](../experiments/shared-endpoint/trace.py) 46cf051ac457be812ae8acf29b8aebd4321aa947ff6161c14bb4fb936a1f37ce
* [Nested rounds](../experiments/proof-order/trace.py) c305986a673e72ec61536450b797d711a817ef74bc97e46ebe49322a307c187c
* [Generator](../experiments/delayed-register/trace.py) 470ae108c77502a897c03219687b4d7d7a40c1837757068d4595187460400fe4
* [First driver](../experiments/certified-histories/trace.py) 4062d25874e7b8d8333b0a6f2f7629adbe569ea36c158bdfd07f42110a18aec1
* [Second driver](../experiments/history-cycles/trace.py) 3cc72e88dfae28b8bb726440aa2520020ddf90c380d0c9e15776489420ee9edf
* [Evaluator](../experiments/regular-separation/probe.py) d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b
* [Independent checker](../experiments/fixed-descent/control.py) 1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f
* [Results](../results/shared-endpoint/check.json) 8843d3391e8ffecc41e1d4bd41d364bf45083e7b1842ac8c79257da6dbb6c648

Python 3.12.4 PASS. The same original p = 1 negative test example as in [Proof order](proof-order.md). The replay checks the simultaneous step at S′, the two open and closed routes of §1 for i = 0 through 4 and the previous failed call when i > 0. The open rounds are 12, 15, 17, 19 and 21. At zero the numeral is already normal. All 328 contractions including the unrestricted steps were checked against fresh names. No large nested witness was expanded.

Lean 4.33.1 stdin PASS. Can the reversal at the center and the shift of grouped layers preserve a literal common endpoint? Does full development transfer a join to a reduct of a specified padded spelling? SharedEndpoint.center checks the inner reversal, simultaneous the grouped shift with a one-round return in the center, and transfer the development argument at c = 1. Their premises include the appropriate lifting rules, and for transfer also the exact split of full development. Readback gives no axioms for center and propext and Quot.sound for the other two. An initial spelling of a helper used a reserved keyword. The final run passed. The list laws, general grouped transfer, numerical budgets, assembly of these pieces and the lower bounds are ordinary arguments.
