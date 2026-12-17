# Review of the finite depth test

17 December 2026 · [Proof](../notes/nested-cuts.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7817910818) · codex/tlca-25-20261214 from f5fcbe5f5c9329bc6685540810e61893e76d886e. Clean reproduction and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks and revisions

* An independent check broke the first root test at an open stage under a local binder. See the explicit replacement in §2. For the new test the damaged term must be demanded during a weak head computation before reaching the next field. The recursive call can be demanded by considering its own fixed spelling. No cancellation by F is assumed.
* A second check found the three-step obstruction even if the second self-application is made under the waiting binder. My guesses of one and two missed choices both failed. The third application can still have a blocked operand. Use the finite expansion at a free variable for the normal-form proof, marking the closed self-application immediately. The numeral argument of a print plays no role in the recurrence.
* For nested cuts check that the path to every exposed inner binder has its wrapper as **immediate** parent. Duplication before a completion does not change that parent in any surviving copy. Only unadvanced early choices permit the zero-loss transfer. Projecting all the way to an activated payload can lose an unbounded number of openings.
* Independent review of the threshold identified the problem with including S or counting an early departure within the decoded padding. Ten additional literal fields resolve both. The induction now uses L defined on inputs, with ρ bounded separately. Even five exterior fields would force the inner old choices at a raw minimum. A positive at any earlier tested budget is genuine.
* A final independent reading of §§4 and 6 checked the whole marked wrapper, the self-application before supplying Q and the quantifiers on the walk. The bounded search tries all early operands. The printing certificate in §6 must be able to follow a designated operand even if other choices already lead to P. In proving the full upper bound the only hypothesis on an omitted class is that it differs from both names. The converse detection claim assumes separation. The finite decision does not give the infinite conjunction needed to prove separation.

## Reproduction

Use Python 3.12 and one Lean thread in the pinned environment.

```sh
python3.12 experiments/nested-cuts/trace.py | diff - results/nested-cuts/check.json
cd formal
python3.12 ../experiments/nested-cuts/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/nested-cuts/trace.py) 81d38d0acda58a78228f22910b96949afe11433e147068fa030f20c847e6fd15
* [Code and traversal](../experiments/return-components/trace.py) 80d65aafb1d3a9c168e411046112df869a6aef69193beec585d873ffbadb0e36
* [Named evaluator](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Results](../results/nested-cuts/check.json) 03fea48d4497e53fd8ee29a67953732df80ba13cd3aa4a15e1964302737740ce

Python 3.12.4 PASS. For a rigid unary layer and its square the early opening agrees with supplying the program first. All 338 single cuts block within four activations. For 25,542 disjoint pairs of cuts the observed block was the earlier of the two individual ones. Of 16 root barrier patterns with both decoder heads blocked, one was still open at five self-applications and one stopped after three. The comparison in the latter case kept the final self-application free during normalization. An initial assertion counted supplies as well as self-applications and was corrected. There were 119,001 arithmetic cases with omissions permitted above the guaranteed completeness window. These bounded controls do not implement the self-referential printer or search all fixed proofs.

Lean 4.33.1 stdin PASS. Does the shared code still return the literal call for any closed operator, and can every guarded program be normalized syntactically and released in two rounds? ReturnChecks.forward uses Red with forward compilation and gives P →* F P. ReturnChecks.readyNormal proves absence of syntactic redexes in the code by recursion, and ReturnChecks.release gives two Par steps on arbitrary terms including under binders. The first theorem uses propext and Quot.sound, the latter two use propext. No new axioms or files in the formal library. All results on masks, projections, depths, negative trials and counts are ordinary arguments.
