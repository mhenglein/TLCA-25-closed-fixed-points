# Review of the open acceleration test

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7801683027) · [Proof](../notes/open-acceleration.md) · base `ec4ae867f6f30de8a313aca726a3d537a41c8969`

## Proof checks

* Independent review checked the tree argument twice. Finite rank cutoffs alone would give arbitrarily long finite chains. Supremum heights on the supply graph need the ordinal version, with a well-founded evaluation tree that can have infinitely many immediate choices. Extension comes before substitution at each ordinal. The shorter-stack argument needs **every** external suffix and inspection of each operand.
* Independent tracing produced the queue example. An infinite chain need not be dense, even with literally repeating records under the shift. §5 only rules out an infinite succession of the two specific orders of calls in (2).
* Two readings caught a false stopping criterion in the first draft. In (I f) A the left child after filling f with Ω cannot reach a binder, but one open step is still needed. §2 now lifts the **literal** Ω prefix. §3 uses a fresh z and rules out the first demand for z by confluence, including when ≃ only compares Ω instances.
* Forwarding an operand can put a newer token on its root. §§3 and 5 use only absence in the strict interior. The application spine can carry marks to later pops in the same layer. Neither the consumed binder root nor the old spine can account for the required mark one layer later.
* The two argument case needs the prefix E′ V′ as well as the separate E′ and the whole payload. It also needs the option y at the output head, with f supplied by the second operand. §3 includes both. In §4 an untouched external operand could carry a second copy, but the mark on the operand acting as operator would then never reach a binder in **any** copy. The check uses the limit of one intervening event.
* The three-event case has no such limit. Nor does a lower bound at f imply a lower bound at closed F. TLCA 25 remains open.

## Reproduction

From the repository root the [script](../experiments/open-acceleration/trace.py) should agree with the [record](../results/open-acceleration/check.json).

```sh
python3.12 experiments/open-acceleration/trace.py | diff - results/open-acceleration/check.json
```

**PASS.** All 287 maps at arities 2 through 4 over eight layers each. All 93 comparisons of traces after one through three complete developments at arities 2 and 3, including the surviving supply edges. Seven queue lengths, seven proper periods, a marked identity and a forwarded binder. The first version of the development test captured a variable when routing (1,2,0) under binders. Freshening before substitution fixed the mismatch. The first queue expectation also omitted earlier marks surviving together on a binder. The test now checks all earlier activations in that residue. No search outside the indicated finite cases is inferred.

With the pinned Lean environment active, from `formal/` run

```sh
python3.12 ../experiments/open-acceleration/trace.py --stdin | lake env lean --stdin
```

**PASS.** Chain.ray extracts an infinite sequence from failure of well-foundedness, using propext, Classical.choice and Quot.sound. Chain.descent checks the decrease in §5 on de Bruijn syntax for both placements of f and all partner bodies, using propext and Quot.sound. The replacement function fills one index, leaving others alone. This models opening the top binder with a partner closed in the indices. There are no indices referring to binders outside that term. The well-founded tree argument, the identification of the supply graph and the λβ cases are ordinary proofs. No full formal build.

## Resume

Start at [§4](../notes/open-acceleration.md#4-the-two-possible-orders-of-the-calls). At three events, can two successive applications between shifted binders use a newly produced binder to break the descent? A falsifier needs actual terms and a one-layer conversion. The slow queue alone does not give such a falsifier.
