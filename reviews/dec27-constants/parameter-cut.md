# Review of the constant-function exclusion and the two general tests

27 December 2026 · [Argument](../../notes/dec27-constants/parameter-cut.md) · [Lean input](../../notes/dec27-constants/ParameterCut.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8124778320)

**Verdict.** The restricted infinitude theorem and the two necessary tests pass their stated checks. The attempt to infer that every finite counterexample has such a representation remains open. This is the coordinator's account of two separate read-only AI reviews and subsequent checks. It is not external peer review.

## Initial challenges and repairs

* A fixed-point equation by itself gives no licence to cut a reduction from one solution and replace its recursive calls with arbitrary other solutions. Both investigations questioned this move. The proof uses a particular marked seed. The two normal halves and generation labels come from `BohmSeed.Track.red`. In `agree` the substitutions coincide at every surviving token, and ordinary variables can differ only where absent. Under each binder the substitutions lift and agree on the new bound name. The finite tail varies after the reduction has supplied its bound. This addresses the objection for `picker`, with no claim about arbitrary fixed-point combinators.
* Applying an ordinary monoid identity at a free variable would silently assume a global identity. The comparison now uses the external identity program as the observer. The two fillings are a b and z b with b free. Abstraction gives equality of the two literal compositions. The comparison needs no η law. Merely agreeing on every closed argument is insufficient for the loss premise.
* Associativity on a subset alone would not justify using arbitrary closed parameters in the fixed-point equation. For the actual projected product, `imageAssoc` proves the closed law from `ClosedProducts`. The two directions of `exactFixed` check membership and idempotence for every closed t, including terms with no normal form. No cardinality is inferred from sampling.
* The direct selector proposal fails. A closed program landing entirely inside a finite fixed set cannot fix two distinct representatives. This follows from `Flexible.finite` and is recorded as `noFixedSelector`. Its witness k is a test **input**, with no requirement that k itself be fixed. This obstruction leaves encodings into infinite sets open.

## What was checked

The first reviewer recompiled and read the proof through `constantAbsorber`, including `selected`, `finiteCut`, `atParameter`, `transfer` and the open comparison. The projected product must agree with actual composition at (a,a) and (a,z). The later `rightOfLeft` removes the need to assume right absorption under the finite hypothesis.

The second reviewer checked the replay, then the stronger `constantLeft`, `exactFixed` and `compositionCase` argument. A final read of the complete source covered `manyIdempotents`, `finiteTest` and `uniformPower`. The parameter k is chosen before all families in `finiteTest`. The depth in `uniformPower` comes after the observer, before all tails and both substitutions. The conclusion compares applications of the observed values. It neither fixes the iterate nor specifies a common result across different tails.

The coordinator checked the identity-retraction control, the two distinct normal terms I and K I, the selector obstruction and the final statements against the repository definitions. Earlier Lean drafts required generalizing the dependent induction on depth and simplifying the substitutions after lifting. A closed renaming in the decoder proof needed explicit identity simplification. These were proof elaboration failures. None refutes a mathematical statement.

## Replay and limits

Use `python3.12 -IB experiments/dec27-constants/check_cut.py --build` at the repository root. Lean 4.33.1 with warnings as errors passed, and the standalone kernel replay of the resulting module passed. The [16 printed inventories](../../results/dec27-constants/axioms.txt) use only propext, Quot.sound and, for some declarations, Classical.choice. The complete extracted input has SHA-256 `073cb0300d4f112b091d121463dd1ebc2f3e7f8b1ee983519f9fe6f0bd2dc032`. The [earlier studies](../../notes/dec27-constants/README.md) have separate checks and provenance.

A full library sweep was interrupted and is unverified. The targeted checks above cover the new module. The unchanged library has no new declaration registered by this experiment. [Q001](../../research/questions/Q001.md) still requires either a route for unrelated F or a counterexample with exhaustive coverage. The most direct remaining test is to try to violate `finiteTest` for every candidate k, without assuming that a finite set of solutions admits a closed selector.
