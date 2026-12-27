# Two tests for a finite set of idempotents and a stronger exclusion

**TLCA 25 remains open.** These studies test an approach to [Q001](../../research/questions/Q001.md) using elements satisfying m² = m. They study different hypotheses on multiplication. Neither study supplies a way to turn an arbitrary closed operator with finitely many fixed points into one of these systems.

[File index](index.md) · [SHA-256 catalog](catalog.tsv) · [Research question](../../research/problem.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8124778320)

**Follow-up.** [The proof](parameter-cut.md) now excludes every composition-closed image of a closed retraction that contains a constant function and has a finite number of idempotents above one. The [general tests](parameter-cut.md#5-what-can-be-said-for-every-f) impose necessary conditions directly on arbitrary operators. The [Lean source](ParameterCut.md), [review](../../reviews/dec27-constants/parameter-cut.md) and [axiom report](../../results/dec27-constants/axioms.txt) cover this follow-up separately from the original reports below.

## 1. Which copies can change in a product?

[Report](monoid/report.md) · [Earlier bound](monoid/old-short-bound.md) · [Handoff](handoffs/mnrDone.md) · [Splits review](../../reviews/dec27-constants/split-copies/report.md) · [Tolerances review](../../reviews/dec27-constants/tolerance-rows/report.md)

Under the product and comparison hypotheses in §1, even two specified inputs force infinitely many intermediate values. The proof uses two rounds of splitting. The projection between them matters. The [adverse test](../../experiments/dec27-constants/split-copies/adverse.py) separates a raw input from its projection. If the identity and absorber are the only idempotents, the intermediate values can have distinct positive powers forever. Infinitely many such values alone do not give a third idempotent.

## 2. Can one constant input force infinitely many idempotents?

[Report](erasure/report.md) · [Handoff](handoffs/bndDone.md) · [Erasure review](../../reviews/dec27-constants/erasure-restoration/report.md) · [Unit review](../../reviews/dec27-constants/unit-witness/report.md)

A closed retraction maps all closed β classes into a set M and fixes every member of M. Suppose M consists of abstractions, is closed under actual composition and contains a nonconstant idempotent. Put Kt = λb.t. A zero input i has no reduct beginning with a lambda. A constant function has a reduct in which the state variable is unused. This property concerns a free variable. Agreement on closed applications alone is insufficient.

For example, if R(KΩ) is constant for Ω = (λx.x x)(λx.x x), the argument in §§2–3 injects all closed classes into the idempotents of M. It applies more generally to products of the specified diagonal programs. The test with a unit in §4 is separate. Its conclusion for an arbitrary closed multiplication uses a stated observation hypothesis. The stronger consequences in §5 use actual composition with a constant absorber.

The report left two steps open. The follow-up bypasses the search for an exceptional input when a constant belongs to the image. The question of obtaining a suitable representation from an arbitrary fixed set remains. The word construction in §6 records the earlier conditional analysis.

## Replay

From the repository root with Python 3.12.5, run the first command for the catalog, input reconstructions and four deterministic Python experiments. For the second, use a built Lean 4.33.1 library including `FrontierResearch.OpenLabels.Fill` and `FrontierResearch.Relevant`. An optional path following `--lean` selects a built formal directory for the same revision.

```sh
python3.12 -IB experiments/dec27-constants/verify.py
python3.12 -IB experiments/dec27-constants/verify.py --lean
python3.12 -IB experiments/dec27-constants/verify.py --extract erasure/Test.lean
```

[Verifier](../../experiments/dec27-constants/verify.py) · [Replay output](../../results/dec27-constants/replay.txt)

- The four Python runs reproduce all captured outputs, including 5,180 decodes, 13,095 slot checks, 122 labelled semigroups of orders 1–3, 854 power cases and 8,892 observation cases. They test finite controls.
- Seven complete Lean inputs pass with warnings as errors. The verifier also requires the precise failed rewrite in [attempt 1](lean/erasure-restoration/attempt1.md) and checks the [repair](lean/erasure-restoration/Scope.md). The two remaining fragments are reassembled with the original declarations and compared byte for byte with the complete reviewer inputs.
- Lean checks specific implications, including restoration and the word equations. Marker arguments, the omitted-variable injection and the application to a putative counterexample still rely on ordinary arguments or open hypotheses. This archive adds no library modules.

For the new proof run the following command separately. It builds the imports, compiles the source in a temporary directory, checks the axiom inventory and invokes the kernel checker.

```sh
python3.12 -IB experiments/dec27-constants/check_cut.py --build
```

## Provenance

Released work of 27 December 2026 on [2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89), formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. The two reports, four AI-assisted reviews and six linked issue records retain their historical statements about scope and local drafts. No change to the registry or problem statement.

The catalog gives a logical source name, repository path, transformation, source and archived SHA-256 digests, and issue link where applicable. Exact files retain the original bytes. Linked records append the issue URL. Four adapted reviews replace private command paths with the portable verifier. Lean inputs and output logs are wrapped in Markdown and recoverable byte for byte, including empty logs. The catalog replaces machine-specific manifests. Private dispatch metadata and launch instructions are excluded.
