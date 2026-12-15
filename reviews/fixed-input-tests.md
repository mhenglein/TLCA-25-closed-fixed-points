# Review of independent substitutions at fixed-input tests

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7718647898) · [Ordinary proof](../notes/fixed-input-tests.md) · [Trace](../experiments/fixed-input-tests/trace.py) · [Expected counts](../results/fixed-input-tests/trace.json)

## Proof checks

An independent reading proposed the downward proof. A fixed node in the anchor class gives weight zero, forcing every child back into the anchor. A different fixed node has weight one. After restoring the zero-weight children, the remaining child must agree with the parent by injectivity of K A. This implication would not follow from a count of syntactic occurrences in the left projection.

The cutoff is chosen after forcing the finite paths, including generations on branches which later vanish. A bracket at depth m+1 in the final tree was created after R. The expansion begins at one inherited site and is closed. Following descendants back through copying recovers a unique site there, even if other copies of its color receive unrelated inputs. Arbitrary replacements without padding could obstruct the required suffix. Fixedness of the selected inputs is necessary. It need not be sufficient when other occurrences receive unrelated values.

The [earlier result](../notes/axes.md#every-history-of-the-lift-has-finite-image-depth-off-the-axes) is about two colors, changing a whole group to one fixed value. Its classifier and slot calculation remain essential. A separate [worked counterexample](../notes/regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison) invalidates any charge to a delayed argument that assumes its tag stayed literal. Here the entire head prefix is selected in a diagram independent of the arguments. The calculation at a final bracket is by conversion and uses one origin throughout.

## Finite check

From the repository root run `python3.12 -B experiments/fixed-input-tests/trace.py`. The script uses the standard library, [E004](../experiments/regular-separation/probe.py) and its independent [named step checker](../experiments/fixed-descent/control.py). It compares each β-contraction and checks the final JSON. No random inputs, fuel-based search or normalization oracle are used.

For H equal to I, Ω, λx.I and λx k.k x (λs.s x), in that order, the first counts are the 60 phase steps at n = 0,…,4 and the second counts are the steps undoing guards at nine different inputs per H. They include Ω and Ω I, two zeros with identical weak-head trees whose only reducts are themselves. They also include I Ω, with the option of zero, one or two outer H applications on any input. A reducible tag fails the unique-redex test. In the pair case the two copies advance through every pair of the eight phases at n = 0 before replacing them with distinct free variables. Projection reads the right variable in all 64 cases. In total the test checks 1,278 contractions, counting the extra construction of the eight-step path.

These checks exercise the phase encoding and positional replacements. They do not simulate the entire classifier, the joining paths or infinite quantification. No new formal verification.

A second reader checked the proof, source and composition. They observed that the downward argument works with a preimage at depth m+1 in place of a fixed value. Each descent removes one H along the unique nonanchor branch. The final identity follows by applying m+1 powers back to the selected leaf. This stronger statement also checks the indexing at an initial phase of generation zero.
