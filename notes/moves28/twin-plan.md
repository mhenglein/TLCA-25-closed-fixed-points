# Can the anchor be arbitrary?

29 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169469301) · [Local result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169850964) · [Proof](twin.md) · [Tests](twin-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `c16f9619f2e43e49d4996e7e9dc836c3150212a9`, draft #196. Parent writes only additional files under the four moves28 directories. Preserve the problem, library, ledgers and publication freeze.

[The previous proof](veil.md) chooses an anchor Z from h. Its last-argument descent uses that exact syntax whenever an old value reaches a print of Z. For arbitrary z try to follow the **first** argument of Ω. The first possible failure is reducing all live copies of W under lambdas before any call. A proof that requires an unconsumed W to remain is insufficient.

1. Mark the exposed Ω shapes in a projection to open syntax. Check substitution, contractions at a binder boundary and arbitrary reductions under lambdas. Compare two such projections on the same actual term.
2. Force simultaneous marks carrying arbitrarily long sequences of calls. Exclude an unmatched mark by the shape of the projected operator. A dead end must stay dead after all later substitutions.
3. At a shared mark, continue down the first argument when it remains live. Otherwise close accessible variables with constant lambdas of zero application count and try to force a direct comparison of the two old values. Challenge this last implication separately at two waiting list operators.
4. Use the resulting strict descent on actual finite common reducts. Separate unconditional conclusions, conclusions outside z and conclusions needing a stronger list lemma. Apply the finite range test only to a closed supplier.

Stop on a decisive reduction of the problem or five to eight unresolved versions. The proof determines the entire kernel of the chosen supplier for every z. It leaves one possible exceptional fibre. [The next question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169974102) tests the missing size bound directly.
