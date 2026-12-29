# Can a different choice program avoid the injection?

29 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8168891656) · [Local result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169302442) · [Proof](veil.md) · [Tests](veil-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `985bf1064e7205f21f8d0e7979c05b71f9d55ed4`, draft #196. Parent writes only additional files under the four moves28 directories. Preserve the problem, library, ledgers and publication freeze.

[The previous test](selector.md) gives an exact correspondence for all closed selectors and a count for Curry at one anchor. The external two-class selector shows why properties of the actual program matter. Remove the use of Curry's syntax. Do not assume h f is fixed at a free variable f. The commitment is only at closed inputs.

1. Find closed inputs which force the head of h f and then its successive arguments. First try to defeat this with a constant choice on the probes.
2. Let the recursive supplier delay its Ω head until it receives a final pair. Check whether an intermediate step of an arbitrary choice program can partly expose a pair and counterfeit this state. Preserve the precise location in the original open reduction.
3. For exposed common reducts, require actual list comparisons on smaller terms. Account for all three possible successors, the old label, a printed choice and the printed anchor. Check whether changing the head to expose Ω affects the size measure.
4. Instantiate the anchor by the same delayed mechanism. Supply a closed injection with explicit fixedness and separation from the anchor. Use independent reviews to challenge any unjustified transition from conversion to syntax.

Stop on a proof, a counterexample or five to eight unresolved versions. This question fixes the order of quantifiers to “for each h produce an anchor”. [The next question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8169469301) asks whether the anchor can be prescribed independently.
