# Can one infinite history force all later observations?

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8162889604) · [Proof](visible.md) · [Checks](visible-replay.md)

In [the first mixed test](mixed.md) a named history at i and arbitrary depth at j determine an open display with a normal payload. However the generator's Ω tags obstruct the [clear reading test](actions.md). Can we recover the full program's visibility, then apply the cover theorem to all inputs when only one input meets the two tests?

* First falsifier. Replace the two stamps by λh.h u and λh.h h u. A mismatch inside an arbitrary u might use the new bound h. Check both constructors. If this happens, restrict the induction on *forbidden displays* to normal closed payloads. Do not assume a scope theorem for arbitrary holes.
* Check the generator's internal call. Put a whole copy of the half and an initial closed normal stamp into the two bound positions. Failure to start a new display would invalidate the comparison.
* Reuse the literal list and earlier-join induction. Require open equality with the recovered display itself. Check enough reducts to transfer visibility to the whole program including programs without an assumed outer lambda.
* At any covered power test a single value at two indices. Demand equality on the entire image and try a later positive advance on another input, possibly at a third index. Stop on a proof, a witness against it or five inconclusive variants.

[The simultaneous evaluation construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8162854277) changes the action at the points. This test constrains proposed implementations that still expose the previous paired operators. It does not impose that representation on arbitrary closed terms. Private independent tests concern the binder counterexample and the lit continuation. P28 alone writes the new files, on the same research branch.
