# Which selector arguments reach actual lifts?

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8148201952) · [Infinitely many missed by every choice](../../notes/commands28/sections.md)

Use the notation of [feedback](../../notes/commands28/feedback.md), with C(h,x) meaning the classifier on the Church pair. In particular k is its common value on fixed frames.

## Initial tests

The first investigator took V w z = w z at an arbitrary closed operator supplied by ClosedChoices.Main.pointwise. By choosing the nondefault member of two distinct fixed classes, the investigator obtained an old value with no global section. This by itself says nothing about a particular classifier. The [wrapped calculation](../../notes/commands28/ExactFamily.md) installs a known classifier while retaining the operator in its first coordinate. Its direct fixed-point construction falsifies the inference from no global section to no lift. The stronger combined check gives infinitely many such values for the same operator.

The second investigator tried five placements of a new comparison. Write M(w,z) = C(const w,z), so M(t,t) = k for all t.

1. For V₀(w,z) = M(w,z) the first verdict was that a closed section exists and V₀(k,k) = k, but the section proof alone did not identify its value at k. [The later argument below](#the-diagonal-correction) forces k for **every** global section and even for certain partial correctness promises.
2. V₁(w,z) = M(w,M(z,w)) still fixes k at k, and self-application gives a global section. This does not identify a second old class or prove which classes lift.
3. V₂(w,z) = M(M(w,z),z) has the same two positive controls. Off the marker the equality of a classifier output to z does not give acceptance. The V₀ diagonal calculation does not automatically transfer to V₁ or V₂.
4. Substituting C(H,C(H,X)) as a marker gives only C(H,k) on H-fixed X. The old marker value would require H k = k by exactness. This is absent for general H.
5. The proposed marker M(C(H,X),X) reduces to M(k,X) on H-fixed X. For the marker k it further requires X = k. This also fails as a universal implication.

The last two claims about the need for the extra premise use exactness, while [the check](../../notes/commands28/DoubleMarker.md) needs only collapse for the displayed reduction and sufficiency. Take H constant at a value x different from k for an immediate falsification of both universal implications. Freeze these placements. No conclusion that a second old class is impossible follows.

## The diagonal correction

Here is the missing argument for the first candidate. More generally let D be any predicate on closed terms containing every β-equivalent spelling of all outputs of V. Suppose

    V(t,t) = t    implies    t = k.

If a closed f satisfies V(w,f w) = f w for every w in D, choose a fixed point t of the closed program λr.V(r,f r). This ensures t belongs to D. The equation there gives t = f t, so V(t,t) = t and t = k. Consequently f k = k. This proof works even if f supplies no correct answers away from D. [Lean check](../../notes/commands28/Selection.md).

For V₀ the diagonal is constantly k. The full image of C on all frames is a permissible D. The argument does **not** substitute a single H row of C for that full image. Combining with the generic section and the residual construction proves H fixes ⟨k,k⟩ in this case. This is an existence result, not a count. It corrects the unresolved first verdict on the section value, leaving open other fixed classes which cannot be selected this way.

The [earlier own-row argument](../../notes/resolution/own-row.md) uses the same fixed diagonal idea for computable choices away from a proper c.e. exception. Here D need not cover the complement of any such exception. The extra assumption is that applying V once lands in D.

## Restriction to actual outputs

The [independent calculation](../../notes/commands28/Domain.md) instantiates the restricted diagonal with the unary wrapper of the classifier from JointImages.Test. Project the operator and its argument out of a Church pair and put them into the accepted packet. The conclusion about a section at k holds for all outputs of that unary wrapper as the domain. The test only needs collapse on fixed frames.

One further trial set V(w,z) = ⟨w,k⟩. There is a closed t = ⟨t,k⟩ by self-application. Hence a premise saying every solution of V(t,t) = t is k would force ⟨k,k⟩ = k, which is not an input of the classifier theorem. In any case f w = ⟨w,k⟩ is visibly a global section. This trial cannot demonstrate failure of a lift.

## Subsequent correction on the whole fixed set

[The next test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8148741236) goes beyond sections. Compare any proposed z ≠ k with k using the two-point distance from [rational paths](../../notes/resolution/rational-paths.md). The three output radii are at most 1/2, 1/4 and 3/4 of the input radius respectively. There is also a direct proof from a closed term M with M(t,t) = k for all t. This rules out even unselected extra classes in these three trials. The initial limits above describe what the section equations alone established. Neither argument addresses arbitrary V.
