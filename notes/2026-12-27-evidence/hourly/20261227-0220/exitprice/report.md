# Exit-price review at the first printed child

H27-0220, private review, 27 December 2026. Base `2d6fe3160a8816a06a16f183d0a870122a509a89`. No repository files, branches, issues, or external messages changed.

## Verdict

The proposed strengthening at the switch `r` is **not discharged** by the
current stationary proof. The fresh-letter provenance certificate is useful,
but it only proves that a selected result bracket descends from the selected
written contraction and remains a top-level bracket. It does not prove that
all `t_r-1` such brackets have hosts in the single middle context
`V_(r-1)`.

The residual grid has the nested shape

```
C_0[C_1[ ... C_(r-2)[ C_(r-1)[u_r] ] ... ]]
```

with `C_j[z] = Omega k_j V_j[z] T_j`. The first `r-1` comparisons agree on
the old children. A start used to create `C_j` is made in the old child at
level `j`, and its result is carried by that level's context. At the `r`th
switch, the new starts made after entering `C_(r-1)` can be confined to the
printed child in `V_(r-1)`, and `u_r` is a disjoint old child there. Earlier
starts have already been installed in the preceding nested contexts. The
files establish that the selected roots and the marked printed child persist,
but they do not move those earlier roots into `V_(r-1)`.

Thus the asserted host bound

```
|V_(r-1) outside u_r| >= t_r - 1
```

requires an additional protected-lineage lemma. The current statement only
supports a local bound for starts created after the `r-1` matched prefix (or a
sum of host capacities over `C_0` through `C_(r-1)`). The latter sum is not a
contradiction because it grows with the number of fields and each context has
fixed nonzero size.

The arithmetic lower bound itself is sound under the visible-witness
premises. From the print floor and `l <= h+d+1`,

```
t_r >= i + r - d,
t_r - 1 >= i + r - d - 1.
```

The issue is spatial placement, not this inequality.

## Fresh-letter certificate

Prefixing the chosen pre-step operator lambda with a fresh letter preserves
the ordered-word charge. It survives through the selected residual, and the
next contraction places every copy inside its emitted `R`/`A` prefix. Since
later transport can copy, erase, or nest a word but cannot extract an
embedded bracket, the certificate does establish provenance and top-level
status for that one selected bracket. It does not identify whether the
ancestor node is in `u_r`, in the printed child, or in one of the outer
`C_j` contexts. A separate residual-lineage argument is still needed for the
claimed `V_(r-1)` host set.

## Interference checks

An incomplete print does not repair the gap. A pending guard or `t,u` discard
can be commuted past a closed child and preserves a selected local root once.
That supports the local printed-child statement. It also cannot erase the
older roots already carried by outer fields, so it cannot make the cumulative
`t_r-1` count local to `V_(r-1)`.

The current C0 wording similarly guarantees that the two charged roots from a
given cut lie in that cut's divergent printed child. It does not say that all
cumulative starts from prior cuts lie there. Therefore the proposed exterior
price is **PENDING**, with the stationary proof still conditional on its
existing three residual/protection facts. A repaired route would need either
one host-count inequality per field context or a new theorem showing that all
earlier charged roots are transported into the final `V_(r-1)` without crossing
the permanent old-child boundaries.

## Reassessment after the scope clarification

The earlier objection was based on reading `t_r` as a cumulative count over
the starts that built the preceding `C_j` fields. That is not the intended
quantity. Here `t_r` counts only starts in the projected comparison `D_r/S`
at and below the original literal bottom `P` of the selected reading `S`.

With that definition, the spatial objection is closed, subject to the same
ordinary residual facts already used by the stationary proof. Before this
projected work begins, `S` already displays `l >= r` selected pair sites. Its
literal bottom `P` is therefore inside the r-th S-side child. Every one of
the `t_r` charged openings starts inside that bottom or a descendant of it.
The closed old child is carried once by the neutral wrapper, so no guard,
pending `t,u` discard, or exterior step can move one of these roots across the
r-th pair boundary. The roots remain in that S-side child throughout the
rectangle.

At the first visible mismatch, the r-th S-side pair is the printed wrapper
inside `V_(r-1)`, while the prescribed D-side child is `u_r`. The two child
regions are disjoint. Pulling back one fresh-letter marker at a time through
the already nested `D_r/S` residual rectangle preserves this partition. Thus
the tagged result roots for all `t_r` starts have hosts in
`V_(r-1) outside u_r`, apart from the one root excluded by the last-heavy
decoding convention. This yields the intended conditional bound

```
|V_(r-1) outside u_r| >= t_r - 1 >= i + r - d - 1.
```

The fresh-letter certificate is sufficient for provenance once the local
scope of `t_r` is fixed in this way. The remaining dependencies are the
already stated residual/protection premises: the bottom is closed and carried
linearly, the first mismatch is an actual printed-child mismatch, and an
embedded bracket cannot re-emerge at top level. I therefore revise the verdict
for this clarified claim to **PASS, conditional on those ordinary residual
facts**. It is still only a necessary condition on a minimizing trial and
does not solve the full problem.
