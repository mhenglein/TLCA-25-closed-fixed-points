# Review of the radius test

28 December 2026 · [Proof and archival comparison](../../notes/commands28/three-rows.md) · [Integer control](../../notes/commands28/Radius.md)

An independent reviewer confirmed the three estimates assuming the [distance theorem](../../notes/resolution/rational-paths.md). Use the two-class list for each proposed rival. The endpoints supply the upper bound from the unit path, the separation theorem the lower bound. The assumptions allow arbitrary approximation at the midpoint. The comparison program is closed even when its first argument is passed through const. The metric need not be common to different proposed rivals.

The reviewer fixed η below 1/4 to compare every upper bound directly with the lower separation. This is sufficient and convenient. It is not necessary for the relative bounds, for which D > 0 and D finite suffice. The Lean control is only an integer version at eighths with η = 1/8. It does not assert the metric has discrete distances. The ordinary proof compares real distances directly. Neither check of the radii verifies the construction of the metric. The direct swap proof avoids that input.

The reviewer correctly objected to using just any metric promised for a longer list. It may attach a finite path only to one pair while other distances are infinite. Packing two tuples resolves this issue for the finite graph application. The original maximum argument still needs paths to constants. After reviewing the earlier finite graph theorem we stopped this line instead of treating the missing anchor as a possible counterexample.
