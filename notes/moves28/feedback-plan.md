# Test the feedback equation at the actual recursive state

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8165786636) · [First findings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8166405753) · [Proof](diagonal.md) · [Limits](diagonal-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `7b4258aa4f379d1abf02faee52566507399e7c96`, same flat branch and new files in the claimed moves28 directories.

## End-to-end test

[H_z](rows.md) has one periodic tuple at all parameters. Set B_q U = H_{q U} U. Either produce a closed choice q giving a finite count greater than one with full coverage, or find a genuine restriction on q in every finite case. Keep the distinction between the equations X = H_{q X} and X = H_{q X} X.

1. Try constant q, the default D, the ordinary self-application equation and a nonrealized selector as controls. A general fixed-point equation does not say that the starting tag can be recovered.
2. Build the state with an extra binder so the argument survives pending reductions. At I the first falsifier is a pending arm that can already have an exposed Ω as operator. The second is a print that can admit the old state despite a parameter different from A. Check both using the actual stamped list.
3. Prove a criterion for the generated states, then test whether the existence of just one different state in this family suffices for a full injection. Check whether one can also avoid an arbitrary searchable saturated exclusion. If finite, determine how an arbitrary extra state differs from **every** generated state.
4. Test coverage by other transitions. Check a constant transition taking an arbitrary input to its stationary state, and a real fixed-state family with two distinct values. Distinguish an initial nonreference parameter from the unrestricted diagonal.
5. Freeze a proposed transfer after five to eight stagnant variants. The next falsifier for the remaining inference is an actual closed list that identifies all members of this family and leaves a delayed family distinct. This needs a separate argument at raw common reducts.
