# Which labels can one map reach on slots?

14 December 2026 · [Issue 124](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/124) · base `916918c6ce9cea883dbf20621e130ee58c10fdc9`

## Plan before implementation

For [C016](../research/claims/C016.md) at n = 1 test the following obstruction in [pure closed λβ](../research/problem.md). Does hitting the transposition label once force a map taking label values on all slot inputs to be constant there? A solution would supply a nonconstant such map, with every label hit. Also test closed maps out of any proposed label range, allowing the target classifier to change.

1. Start with the [finite tests](general-return.md). Can the [adaptive comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/88eedd1ed2ebccf765d5314913a60cb3e38c9e91/notes/feedback-return.md#7-a-control-where-m-fails-and-a-stronger-test) recover the listed transposition class? Check the actual two lists, including supplementary links for the selected answer. Test other fibers, the diagonal, and arbitrary nonnormal coordinates. Separate one marked comparison from a whole proof using an extra equation.
2. Try to force the obstruction for arbitrary classifiers. Use the [later classifiers](suffix-return.md) to test whether prescribed earlier rules permit hitting the exceptional labels. Check the quantifier order on the maps, source slots, labels, and choice of classifier. Keep the data equations and the joint condition distinct.
3. If these conditions leave room, try to construct an exact classifier with both laws or isolate a remaining necessary condition for every solution. Check the fixed classes of any proposed endomorphism, including off-image and unsolvable inputs. Keep [Q001](../research/questions/Q001.md) separate.
4. Record ordinary and Lean results separately. Check stable implications with separate build output, one Lean worker, declaration readback, axioms and kernel replay. Any bounded failure is UNKNOWN.
