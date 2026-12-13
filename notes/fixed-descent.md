# Two fixed points and changes in a common reduct

13 December 2026 · TLCA-25-fixed-descent · [issue 71](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/71) · base 897d3d3b0372f5d47150857e01dcd9bf8894c05b

## Route before the checks

Take [Q001](../research/questions/Q001.md) in pure β. Keep the closed solutions untyped. Suppose X,Y are two solutions, with different β-classes. Use the tagged points of [C004](../research/claims/C004.md) and the two substitutions in [C012](../research/claims/C012.md). At a collision, insert X on the left axis and Y on the right axis. Follow each *other* marked seed into any desired representative of X or Y by confluence. Cut these two histories separately. Compare the mixed result from both sides. Seek conditions under which it cannot have a common reduct. Test the difference between a new copy of a closed term and a descendant of a marked site.

Check the proposed criterion on a protected use of a bound variable with an arbitrary closed generator alongside. Try the stronger claim that any two inequivalent solutions suffice. Test [C022](../research/claims/C022.md) on the actual canonical tags. Separate this from the effect of applying a compiler, which can change the family of solutions under test. Check the constant and identity cases and the order-three transfer. Prove the stable implications in a separate Lean module and test literal endpoints independently. Bounded failures are UNKNOWN. Keep the general claim open unless every case is covered.
