# Counting the agreements needed before a return

14 December 2026 · [Issue 127](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/127) · base `fdabda5b1bfa1754daa4629db94495b79ef9111b`

## Plan before implementation

The target is [C016](../research/claims/C016.md) at n = 1 in [closed λβ](../research/problem.md). The [previous construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d36c54f2fb26fd560929afb01ebff7f9cc478d2f/notes/label-fibers.md#6-a-single-classifier-with-two-different-pairs-of-maps) gives both kinds of maps separately. The pair correct on all inputs as to range misses one of the two distinguished data. Test the same pair on both data first, then on the whole data range.

1. Start from [A017](../research/approaches/A017.md) and [A080](finite-return.md#4-testing-a-guard-that-can-stop-at-a-finite-list). Use [A026](../research/approaches/A026.md) to track when a choice of a target has actually been made. Give unresolved searches distinct last arguments. Can a first contradictory label comparison force an earlier one?
2. Check what the proof must expose in the literal list. Separate the links on the two distinguished data from those needed on arbitrary data. Check joins of intermediate arguments, sharing in parallel reduction and [A027](../research/approaches/A027.md). Test active and inactive requests, coincident targets, and the example using its own row in A080.
3. Try to close the induction or find a counterexample. Test whether any obstruction persists with different classifiers or maps. Check all fixed classes and reversal on all closed inputs for any proposed solution, including off-image inputs and unsolvables. Keep [Q001](../research/questions/Q001.md) separate.
4. Formalize stable implications with isolated output and one Lean worker. Check actual statements, axioms and kernel replay. Record the ordinary assumptions and controls. A bounded miss remains UNKNOWN.
