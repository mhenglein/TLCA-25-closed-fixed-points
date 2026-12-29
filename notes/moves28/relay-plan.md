# Can two genuine early labels branch from a single term?

29 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8171515036) · [Local result](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8171678250) · [Proof](relay.md) · [Limits](relay-limits.md)

Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent `efa129560d7e5ea663e4bb4ce69ce80374a12f2e`, draft #196. Parent writes only additional moves28 files. Preserve the formal library, problem, ledgers and publication freeze.

The [previous proof](display.md) gives a finite set of possible early packet labels at every term equal to Ω with two arguments. It uses the pending operator only through the packet test. The [other field investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8171310933) compares actual endpoints with its constructed zero. Here we need to distinguish genuine program occurrences from a weaker observation at the same endpoint.

1. Try to make one term exhibit any finite list of earlier labels while retaining the same β-class. The first attempted construction passes the first field of a packet to another program and overwrites its label.
2. Keep the actual reduction of the operator in the two-step raw call. Check uniqueness for comparable endpoints before considering two branches from a common source.
3. On branches compare the two weak-head paths, then lift the earlier input to a free variable. Prove that the later cut must occur before this variable is queried. Look for an exact converse with an explicit term, and check that no η equation is used.
4. Distinguish an open test at a common source from an arbitrary equality witnessed at a common reduct. Test whether any remaining interpolation question has already been resolved by the one-label construction.

Stop at a proof, counterexample or five to eight unresolved versions. Preserve the original and corrected inputs, independently review the direction of each reduction and replay in a clean checkout.
