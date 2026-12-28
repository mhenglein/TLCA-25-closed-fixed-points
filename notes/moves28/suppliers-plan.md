# Can the same two observations conceal different numbers of suppliers?

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8164843360) · [Supplier test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8164958348) · [Original keys](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8165049146) · [Results](suppliers.md)

Use the [approved question](../../research/problem.md) and [the closed-probe theorem](../keys28/probes.md) at c30de2bbb679598510ea36fd2bc501a3ac8cf66f. Its observation laws permit only one periodic tuple. The missing implication under examination is the step from tuple count to total count. This is separate from changing the number of tuples or producing a finite count greater than one.

1. Test the simplest apparent counterexample to supplier uniqueness, expanding D to λt.D t. Check if D reaches an abstraction before using it as a witness.
2. Keep the two actions and every available pair. Change the closed probes by adding a selector. Require one term to recover a hidden value and a construction that transfers all positive periods of any given B. First try an arbitrary input with no known encoding, since it might supply additional fixed points. Prove surjectivity on each periodic part. A solution only for a chosen family fails this test.
3. Go back to the original probes. Test whether a syntactically varying label or an occurrence erased under a binder can defeat reflection of a [root-active cover](../resolution/root-cover.md) through a zero. Generalize only if the proof treats arbitrary reductions in the probe. Stop on a failed transfer or a bounded number of unsuccessful proposals.
4. Isolate the ordinary dependency linking a collision to existence of a cover. Check the subsequent implication in Lean with the cover explicit. Keep this separate from solving for the actual number of suppliers of the K28 default. The moving shift and varying-tag tests in the same question have separate evidence.

The shared definitions, ledger and library are unchanged. No publication changes.
