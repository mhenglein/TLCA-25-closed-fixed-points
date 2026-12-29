# Which hypothesis is doing the work?

29 December 2026 · [Proof](once.md) · [Reviews](../../reviews/moves28/once.md) · [Replay](once-replay.md)

## Data, proof and program

The generated equation on closed values at each a is the same in [the repeated list](twin.md) and the one-print list. This means their equality kernels on **separate** inputs coincide for each fixed a. There is no equality between those two output programs assumed or proved here. Their reduction histories differ in precisely the part used by the comparison.

* The [W35 construction](arc.md) feeds one old value to the back print inside a lambda and another old value to the back outside. The inside occurrence there uses a positive index. The old values both happen to be equal to z, which shows why an assumption on forward contacts is stronger than the equality kernel.
* In the present table, the last pair of items inside the two waiting lambdas cannot rely on a positive-index print of z. Both bodies can still expand indefinitely. The argument uses finiteness of the two reductions to the chosen endpoint and separation from the opposite front. No bound on how many advances occur is needed.
* The [earlier audit](../../results/moves28/arc/OneLink-archive.json) tried an I,I tail and used the old two-list test. Its warning remains appropriate for that test. The stronger lemma `Last.listLess` also applies to an I,I tail if both old values differ from I and the opposite fronts. The checked specialization here uses a,a, so it needs no extra exclusion of I.

The `Line.Table` interface expresses compatibility of the constructed row with substitution. It does not imply Sync. The proof of Sync for this table has no selector assumptions. The final fixed-point theorem uses the selector law on closed arguments. The Curry selector in [Sail9](Sail9.md) supplies a concrete instance. There is no quantification over arbitrary operators h failing that law.

## What is left

A single exceptional print is insufficient for the proposed finite construction. Arbitrary repeated prints are still open. In the repeated implementation the known unbounded cost witnesses satisfy the right equations but need not be literal raw programs at the same parameter. Is there a way to control cross-contacts at those particular inputs? No conclusion about a general finite nonsingleton is inferred.
