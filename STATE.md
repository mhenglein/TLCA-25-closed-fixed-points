# Current state

[Q001](research/questions/Q001.md) remains open. [C001](research/claims/C001.md) proves nonemptiness, countability and the examples of sizes 1 and ℵ₀. The target declaration is a proposition, with no proof of the general dichotomy.

* [Issue 1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/1) integrated at f9ada67. See the [literature](sources/README.md).
* [Issue 2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/2), Codex TLCA25, base f9ada67. Lean 4.33.1 replay and 39 exact theorem audits passed at 8beff67.

Next test whether distinct fixed points can be separated by following one head computation. The unresolved case has no normalizing point.

Issue 2 integrated at 08c1079 with 43 audited theorems including the quotient statements. Fresh checkout and kernel replay passed. [A002](research/approaches/A002.md) records a failed inference from disjointness. Its general question remains open.
