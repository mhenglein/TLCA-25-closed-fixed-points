# Review of Absorbing the diagonal and counting all solutions

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829409052) · [Note](../notes/diagonal-absorption.md)

Two read-only reviewers checked overlapping parts of the argument.

* The first checked §§1–3, including the application with zero operator and arbitrary background, the half-finished swap, the unreduced nonmonochromatic repeated branch, and the specialization argument for projections. A different variable at the head would allow a constant result on arbitrary tuples, contradicting finite propagation of possibilities over one output. This step needs the observation before restricting to solutions.
* The second checked §§3–5, assuming the tree projection. A single blocking representative on a cycle suffices. The minimum over all spellings of the tag, taken independently at each vertex and layer, is essential to charge the forced rounds even with arbitrary simultaneous reductions in the tag. The reviewer questioned a second proposed proof for words using different tag updates at different vertices. The revised note uses only the uniform update with period r times the length, so the comparison induction still allows different rows.
* The author used Lean stdin to check both budget bounds and strict descent for any tree, including unfinished reductions under the remaining head binder. No new formal source files. The larger argument, including use of the delay and the claim about all exact periods, has not been checked by Lean.

Limit of the result — neither finiteness of the set of solutions nor possession of the two open axes is known to give (3) on a cycle. The proof rules out a specified source of finite counts, leaving the unrestricted spectrum open.
