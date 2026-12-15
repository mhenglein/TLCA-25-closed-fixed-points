# Review of the decision from a join

15 December 2026 · [Proof](../notes/bare-decision.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725645668) · base `459bbc157eeb0c94124105e0e25c13067e5c6f51`

Ordinary mathematics and bounded controls. No formal changes.

## Independent review

* A first reader checked the local test and found a counterexample to uniqueness. The push for (λx.Δ x) Δ and the next push both have the required components. The revised proof tracks the unique rank whose length grows without bound, only under the positive assumption and only on a late suffix. The reader checked both rows, the matching in §2, tensor powers and the product bound including the period extension.
* A second reader checked §4 and the closed-to-open implication. The graph uses **one edge** for a stationary match. This is explicit in the revised wording. Specializing at L alone cannot lift equality to a normal form with free variables. The additional productivity in (7) is used separately for each of the two argument expressions. The same reader checked the positive period at Ω and the applications of A133, A139 and C013.
* A third reader inspected the local test, graph algorithm, application positions, de Bruijn samples, numerical evidence and the active rank failure. The ten term examples exercise nine one-vertex graphs and one unavailable row condition. Two separate abstract graph controls were added to exercise propagation and a reachable cycle before the relevant edge.
* The proposed alternative of using a single head step per layer to infer equal successive operators and operands was withdrawn. Internal reductions in a common reduct may skip layers. For any finite L, simultaneous joining of L+1 successive tails does give arbitrarily late intervals of that length of matching component classes under this extra single-root-step hypothesis. Expose as many f heads as desired in the join, then strip its maximal f prefix. Exact weak head factorization on every side takes that many steps, since the next application has an abstraction operator and the restricted suffix cannot remove it. This does not imply a uniform tail. No part of the decision theorem uses that inference.

## Controls

Run `python3.12 -B experiments/bare-decision/trace.py` with Python 3.12.4 from the checkout root. The [script](../experiments/bare-decision/trace.py) compares the [saved output](../results/bare-decision/trace.json). No random seed or external data. SHA-256 for the script, then the saved output, is given below. Other sources are unchanged from the base.

    1f3d25fd2696c761af61484caa14efd90fae21051203683b391f3db089d88a66
    f81a8127b2d181801c3e155d6fee557f1257301ac7d7aa632bfdd0aebb4a408b

* For h = 0,…,25, both rows, the machine recognized 312 positive instances at j = 0,…,5. The independent path check uses de Bruijn contraction compared with fresh names to reach the exact two halves. It takes 20,930 steps across the displayed prefixes and the final components. The h = 25 case exhausts the shorter three-layer budget. The four-layer test succeeds. In a different family 754 tests checked the onset exactly from the literal prefix. The wrapping example reached 26 good calls in a single layer. The late example had pattern 0,0,0,1 in both rows.
* For each row, compare the two inverse maps with the actual words for D, I D, Δ (λx.Δ x) and a direct negative control with a nonnormal argument. This last control V V Ω uses V = λd t.B(d d t). Its level-zero setup stores Ω and its other setup push has positive level, excluding a good push at every layer. The two cases in §4 add the active copying tests. Across the ten examples the 1,466 pairs of word equations hold. The local observation at layer 540 in the failing case cannot by itself exclude eventual success. The proof uses the other representative.
* In the ambiguity control, contracting just one P gave only one stationary parsing. Contracting all three gives the four parses claimed. The separate abstract graphs create a new offset and carry it through a second edge to a stationary match. Adding a loop before creation changes the decision to inconclusive. The extra loop has two letter blocks and contributes one edge. These are finite graph inputs with no asserted term realization.
* For h = 0,…,13, three families with h prefixed layers gave agreement at 525 tested indices between the open and closed applications of the same abstraction. This samples the equality of indices, without enumerating all positive period proofs.

Machine setup runs have a cap of 50,000 visits per segment. The positive path control bounds its final normalization by 3,000 accumulated steps. The product test requires dK below 1,600, and the graph check stops above 100 vertices. Reaching an experimental cap leaves that check unknown. None was reached. Budget failure in the four-layer half test has the separate mathematical justification of §1. The experiment checks only p = 1 and does not implement a general proof search. No bounded observation establishes a universal count.
