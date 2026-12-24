# Does an erased operand break the transfer?

24 December 2026. [Review scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8034111228).
The ordinary proof under review is at [fb1898b](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/fb1898b0a75af66649ad063bf440d0065a7d7314/notes/resolution).
An independent Astra 6.3 review considered copying, erasure, stacked
marks and local binders. This note records the checked part of that
review and a reproducible finite test.

## An example where literal equality fails

Write I = λx.x. Take distinct free u and v. For a bracket [A | s],
read A for the actual term and s for the formal expression. Consider

    [λz.I | v] (I u).

Contracting the argument first and then consuming it gives [I | v u].
Consuming it first gives [I | v (I u)]. The actual operand has no
residual, so the two results differ literally. Their formal expressions
agree by β. Simply forgetting the argument would give v in place of
v u. Both are different normal forms. This example tests
[rule (2)](../consuming-binders.md) locally. Its marked lambda is
solvable, so this is deliberately a test of the rule before imposing
the extra unsolvability hypothesis in the application.

## Where the proof needs this distinction

1. A marked lambda that consumes an operand keeps its formal application.
   Every bracket immediately around the lambda moves out together.
   A bracket already around the whole redex keeps its existing reading.
   If a mark originally depends on a local binder, keep the binder in
   the formal application even when an actual erasure removes that
   dependency. For example, inside λy.[Ω ((λb.I) y) | v y] the actual
   expression can lose y, but the reading still uses it.
2. Compare corresponding **outermost** sites point by point. Renaming,
   substitution and appending a formal argument preserve β-equality
   there. An actual step wholly inside a site keeps that site's stored
   expression. This accounts for a projected step disappearing on the
   actual side. One cannot cancel an arbitrary enclosing context to
   deduce the comparison of individual sites. The context (λz.I) v
   already forgets its input.
3. In the [composition argument](../overlapping-guards.md), the
   projection of work internal to a middle cut stays internal to
   surviving copies of that cut. The exterior schedules agree after
   ignoring this internal work. At each outermost middle site one
   must retain the formal reading of the entire region. Substitution
   of the earlier rows into the later rows then compares readings at
   the same surviving sites. The last composite uses the disjoint
   cuts. Equality of the outer outputs alone would be insufficient.

The review found no counterexample to this pointwise argument or to
the [cover equivalence](../cover-test.md) under its collision
hypothesis. The ordinary review also checked how the projection of
internal work yields matching exterior schedules. The Lean test
assumes those schedules and does not establish that correspondence.

## Independent finite check

Run from the repository root with Python 3.12.5 and assertions enabled.

    python3.12 -IB experiments/resolution/guard_squares.py

The [test](../../../experiments/resolution/guard_squares.py) uses
de Bruijn indices and distinct labels on selected old redexes.
Assign each label to neither set, one of the two sets, or both. For
each ordered pair develop the sets in both orders and compare both
outcomes with developing the union. Compare the actual terms, the
remaining labels with their locations, and the mark layout with
the normalized readings at the outermost marks. Also compare
the normalized formal term in the two orders with its initial value.

| Input | Ordered pairs | Pairs with different literal decorations |
| --- | ---: | ---: |
| Stacked marks, erasure, copy and shift | 256 | 64 |
| Absorbed operand and nested growth | 4,096 | 2,176 |
| Local binders and unequal copies | 1,024 | 256 |
| Total | 5,376 | 2,496 |

All comparisons specified above passed. The separate negative
control detects the lost application in the opening example.
The counts are for three finite inputs and the formal readings
used here normalize. They do not establish the general residual
identities or normalization of arbitrary readings.

## Temporary Lean test

GrowingTrace.lean, SHA-256
6bc671a8c5ce6cace36403b54714e28111e0fff28268676547e7ee63eaebc4b7.
Two runs of Lean 4.33.1 from formal/ using lake env lean --stdin
with the existing FrontierResearch import passed. Geometry.Run.sync
preserves the comparison of frames along two given runs on a shared
event list. Geometry.Step.reads checks reduction of each reading for
a step. Both report propext and Quot.sound. These tests assume the
runs and their event lists. They do not construct the required
residual grid or prove a count.

The next questions are whether the cover must exist in the finite
nonunique case and how many solutions a system with unsolvable
right sides can have.
