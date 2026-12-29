# Fixedness before choosing a code

28 December 2026 · S28 · [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8144131104) · [Q001](../../research/questions/Q001.md), [C021](../../research/claims/C021.md), [A019](../../research/approaches/A019.md) · Input 0a6150eb4a42a319a9fdc12347564047fb71721c on base 2d6fe3160a8816a06a16f183d0a870122a509a89 · Exploratory outline

## Exact test

Use every finite closed untyped term modulo β. No η, normality or uniform representative choice. In the [previous construction](../codes28/wait.md) the relation on code inputs can identify two terms because their predecessors already have equal codes. The equation alone permits both intended outcomes for the two proposed answers. Can we remove the dependence on arbitrary unclassified inputs by requiring an actual certificate of fixedness *before* admitting a fallback row?

Keep separate questions for the previous list and for the change. First try to defeat descent in the old list with a literal early meeting and a late answer. For the new list test whether a nontrivial equality of codes can lie over a nonfixed value. Apply the smaller-endpoint property of C021 only to literal list syntax. Track the fate of a comparison with an unexposed print. Try an arbitrary link whose two labels land at an already fixed value. Check what happens when the source class is fixed by accident rather than by a declared label. Test also the extreme policy assigning the wrong class to a known fixed term.

## Route to a count

Enumerate verified fixed points on syntax. Require the programs computing the links to terminate on every level, including unsuccessful trials. Use the same recursive index in the tests and the terms installed. Show that every fixed point receives a code and, for the finite policy, a designated answer. Then prove or falsify separation independently. Without separation the upper bound alone need not give any new size. A change to the list changes the operator. A proof about a subjoin cannot assume that combining it with a different spelling preserves its size or time. Independent tests include direct comparisons, infinitely many distinct histories, and the risk of a hidden inverse assumption. Use Lean on identified critical implications, with ordinary construction assumptions visible.
