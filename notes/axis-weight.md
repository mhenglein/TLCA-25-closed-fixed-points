# Testing the selected feedback rule with two entries

14 December 2026 · [issue 130](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/130) · base `f5db3b5a664d4cc836ae257094bc1d00fe4c83d9`

## Plan before implementation

For [C016](../research/claims/C016.md) at n = 1 consider the [A095 construction](anchor-rows.md) and arbitrary priorities, first at its two symmetric blocks and then with every input selected. Use [closed untyped λβ](../research/problem.md). Keep [Q001](../research/questions/Q001.md) separate.

1. Vary a parameter t at two different anchors. Insert a second entry comparing t on the current datum and on the chosen anchor. Use the [two-entry calculation](../research/approaches/A054.md) or an integer weight on the literal stages. Check both one-entry reductions and exclusion from the ordinary image when both entries differ from the diagonal label.
2. Apply [the feedback test](../formal/FrontierResearch/AnchorRows/Feedback.lean) to the two families. Determine every selected solution, including arbitrary inputs with no normal form. Test identical and distinct parameters and the intersection at a constant. Check whether extra solutions off the selected data are required. Compare with [the two-map test](../research/approaches/A095.md#varying-two-maps-separately).
3. Separate the list hypotheses from those of the general problem. Test controls with one selected anchor, a collapsed kernel and arbitrary closed operations. Seek an extension to every exact classifier or an alternative construction. Record any remaining gap.
4. Formalize the stable argument with a separate build, one Lean worker, statement and axiom checks and kernel replay. Separate ordinary and Lean results. Any bounded failure is UNKNOWN.
