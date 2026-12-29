# Review of the new binders and whole-program inference

28 December 2026 · [Question](../../notes/interior28/visible-plan.md) · [Argument](../../notes/interior28/visible.md) · [Checks](../../notes/interior28/visible-replay.md)

## Two independent tests

1. **The unrestricted stamp rule fails.** [BinderBad](../../notes/interior28/BinderBad.md) uses only the ordinary constructors and the one-sided rule `made`. When x=Zᵢ f is lifted under a binder h, it can compare with f h. Thus after either S or B the right term need not be the same constructor on a lifted payload. The separate BinderShift test proves cancellation when both sides already have lifted shape in its auxiliary relation. That extra premise is exactly what cannot be assumed. The controls use a simplified comparison with trivial absence. The parent repeated both counterexamples in the actual relation with x=Zᵢ I, hence even closure on the left would be insufficient. The final proof avoids cancellation here by requiring the payload on the **left** of a protected display to be normal and closed. Inspect `Clash.clean`, `noCore`, `Clash.grows` and `Near.visible`. The latter two handle both new binders without a lift premise on the right.
2. **The late test needs cofinal visibility.** [BlindLit3](../../notes/interior28/BlindLit3.md) derives that conclusion given the precise cofinal calculation. Normal halves alone are insufficient to apply the lit constructors. Their self-application reaches a binder after one step, then the whole application to a stamp reaches the free head. The conditional test uses the given cofinal witness even after reducing inside a half. The parent combined the actual `cofinal` with the original visibility transfer in `litStage` and `recoverVisible`.

## Final implication checks by the integrator

The two controls do not certify every use of a decoder or the full statement about arbitrary programs. In [HaloFinal](../../notes/interior28/HaloFinal.md) recheck the following dependencies.

* The forward direction of `named` first uses `matchAt` on a common X. The free name has only been prepared. Replacing it by a variable without justification would use η. The proof uses `displayShort` and `displayAway` separately. The reverse implication just uses the explicit advances and congruence. A single observed point has the distinct constant-program witness of `oneProbeInsufficient`.
* The counterexample to normality in `notNF` uses absence of a **normal form**, not merely a visible redex in the source. It uses cofinality again.
* The cover is an explicit hypothesis in `single`, `coveredPoint` and `openNamed`. `noCover` negates it from unbounded witnesses, and has no implication to an infinite count without the ordinary root-cover result. D is the same at the two times in `Moves`; it can change at different lower bounds. The second time need not have another pair of deep observations.
* The formal operator family still needs `Supplies`. See [the decoder audit](certificates.md) for what `Keyed.checked` proves. The constant default examples need no unproved decoder premise.

These tests exclude a class of finite examples and give an obstruction to advancing a late observation. They do not prove that all finite examples with two classes must have a fixed value of this type or a moving observation.
