# Which restrictions come from closed programs?

29 December 2026 · [Result](selector.md) · [Review](../../reviews/moves28/selector.md) · [Replay](selector-replay.md)

## A control with exactly two classes

This is an external function on β-classes. It does **not** solve [the approved problem](../../research/problem.md). The control tests whether the selector axioms plus row structure imply infinitude without using definability. See [the original independent analysis](../../results/moves28/selector/PickRule-archive.json).

Let z be any P(z)-fixed class, for instance Z in [the proof](selector.md). There are infinitely many fixed classes for each W(z,y). In the lambda body the displayed a in Ω a is under two application nodes whose operators cannot become lambdas. The protected path of [Address](../../formal/FrontierResearch/Address.lean) is left then right. This applies also to W(z,z) = P(z). `Protect` proves the literal row results and `Corr` checks the correspondence independently, including β-congruence for an external selector.

Take a second class d fixed by P(z), different from z. At W(z,z) choose z and at W(z,d) choose d. These values are valid because W(z,y) y = P(z) y. At each remaining W(z,y) choose some fixed class other than y, possible by infinitude. At operators outside this family choose the Curry value. The row kernel makes the definition unambiguous. For instance one can use the least eligible representative in a fixed enumeration of raw closed terms as a mathematical specification without assuming a decision procedure.

The induced map T fixes exactly z and d. The same two-way correspondence gives precisely two fixed classes for the external map X ↦ W(z,h(X)). This control is compatible with T being injective. Membership in the row image, non-equality and the choice of a valid alternative are set-theoretic conditions here. No closed program for the rule is supplied. Nor does the example prove that no such program exists. A syntactic argument is needed.

An early independent attempt to cancel from a shared fixed point did not succeed. [The proof](selector.md) resolves it by reading the two lists in both directions and using T z = z. This advances the cancellation result while leaving the external control intact.

## A possible omitted class

The [second control](../../results/moves28/selector/Picked-archive.json) uses the different anchor z₀ = point (λz.point (P(z))) with Curry's point. Test

```text
U(z) = λr t.Ω (r r t) L(z,r r t,r r t)
B(t) = U(z₀) U(z₀) t .
```

Every B(t) is fixed at P(z₀). Does it lie outside the image of y ↦ point (W(z₀,y))? If a collision is assumed, the two Ω heads cancel and yield the old-value or printed-literal descent. In the case y = B(t) modulo β the old value can be y itself. That comparison alone gives no contradiction, since the assumed equality may have used conversion before the comparison. A strictly smaller endpoint for the two old values need not be a smaller endpoint for the initial collision. `Picked5` records precisely the available conclusion. Separation and omission for this test remain **unknown**. It uses a different anchor from the explicit Z in the positive result.

## Boundary of the result

The successful family is for Curry at the displayed Z. The general correspondence holds for any h satisfying the closed selector law with h(P(z)) = z. An arbitrary closed operator need not be of this form. In particular there is no reduction here from an arbitrary pair of distinct fixed points to a copy of these rows, and no global finite classification. [The follow-up](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8168891656) asks for infinitude uniformly in the choice program.
