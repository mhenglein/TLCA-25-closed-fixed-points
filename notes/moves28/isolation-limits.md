# Which hypothesis is essential?

28 December 2026 · [Proof](isolation.md) · [Review](../../reviews/moves28/isolation.md) · [Archive](../../results/moves28/isolation)

## Relation to earlier work

[Rewired proofs §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/rewired-proofs.md) already give an ordinary decision procedure for the single class Z on the promise X = Ω X, via arity zero. The literal Ω masking calculation appears in its §2. Section 6 gives strong consequences for periodic inputs and uniform families, including a common displayed arity under the stated hypotheses. See also [the choice application](../route-c-transversals.md). The archived argument is at the linked pin, outside the base checkout.

This work does not reprove the full decision or arity classification. It tests a different premise. One specialization hitting Z and one inert periodic reading force **open** equality with Z. The guarded call criterion works for any F,H,t regardless of whether all observed terms are Ω-fixed and without assuming a finite fixed set. It gives the explicit missed family and separation of the sequence when the relevant open equality fails. These are formal consequences of the specialization lemma, the existing [guard proof](../../formal/FrontierResearch/FiniteSections/Guard.lean) and the [collision argument](../../formal/FrontierResearch/FiniteSections/Live.lean).

## Falsification and repairs

* **Dropping the inert reading.** The open term z Z specializes to Z at I. It is not Z openly. Its free head persists. This falsifies unrestricted reflection from a single arbitrary substitution. By contrast, the single substitution Ω I I itself reaching Z already supplies a periodic reading.
* **A nonconstant family.** Let S = λd p.Ω (d d p). Then S S t is Ω-fixed. Two distinct markers give inequivalent outputs by [Relevant.solutionInj](../../formal/FrontierResearch/Relevant.lean). This confirms that the promise of periodicity alone permits variation. The family must miss Z by the new test.
* **No restriction to an occurrence at the root.** The initial UntypedBare reading left arbitrary contexts open. [The repaired abstraction](Bare12.md) supersedes that line. For every M(z) take U = λz.M(z). U t = M(t) by β at all inputs, and the fresh open application reduces back to M. The theorem named `etaOpen` only performs this β calculation. The archive preserves the first verdict.
* **Operator ambiguity.** The first BareSeparation probe used the identity instead of the literal Ω. In that case every term is fixed and its analogous distinguished solution equals Ω. This is a separate control. The simulator discussion in that archive was not formalized and is not used. LiteralBare returns to δ δ.
* **A real limitation.** Let R = Ω (I I). Then R I reduces in one parallel round to Ω I I which is not *literally* R t for any t. In addition I (Ω f) can expose an Ω application from the operator text. The exposure alone does not identify a substituted copy of the input. This control uses a small reducible payload. It disproves literal preservation for an arbitrary changing reference, leaving open which suitably tracked versions work for a particular printer.

The isolated test can reject many proposed encodings of two answers. A closer finite construction still has to recognize an arbitrary closed solution in the presence of its own list links. [The next question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8167684193) separates a free seed from a closed recursive child. No transfer from the arity procedure to that operator is assumed.
