# Hiding a reading behind a term with no abstraction reduct

27 December 2026 · [Checked structural lemmas](Blocked.md) · [Q001](../../research/questions/Q001.md)

## Why try it

The construction in [Two readers](construction.md) retains its programs. To reduce the count, one might identify programs giving the same visible answer, then bury each surviving answer in an application from which no closed term can recover it. The previous [three-input test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dde4abed7877944bdc96303978318f77dbe41b08/notes/wave27/example/diagonal-application.md) concerned a definable return into the simultaneous image. Here there need be no return or reader at all.

## An obstruction with no decoder hypothesis

Call a term a zero if it has no abstraction reduct. A path is a finite word in left and right. At each step require an application whose **operator** is a zero and follow the indicated child. Finish at a closed subterm. Start at two closed terms, using the same path but allowing all other syntax to differ. Suppose the terminal subterms are the special and default answer of one coordinate from [Paired spectrum](../resolution/paired-spectrum.md). If a closed observation of two points on complete histories of F gives the two starting terms, F has infinitely many fixed classes.

This combines the [older hidden-argument argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/guarded-observations.md#5-tests-of-the-implication) with the stronger [separation for these installations](../resolution/guarded-representations.md#3-what-happens-under-the-list-binder). Here are the exact hypotheses. A collision of the long-seed map gives an extended common descendant of the indicated closed observations by §4 there. Use single β contractions or single seed changes as steps. Such a step preserves the property of having no abstraction reduct, since the finite views preserved by the changes include one binder over an arbitrary hole. At an application with a zero operator the step can be only in one child. A root β step and a root change of a mixed seed would each require a literal abstraction as operator. Thus in either history the designated child remains present throughout, even though its siblings may change. The endpoint would contain a common extended descendant of the two bare answers at the same path, excluded by §3. Hence the long-seed map is injective. This is an ordinary use of the earlier results.

In [Blocked](Blocked.md), `Local` states the two step hypotheses on closed terms. `trace` follows a path through a finite sequence. `buried` proves that absence of a common endpoint passes along any such path. The file assumes separation at the terminal terms and does not formalize the long-seed argument.

## A finite list of decoders' targets

For any finite list of pairs of β-inequivalent closed terms there exists **one** zero z such that x ↦ z x is injective on all closed classes and no closed program takes **any two** such wrapped inputs to the two outputs of any listed pair in the indicated order.

Use [Equations.shield](../../formal/FrontierResearch/Equations.lean) for the list augmented by the pair Ω and λx.Ω x. As in [AxisWeight.Guard](../../formal/FrontierResearch/AxisWeight/Guard.lean) this forces z to have no abstraction reduct. The equations z x = z y then imply x = y by confluence. In the closed applicative congruence with z identified with λx.I, every z x agrees with every z y. The original targets stay separated by the shielding property. A closed program taking the two wrapped inputs to a prohibited pair would contradict that separation. See `unavailable`. This extends the two specified-input check in `hidden` to arbitrary inputs and a finite menu of prohibited outputs.

In particular list both orders of the answer pairs at each coordinate and both orders of the two visible Church pairs. Then the earlier path argument applies to the wrapped **single-coordinate answers**, yet no closed observation of any two wrapped inputs recovers either of the prescribed splits. We have excluded the hope that failure of these decoders alone protects a finite count. No argument here handles arbitrary encodings whose application boundaries can contract. The [packed-list test](codes.md) treats one such separate case.
