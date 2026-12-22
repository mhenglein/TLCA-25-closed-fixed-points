# Is there a dispensable site at address zero?

22 December 2026 · [Simultaneous substitutions §8](literal.md#8-literal-surrounding-fields) · [The original reader](reader.md)

**Result.** The installed-input contract allows both answers to (Z), even with every application of the numerical program guarded by `t I`. The two sides can give opposite answers within one installation. With the extra requirement of a closed output already at a free generator argument, **(Z) always holds**. The numerical recipe can be implemented with p and q unused in the decoder. Any such implementation satisfies (Z). The weaker contract on installed values permits implementations that actively demand both arguments. Nothing here changes a decoder of an already fixed operator.

## What was specified

Use [Meeting prefix §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#L17-L43) and [Nested cuts §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md#L108-L120). At free p,q,t the raw template is B¹⁰[R], with R = t I T p q t I. The closed normal T may differ between sides. At p=f, q=g, t=tⱼ=λh.h I … I with j+1 operands, its required output before the last I is the closed normal Aᵧ=λi.Ŷ, guarding every application of Y=Bᴺ[x] by i. Thus R →* Y =β S by fixedness and the front/back link. This uses no separation.

The [earlier syntax](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f728562dab70ffe135bbec396d8f210110854d67/notes/normal-inputs.md#L109-L117) permits programs using p,q,t. The [padding repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7818388034) and [first formulation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5e1d82a99cccc57a571ef7e2dec5c6a1b537b55d/notes/nested-cuts.md#L110-L118) keep p,q free in the ten templates for normality. This is a syntactic condition before installation. [Graph list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/graph-list.md#L65-L76) makes the subsequent installation explicit. Most directly, [comment 7923186578](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7923186578) separates complete program guards from open calculation of the closed answer and treats these as additional hypotheses. [The later handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7923719038) preserves that qualification.

Test [the condition in §8](literal.md#the-address-zero-condition) on either side. Replace a nonempty antichain of subterms of T or the trailing p,q,t arguments of R by c-headed stacks. One closed N must restore each original part by forward β at its local names. At c=Ω and installed f,g,t₀ the damaged R must be β-equal to S. This is (Z).

If at q=g the open calculation at free p has **any p-free reduct**, replace the external p by c p. Choose N=I. Substituting Ω f or f for p gives the very same reduct. The q case is symmetric. This covers the ordinary numerical implementation ignoring either argument.

Even asking for a fully guarded output λi.Ŷ′ at free p,q while allowing them to occur in Y′ forces the closed answer. Substituting normal f,g there creates no redex since every application has head i. Any inserted generator contains applications with a different, locally bound head. This normal form could not be the required fully guarded Aᵧ. Uniqueness of normal forms therefore excludes any surviving p or q.

## A decoder forbidding every cut

Write I=λu.u, J=λu v.u v, C=λu v w.u w (v w), K=λu v.u and Aₙ=λx₁ … xₙ.I. For the actual generators put

    F₆(p) = p A₆ I I I I I           G₇(q) = q A₇ I I I.

F₆(f) →* A₆ A₆ I I I X Y →* I. G₇(g) →* A₇ A₇ I I X′ Y′ Z′ W′ →* I. The seventh operand comes from the extra G(t) in g. No print is evaluated. Let Lₑ be the closed numerical program for this side at index e, taking tⱼ to Aᵧ. Use

    L = λp q t. F₆(p) (G₇(q) (t I (Lₑ t)))
    U = the four-operator Church tree of (C I I I (K I I)) compile(L)
    E = λw. w J I I I (w J C K I p q t)
    W = E U
    T₋ = λp q t. guardₜ(W).

Here U is local data, distinct from the installed Q. Write its tree as λj s k i.tree, using j at a fork and s,k,i at the three leaf kinds. Use the [forward compiler](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/formal/FrontierResearch/Generator.lean#L52-L79). The guard descends through binders, replacing each application a b by (t I) a⁺ b⁺, with fresh binder names. T₋ is closed normal. At the numeral, tⱼ I →* I releases all guards. E U uses U twice, returning L p q t after the first traversal returns I and the second decodes. The probes now give the required output.

**Strictness proof.** A cut filled by Ω cannot supply a binder, regardless of its stack or later substitution. Damage to the initial binders or supplied t blocks immediately on the binder spine or the outer guard. With t intact, release every undamaged guard. Damage to the guard head, either node of its I, or a new left prefix makes that entire application an Ω-headed stack after reduction. Here j+1 ≥ 1 matters for a cut inside I. Other damage passes to the corresponding original child. Absorbing any nested damage this way leaves at least one blocked position in W or its p,q supplies.

1. With the continuation pending, the first traversal tests the whole syntax of U. At a leaf the supplied I acts on the continuation. At a node J A B v →* A B v, testing A then B. This visits every application prefix, leaf, code binder and node of the first J and three identities. All leaf kinds occur.
2. The second traversal tests its own w spine, J,C,K,I. The prefix C I I I (K I I) on the compiled term forces both branches of C, both occurrences of its last parameter, and the body of K. The discarded leaf of K was tested in the shared U on the first pass. This is the [two-traversal argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/return-components.md#L33-L38) without a recursive exception.
3. Only the p,q,t children of the second w spine or the external p,q can remain damaged. Decode the intact compiled term to L before using the arguments. The three successive probes F₆, G₇ and t I force them all, including the independent inner t.

Until the first demanded damaged position the ordinary weak head steps are unchanged, since substitution only carries or copies an uninspected mask. At that first position evaluation blocks. For step 3 one may first take the indicated forward reduct. By [weak head factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/formal/FrontierResearch/WeakHead.lean#L283-L291) and confluence a binder reduct is impossible. S has one. This excludes every nonempty simultaneous cut even without the restoration condition. It works at every numeral.

## A decoder admitting exactly the extra identity sites

Take T₊=λp q t.guardₜ((λu.W) I), u fresh. This still forces both generator arguments. Replace that last inner I by c I, or its body v by c v. N=I restores the literal syntax at free local names. At a numeral the unused argument disappears even at free c. A cut in this extra guard, the new application prefixes or the new binder blocks before W, and a cut surviving inside W blocks by the preceding proof. This proves (Z). Every other site is required by the outer guard, the binder or the preceding proof.

For each choice of signs for the two sides, use the original [installation algorithm](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md#L116-L118). From e one writes both finite numerical simulators, the protected templates above and hence that installation's f,g,F,S,Q,P without running e. Apply program recursion to the original schedule reading those terms, with side and address as inputs. This retains the certificates, defaults and padding rule. Comparing different policies does not identify their installed terms. This is an existence argument for compliant implementations, with no change to the operator in any test.

## Consequence for approval

In the positive example, change only the first operator copy of f in B[P], or the first operator g in its tail. At N the term restores B[P]. At free c the damaged normal component cannot restore itself. Consuming it adds a permanent wrapper, precluding the literal one-slot target. Yet the same block leaves the old P intact, and erasing the unused argument gives a common expanded field with the unmodified calculation. Prepending d−1 intact B layers gives the same distinction for each d≥1.

In particular this supplies a depth-one display even where exact syntax fails. It supplies no choice of the [prescribed labelled route](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/meeting-prefix.md#L55-L77). If Z₀ →* P and Z₀ →* Y, an attempted negative trial at Y with this depth-one old endpoint is excluded by [reader §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/3fb1000e2bd6fde59e966fe8299b91576004b11f/notes/astra-dec21/reader.md#L129-L141). The two paths using that display have depths one and two, hence agree by the short-display bound and force a hit on the repeated route. Without such hypotheses a competing display alone need not follow that route. No conclusion on separation follows.

**Status.** Ordinary proof of dependence, independent of the earlier necessity argument. [Targeted checks](#checks-and-review) cover the two probe arities and a bounded audit of demanded positions. The remaining concrete question is which constructor or open normalization trace, if any, fixes the two actual decoder bodies beyond the published contract. For a pinned T, replay a supplied output trace with one site X at a time replaced by c X. A replay returning the identical closed output proves (Z). Conversely a first-binder trace demanding every site refutes it. These sufficient tests may both be inconclusive.

## Checks and review

The independent review checked the two guard layers, both traversals, closure of the numerical program and installation for each variant. The guard inside the output Aᵧ is distinct from the program guard t I. The [numerical recipe](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/nested-cuts.md#L116-L118) can decode the index, calculate the closed text and interpret it without using p or q in that computation. A version so implemented has the sufficient witness c p or c q above. Demanding the same installed result does not force the same reduction at free arguments. No unique literal simulator is inferred from that specification. The strict implementation is a control for the contract and is not substituted into any proof about a previously chosen decoder.

The [two probe arities](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7931680034) passed in Lean 4.33.1 with no axioms. The front probe uses six arguments and the back probe seven. The tests leave the unused final expressions arbitrary and do not verify the entire installation.

A separate [finite checker](../../experiments/astra-dec21/decoder-sites.py) uses a small numerical stub inside the declared guard construction. From the repository root run

```sh
python3.12 -I -B experiments/astra-dec21/decoder-sites.py
```

With Python 3.12.5 and assertions enabled, at each of addresses 0, 1, 3 it visited all 573,927 eligible nodes for the strict stub and 573,934 of 573,936 for the other. The omitted nodes were exactly the extra identity and its body. The cap was twelve million machine steps per trace. There were nine separately replayed blocking sites per stub, eighteen in total. The visit count is not a replay count. This is a bounded diagnostic on the stubs. It establishes no general theorem about other code or about the separation of P and S.
