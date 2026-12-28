# A decoder required only at fixed points

28 December 2026 · E28 · [question](plan.md) · [Lean proof](Anchor.md)

The [rigid probe](rigid.md) is not fixed. Could the program simply wait until it has a fixed input to recover a representative? A much weaker assumption already forces infinitude. This result uses a different argument and makes no demand on the nonfixed probe.

## Only two equations

Let X and Y be distinct closed fixed classes of H. Suppose closed C and R satisfy

    C(R X) = X,           C(R Y) = Y.

If every preimage of X under C is Curry's A, **H has countably infinitely many closed fixed classes**. In fact it suffices that R X has a representative in λI, the fragment in which every binder binds at least one occurrence. Nothing is required of R Y beyond its displayed equation. This result needs no action equation, list template or full kernel.

The observer R separates X and Y since C applied to its two values separates them. Every reduct of a λI representative is still in λI by [Relevant.preserve](../../formal/FrontierResearch/Relevant.lean). It can never have the literal subterm λa b.a, which discards b. Curry's A = λf.(λs.f(s s))(λs.f(s s)) is in λI. Hence the [missing-subtree theorem for observers](../../formal/FrontierResearch/Contexts.lean#L108) applies to H with this R at X. This is the entire proof of the singleton case.

## Larger fibres

Let F be any closed reader update with H(C x) = C(F x) on closed inputs. It suffices that **some** Fⁿ(R X) admits a λI representative. Indeed the observer z ↦ Fⁿ(R z) still separates X and Y. Applying C to either output gives the corresponding Hⁿ at a fixed point. Use the same missing-subtree argument. In particular one may enlarge the fibre over X to arbitrary terms that each eventually reach Curry under F. The time need not be uniform. No requirement is made on the fibre over Y.

The same proof works with any representative failing to generate one closed subtree, by changing the last invocation. A representative with a syntactic erasing binder may therefore still be insufficient to evade this test.

## Consequence for the proposed encoding

Under the [default kernel](../readings27/codes.md), X = C A has just the preimage A modulo β. Let Y = C B. Thus one closed reader recovering **any** correct representative at each of these two codes forces infinitude, even if recovery fails on every other code. With the action equation, any fixed code C x satisfies C(T x) = C x. The kernel implies T x = x, so only X and Y are fixed in the image. Delete at most two terms from the separated sequence supplied by the theorem. Infinitely many fixed classes remain outside the entire image. The [earlier image calculation](../readings27/Quotient.md) includes this deletion. The new `extras` declaration combines the deletion and infinitude arguments with just the stated singleton and fixed-code coverage conditions.

Two different programs returning A and B constantly do not meet the two equations with the same R. This matters for any attempt to recover representatives by proof search on the syntax of an input. Closed recovery is an additional condition. The result does not imply that a recovery term exists, or that fixed-point coverage alone is impossible.

## Formal scope

`singletonCode` checks the two equations and the singleton Curry fibre. `two` and `basin` check the iteration and larger-fibre versions. They use the actual β definitions and supply an infinite sequence including separation, via `Contexts.missingImage`. They do not assume the ordinary long-seed proof or a paired-spectrum table. The existence of C and R is not asserted. The [independent review](../../reviews/codes28/anchors.md) considers the alternative ordinary proof via a cut at a fresh variable. The two arguments have separate dependencies.
