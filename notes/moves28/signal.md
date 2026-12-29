# A changed label forces a universal generator

29 December 2026 · [Plan](signal-plan.md) · [Lean fragment](Third11.md) · [Limits](signal-limits.md) · [Review](../../reviews/moves28/signal.md) · [Replay](signal-replay.md)

## Result

Write Ω = (λx.x x)(λx.x x), I = λx.x, K = λx y.x and ⟨a,b⟩ = λp.p a b. All equalities of terms in this note mean β-conversion unless specified otherwise. Use the actual [repeated programs](twin.md) R = run(false,h,z) and S = run(false,g,a). Only g needs to be a selector. Thus X(g X) = g X for every closed X. The other three closed parameters are arbitrary. Let q be a term with at most x free. Assume

    R X = S q(X)                   for every closed X
    q(⟨Ω,s⟩) = ⟨Ω,t⟩               for two closed labels s,t.

If **s is normalizable, then s = t**. More generally, suppose a one-variable context C separates the labels, so C[s] and C[t] differ modulo β. Then for **every** closed representative Y of C[s] and **every** closed term D, there is a reduction of Y to a finite term containing D as a literal subterm, with the appropriate shifts under binders. This includes terms D which have no normal form. Taking C to be the identity gives the obstruction for s itself. See `normalLabel`, `universal`, `observed` and `contexts`.

In the [open test from two branches](relay.md), open equality p(x) q(x) = R x with p(x) equal to the closed S implies the first hypothesis by substitution. The proof does not use a converse to that inference.

## What happens at a third argument

The [repeated list](fresh.md) with fields I,I,λ_.a,c and old value Y is denoted by L(a,c,Y). Let first X = X K and let P(Y) = g(W(a,Y)). The two literal head steps on the right give

    S Y →* (first Y) P(S Y) L(a,P(S Y),S Y).

If first Y = Ω w, this has three arguments after Ω. Call a term with this shape modulo β high at w. A given a can be high at **at most one** class of w. Take a common reduct, retain the first operand by the rigid Ω prefix and project it. A high term cannot equal any two-argument Ω term. The word P(S Y) is a two-argument Ω term by the [two probes](veil.md). These facts concern exact β-equality even when all finite observations coincide.

**Comparison.** Suppose first X = first Y = Ω w and a is not high at w. If R X = S Y, then X = Y. At an actual common reduct, split both calls at the two head steps. Two early endpoints give a common reduct of X,Y. A mixed endpoint is impossible, since the early operator sends alternative packets to I and the late operator, already equal to Ω w with one more argument, cannot do that. On two late endpoints take the common last list argument. The [two-list comparison](fresh.md) gives a strictly smaller common reduct of R X and either S Y or a literal of the right list. Every literal equals P(S Y) or a. Both are excluded by the choice of w. Descent on application count therefore ends at two early endpoints. See `width`, `smaller` and `agree`.

The first experiment used w = Ω and two packets with known fields. The final comparison allows arbitrary w, arbitrary right input Y satisfying the first projection equation and an arbitrary printed parameter a by avoiding the one possible exceptional w. Neither input has to be produced by a selector.

## Changing a signal through a computation

The relation `Ink w M N` permits replacing any chosen occurrences of Ω in M by Ω w to produce N, also allowing the inserted w to reduce. It respects variables, applications and binders. In the formal definition a replaced subtree is Ω v with v any reduct of w lifted to the current scope.

This relation simulates arbitrary reductions in **both** directions. A substituted argument can be copied or erased. At an ordinary contraction use the simultaneous substitution lemma. At a replacement, Ω can only reproduce itself, while Ω v can only reduce v. Neither can appear as the lambda consumed by an outer redex. The resulting relation is `Ink.move` and `Ink.liftRed`. If a term on the right reaches a normal form, the left reaches the identical normal form, since no marked subtree can survive there.

Apply the relation to the two evaluations of q on ⟨Ω,s⟩ and ⟨Ω w,s⟩. The old first projection reduces to Ω. The new one must therefore reduce to Ω or to Ω with the inserted argument, possibly reduced. The first case would make S q(⟨Ω w,s⟩) equal to a two-argument Ω while the left call has three. Thus the new first projection equals Ω w. The comparison gives

    q(⟨Ω w,s⟩) = ⟨Ω w,s⟩       whenever a is not high at w.

This is `reroute`. Projecting the second field now gives the normal-form assertion. The second projection at Ω equals t. The second projection at Ω w equals s. We have simulated reductions and have not assumed the two results equal merely because only the signal changed.

## Making the non-normal case precise

A signal w is robust for D if **every reduct** of w can still be reduced to a term containing an exact copy of D. If an `Ink` pair has unequal components, some replacement remains, so the right member can generate D whenever w is robust for D. Given any representative Y of the right member, join it to that member and simulate backward through the marks. At the join either every replacement is gone and the left member equals Y modulo β, or some surviving replacement can generate D. This uses the specific join from Y and gives a forward reduction from Y. See `Ink.witness` and `Ink.cost`.

For the needed signals, let code(D) be the normal data term for the library compilation of D and J,S₀,K,I the four [decoder arguments](../../formal/FrontierResearch/Generator.lean). Put

    B     = λa b.I
    E(l)  = l l B code(D) J S₀ K I
    H     = λl.⟨E(l),l l⟩
    T     = H H.

Here H is in normal form. The term T takes a head step to ⟨E(H),T⟩. Consequently T B reduces to I, so E(H) reduces to D by `Generator.decodeRed` then `Generator.compileRed`. This is literal production, with no need to evaluate D. Every reduct of T either remains T or is a reduct of that pair. In the latter case the last field under the binder comes from a strictly smaller reduct of T after undoing renaming. Induction proves robustness of T. Prefixing T with either key in ⟨I,T⟩ and ⟨Ω,T⟩ preserves robustness. They differ by first projection, so at least one key avoids the forbidden class for a. This proves `treeRobust` and `allPrints`.

Choose such a signal for the requested D. Apply the previous argument to the **second projections in C**. The first term equals C[t] and the second equals C[s]. If C separates the labels the surviving replacement must exist for every representative Y of C[s]. Since D was arbitrary, Y is universal in the sense of [Generator.Universal](../../formal/FrontierResearch/Generator.lean).

The direction here matters. The universal requirement is on the original s side. A varying later program, even one satisfying the required equality at one input, is outside the present argument.
