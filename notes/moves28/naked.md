# A fixed second program forces the open identity

29 December 2026 · [Plan](naked-plan.md) · [Lean fragment](Naked6.md) · [Limits](naked-limits.md) · [Review](../../reviews/moves28/naked.md) · [Replay](naked-replay.md)

## Result

Let Ω = (λx.x x)(λx.x x), I = λx.x, K = λx y.x and A(s) = ⟨Ω,s⟩ = λp.p Ω s. Use the [same two pending programs](signal.md) R = run(false,h,z) and S = run(false,g,a). Require the closed selector law X(g X) =β g X at all closed X. The other closed parameters h,z,a are arbitrary. Let q be a term with at most x free. Assume

    R X =β S q(X)                 for every closed X
    q(A(s)) =β A(t)               for some closed s,t.

Then **q reduces to x in open syntax**, so s =β t. No normality, computability of a signal choice or non-generation hypothesis on either label is required. This closes the possible exception in [W41](signal.md) under the stated assumptions. See `identity` and `same`.

In the [open test from two branches](relay.md), it suffices to have p(x) q(x) =β R x and p(x) =β S openly in addition to the packet equation. This is `atOpen`. Agreement of p with S at just one packet is different.

## Why these substitutions can be pulled back

Use either M = Ω I or M = Ω Ω. Both allow internal self-steps at Ω, yet every parallel reduct is identical and the head is not a lambda. Call a simultaneous substitution quiet if every image has these properties. It remains quiet under a binder.

A parallel step from a substituted term lifts to a parallel step of the original term. At a variable, rigidity supplies a reflexive step. At a root contraction, the operator before substitution had to be a lambda already. A variable image could not expose a new one. The application and binder cases follow by induction, including simultaneous substitution into the contracted body. Iterate to get `Quiet.pullRed`, generalizing [Probes.pullPar](../../formal/FrontierResearch/Probes.lean).

Two applications matter.

* If q(M) K can expose a lambda, the opened q(x) K reduces to a lambda too. Substitute A(s) into that reduction. But q(A(s)) K =β Ω, which has no lambda reduct. Thus q(M) K has no lambda reduct.
* If q(M) =β M, confluence and rigidity give q(M) →* M. Lift to q →* n with n[M/x] literally M. The term n cannot be a lambda. If it is an application, each of its two substituted operands has strictly fewer syntax nodes than M. Neither can contain an occurrence of x before substitution, since that would contribute a full copy of M. This count includes binders and uses invariance under renaming. Substituting A(s) must therefore give the same M, impossible since the packet output is equal to a lambda. The only remaining term is x itself. This is `recognize`.

## How we obtain q(M) =β M

Write first X = X K. Each pending program applied to an input Y unfolds to

    (first Y) P L

where P is the selector word and L the [repeated list](twin.md) with the call itself as old value. Neither M K nor q(M) K can expose a lambda. For an operator with this property, every reduct of its application retains both children and reduces them separately. Its application has the same property. Take a common reduct and project the two operator children. Applying this cancellation twice gives

    q(M) K =β M K.

No general cancellation of arbitrary applications has been used. See `Cold.pair`, `Cold.cancel`, `readCold` and `aligned`.

Put M = Ω w. Both resulting calls have shape Ω w K P L, with four arguments. The right parameter a can equal such a term for at most one β-class of w. Take a common reduct of two such terms and project its first argument. The right selector word is equal to Ω with just two arguments by the [two probes](veil.md). It can never have the four-argument shape.

For the other choice of w among I and Ω compare the calls at a common reduct. Two early endpoints give equality of the whole inputs. A mixed endpoint is excluded by the alternative packet test. At a late endpoint the [literal list test](fresh.md) gives a strictly smaller common reduct of the left call and the right old call or a right literal. The two possible literal classes are precisely the word and a. Both were excluded. Descent on application count therefore ends at early endpoints. This proves q(M) =β M, using `agree` in the reverse orientation for the final equality. The preceding lifting argument completes the proof.

In fact the two diagnostic equations at Ω I and Ω Ω suffice in the presence of the packet equation. The displayed `identity` takes the convenient pointwise premise. The proof never infers an open equality solely because closed instances agree.
