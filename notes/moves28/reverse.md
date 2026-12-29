# Two independently chosen programs force the open identity

29 December 2026 · [Plan](reverse-plan.md) · [Lean fragment](Switchback3.md) · [Limits](reverse-limits.md) · [Replay](reverse-replay.md) · [Review](../../reviews/moves28/reverse.md)

## Result

Let I = λx.x, K = λx y.x, Ω = (λx.x x)(λx.x x), A(s) = λk.k Ω s. Use the [pending programs](arc.md) with the repeated list. Let R = run(false,h,z), where h is closed with X(h X) =β h X for all closed X. Let p and q be finite terms with at most x free. Suppose

    p(x) q(x) =β R x                         in open syntax
    q(A(s))   =β A(t)                        for one pair of closed labels
    p(Ω I)    =β run(i,g,a)
    p(Ω Ω)    =β run(j,g′,a′).

The two flags and the four closed parameters in the last two lines are independent. In particular g and g′ need satisfy no selector law. Then **q(x) →* x in open syntax and s =β t**. See `varying`. We make no assumption on p(A(s)). The previous [fixed-operator proof](naked.md) asked for the selector law on the other side. The two results have different hypotheses.

## One probe suffices except at one possible class

For any rigid w write M = Ω w. Rigid means that a parallel reduct is the same finite tree. Call a term high at w if it is equal modulo β to Ω w K u v for some u,v. If z is high at w and at w′ then w =β w′ by rigidity of Ω and cancellation of its arguments.

Write first(B) = B K. At B = q(M) the varying program k needs only the following facts, called `Keeps`.

* k B =β first(B) u v for some u,v.
* If first(B) =β Ω w K, every actual reduct r of k B satisfies one of two conditions. An early r is k′ B′ with k′ passing the [packet test](relay.md) and B →* B′. A late r is d b l with d =β Ω w K and L(c,a,k B) →* l for some c,a. Here L is the [literal repeated list](fresh.md).

Even the late parameters may depend on the reduct. The old payload is exactly k B. Each run has these properties by its two head steps, splitting reductions before and after the root contraction of the job. The true mode can print k B itself. See `pending`.

Assume k B =β R M. The [quiet substitution lemma](naked.md) precludes a lambda reduct of first(B), since the same reduction would expose a lambda at q(A(s)) K =β Ω. The first projection of M cannot reach a lambda either. Hence cancellation of the two outer arguments gives first(B) =β Ω w K. In particular k B is high at w.

Compare the calls at a common reduct r. Two early endpoints give B =β M. A mixed pair would make an early operator pass the packet test while equal to a partial Ω application, which is impossible. At a late pair, compare the last lists. The two-list test gives a strictly smaller common reduct in application count between k B and either R M or a literal **of the fixed program**. The late list on the varying side supplies only the old payload.

The possible right literal classes are the word h(W(z,R M)) and z. The word is equal to Ω with two arguments by the selector law and cannot be high at w. If z is not high there either, the only smaller comparison left is with R M. Descent forces B =β M. See `pairDown` and `tight`.

Now q(M) →* M by rigidity. Pulling that reduction back to the variable gives the open identity by [recognition](naked.md), since q(A(s)) is equal to an abstraction. This is `single`. If p(M) =β k, substitution in the open application equation gives the required call equality. Applying the open identity at A(s) and projecting the second field gives s =β t.

Consequently, if s and t differ, **every** rigid w with such a representative k of p(M) must make z high at w. This is `escape`. Among I and Ω at least one avoids that exception, proving the displayed two-probe theorem.
