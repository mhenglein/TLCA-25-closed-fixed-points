# Head cycles in finite systems of fixed equations

20 December 2026 · [#149 and #152](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7882372279) · base `6b5421b50df47a3bf4f1b26015020e13a25086e1`. Ordinary proof sketch for review. The first result uses [C002](../research/claims/C002.md). The last result uses [the proposed classifier in §15](universal-dec20.md#15-a-nonconstant-classifier-on-the-entire-promise-of-fixed-pairs) as a hypothesis. No change to [Q001](../research/questions/Q001.md).

## A parameter for each cycle

Consider n equations Xᵢ =β Gᵢ(X₁,…,Xₙ). The Gᵢ are finite open terms with free names among the displayed coordinates. A solution consists of arbitrary closed finite terms modulo β only. Draw the edge i → j when Gᵢ(x) has a reduct

    λb₁ … bₗ. xⱼ M₁ … Mₖ

at distinct free names x. Both counts may be zero. Side arguments can use every coordinate and every binder in scope. The destination and both counts are unique by confluence, since reductions inside this result cannot change the head or arities. This partial graph need not be computable.

**Claim.** Given any collection of its cycles, there is a simultaneous solution depending by closed λ-terms on one arbitrary closed parameter per chosen cycle. At every coordinate whose head path reaches a chosen cycle, equality of results for two parameter tuples forces β-equality of the corresponding cycle parameters. This holds even when the two results are read at different such coordinates, with each compared against its own cycle parameter. Other parameters need not agree.

In particular, a scheme whose **every** simultaneous solution gives a fixed point of F at such a coordinate cannot give a finite example. It is insufficient for only a supplied tuple to solve the original fixed-point problem.

### Argument

Use an expression built from a distinguished hole by applying it on the right to arbitrary arguments or enclosing it in fresh binders. Call this a wrap, as in [Head.lean](../formal/FrontierResearch/Head.lean#L7-L12). Wraps compose even when some intermediate applications are redexes. After substitution the distinguished occurrence remains a wrap of the substituted term, with freshening as usual.

Choose one root on each selected cycle. Eliminate all nonroots by solving one equation at a time with a fixed point combinator, keeping the other coordinates free, and substituting the answer in the remaining equations. Substituting backwards gives a simultaneous solution of the nonroot rows open in all roots. There is no uniqueness requirement. For the head computation one need not inspect those fixed point combinators. Each eliminated coordinate with a path to a chosen root equals a wrap of that root by induction on distance along the path, using its own open equation. Consequently each remaining root equation has a right side β-equal to a wrap B of **that same root** y. Side arguments can depend freely on other roots. No arity condition is needed because this argument also works below lambdas.

Eliminate a root with parameter t by taking

    D = λu p.B[y := u u p],             y = D D t,

with fresh u,p. Two head steps give B[y := D D t]. Substitute this expression in the remaining equations and repeat. A wrap for any remaining root keeps its distinguished occurrence under these substitutions. On back substitution earlier root equations still hold, and each root is a tagged seed with its own parameter. All other terms are finally closed after supplying the parameters. Abstracting the parameters gives the promised programs.

For separation use [Head.Mark](../formal/FrontierResearch/Head.lean#L69-L99). The final D has the guard shape, even with arbitrary closed solutions substituted for other roots. Hence the seed D D t is marked by t, and so is any wrap of it. The expression at an earlier coordinate is β-equal to such a marked term. In a single parallel step on a marked term with tag t, some parallel reduct t′ marks the result.

* At a seed, keep the reduct of the supplied argument. The guard is preserved, or the application of the two guarded halves opens into a pending binder carrying its fresh variable as a mark.
* At a pending binder, its fresh variable is rigid. Use the existing preservation lemma for that variable and substitute the reduced actual argument if the binder fires.
* An application keeps the inductive mark. If it fires, substitution cancels the lift of the mark under the binder. At a lambda, a parallel step on a lifted tag is itself the lift of a parallel step on the tag, by inversion of renaming.

Iterate along both arms of a common reduct. [Uniqueness of the mark](../formal/FrontierResearch/Head.lean#L214-L235) gives equal tag reducts and hence β-equal parameters. This does not require tags to be normal, distinct in spelling or recognizable by a λ-program. It gives no promise of separation for arbitrary observations that discard the marked head.

### Isolated Lean test

The question was whether a changing, arbitrary tag survives and can be recovered in this argument. In a temporary file outside the repository I used the pinned core and Head declarations and the proof of [unrenameStep](../formal/FrontierResearch/Recurrence.lean#L12-L42). Lean 4.33.1 with warnings treated as errors checked the following implications over the same arbitrary variable type.

    Mark p m → Par m n → ∃ q, Par p q ∧ Mark q n
    Mark p m → Red m n → ∃ q, Red p q ∧ Mark q n
    Mark p m → Mark q n → Beta m n → Beta p q
    Guard d → Guard e → Wrap (d d p) m → Wrap (e e q) n → Beta m n → Beta p q

The last two declarations each report only propext and Quot.sound. The scratch check's SHA-256 was `bd6b1744e039ec1792130bf1a17a6b963d815538c0c904dc35b50c863a1f2289`. This was a test of the marker argument only. The finite systems theorem and the decision argument below have no formal replay here.

## Detecting some cycles on the promise

Assume §15's unary classifier. It halts at every closed pair (H,Y) satisfying H Y =β Y, returning the positive arity of a head y at H y if also Y has a binder reduct, and zero otherwise.

For a supplied solution X the following more restricted question is decidable. At coordinate i, start with zero arguments and follow the head edges until the **first** return to i. At an edge with l binders and k operands require at least l pending arguments, then subtract l and add k. Require a positive final count and a binder reduct of Xᵢ. A missing edge, a blocked traversal or no return fails the test.

For each m from 1 to n use the closed unary operator

    Hₘ = λy. (Gᵐ(X[i := y]))ᵢ,

where G acts simultaneously by substitution on the tuple. This is a promised pair with Xᵢ. If the desired cycle exists it has length m ≤ n. Following the heads consumes only available arguments and always leaves the chosen coordinate at the head. After m rows Hₘ y has a free head y with exactly the final positive number of arguments. Thus at least one unary answer is positive.

A positive unary answer alone could be misleading because a binder can select an argument or the other fixed coordinates can compute. Verify the proposed path for that m. At each row put back all distinct free names, apply as many **fresh** operands as are pending, and run to the first weak head. Reject a remaining binder or a head among the supplied operands. For a coordinate head retain the new number of arguments. Require first return at m with positive count.

This verification terminates on a positive unary answer. Up to the first rejection, the actual computation of Hₘ y follows the same heads with the remaining iterations substituted and the actual arguments supplied. If a fresh test diverged before exposing a head, the same infinite weak head path would persist in that instance. This contradicts the positive unary answer. A shorter return is checked at its own m. No negative head or conversion oracle is used.

**Controls.** For G₁ = x₂ I I and G₂ = λa.x₁ the first row pays for the binder of the second and returns with one argument. The tuple (I, λa.I) solves both equations and the first coordinate passes. For G₁ = λa.x₁, the edge exists but the check starting with zero arguments is blocked. The injection result still applies. For G₁ = x₁ the final count is zero. Requiring a decision on whether an arbitrary supplied solution has a binder there would ask for weak head termination of an arbitrary closed term.

The qualifier on the supplied tuple matters. For a singleton target F = λt.I the tuple (I, λa.I) still passes the displayed two-row test. Yet the other simultaneous solutions need not be F-fixed at the first coordinate. A useful next step is to find an encoding in which **every** solution projects to a target fixed point, without assuming the desired extra fixed points or testing membership externally.
