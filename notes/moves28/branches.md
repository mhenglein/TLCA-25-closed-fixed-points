# Genuine readings from one source have a unique label

29 December 2026 · [Plan](branches-plan.md) · [Lean fragment](Streak13.md) · [Limits](branches-limits.md) · [Replay](branches-replay.md) · [Review](../../reviews/moves28/branches.md)

## Two conclusions

Let Ω = (λx.x x)(λx.x x), K = λx y.x, I = λx.x and ⟨x,y⟩ = λp.p x y. Write A(s) = ⟨Ω,s⟩. Terms are finite and equality is β-conversion. A selector h is closed with X(h X) =β h X for every **closed** X.

Use [the repeated programs](arc.md) R = run(i,h,z) and S = run(j,g,a). The flags i,j are independent. The four parameters and the labels s,t are closed.

1. Assume h is a selector. Let p,q have at most x free. If

       p(x) q(x) =β R x           p(A(s)) =β S           q(A(s)) =β A(t),

   then **s =β t**. This is `Streak.agreement`. The first equation is open. No side conditions on the other values of p and no selector law for g are required.
2. Assume h and g are selectors. A genuine reading of R,s from y is a reduction y →* k w with R →* k and A(s) →* w. If one y has a genuine reading of R,s and a genuine reading of S,t, then **s =β t**, even on different branches. This is `Streak.unique`. Apply [Relay.peak](relay.md) and use part 1 in the resulting order.

The second result is a statement about one starting term. It supplies no rule for reversing reductions from two different starting terms.

## The marked comparison

Use one fresh free name u. Write m ⪯ n if n results from replacing any set of occurrences of the **literal** Ω in m by u. Bound names are kept distinct. The empty set is allowed. Substituting Ω for u gives literally identical terms. If either side takes a reduction, the other side can take a reduction preserving the relation at the endpoints. Under a binder use the shifted name. At a contracted redex transport the replacements by substitution. At an entire marked term the only possible reduct of Ω is itself, and the variable has no nontrivial step. See `Sig.back`, `Sig.move` and `Sig.liftRed`.

Say X and Y admit a marked comparison if they reduce respectively to m,n with m ⪯ n. The definition uses actual reductions from both sources. β-equalities to a related pair suffice to start a comparison. Join one source to its representative, transport the reduction on the representative across the relation, join the other side and transport back. See `coupled`. This initialization occurs before measuring an endpoint.

Set B = ⟨u,s⟩ and Q = q(B). The [split reduction](split.md) supplies a two-variable expression H(x,y) with

    p(x) q(y) →* H(x,y)                 R x →* H(x,x).

Substitute x = A(s), y = B on the left and x = B on the right. Then H(A(s),B) ⪯ H(B,B). This is an occurrence-by-occurrence relation between two concrete terms. It requires no uniform choice for copies made by a reduction. The packet equation for p and `coupled` give a marked comparison of **S Q on the left and R B on the right**. This is `bridge`.

Also Q K =β u by [Fork.first](Fork7.md), and B K =β u. At u = Ω the two packets Q and B become, up to β, A(t) and A(s).

## Reading through two literal lists

Use L(z,c,X) for the [C021 list](../../research/claims/C021.md) built from I,I,λ_.z,c with old value X. All these terms may now have free variables. If reducts m,n of two such lists satisfy m ⪯ n, the left old X has a marked comparison with the right old Y or a right literal. The left endpoint of this smaller comparison has strictly fewer application nodes than m. See `look`. The right size is unrestricted.

The proof opens all four fields in [the stage calculation](../../formal/FrontierResearch/FixedTraces/Stage.lean). It follows the same left payload as [the two-list argument](fresh.md). There are three extra checks.

* When both outer shapes are applications the relation splits into the two component relations. A whole replacement Ω ↦ u could only give a variable on the right. At waiting lambdas, closing the new name back to the stage name preserves the distinguished outer name u. At visible arguments, cancelling the shift of the two payloads is valid by substitution.
* A tail ending in the bare stage name cannot be a replacement of an application. The stage name is the new bound name, while u was shifted. A pending generator whose operator could become a lambda also cannot match an item. Transport the path to the lambda back across the relation to contradict the item calculation.
* Passing to the pending body under a lambda costs no applications for renaming. The discarded outer application makes the inequality strict. The same strict inequality holds at a visible argument and when passing into a tail.

For this table, the right literals have forms I(Iᵏ c) or I((λ_.z)(Iᵏ c)), with Iᵏ denoting k applications of I. They can be removed down to c or z without losing the left bound. If a right wrapper has contracted, use its remaining reduction. If I is waiting, the corresponding left operator is literally I since its bound variable cannot be u. Contracting decreases the left size. If a constant function is waiting, the left body also ignores its argument. Indeed, equality of two substitutions on the right term implies equality on its related left term by structural induction. The only exceptional case has the closed Ω on the left. Thus in computing the size we may substitute I, of zero application count, for the actual argument. The resulting term is reached by contracting the actual left redex. See `Sig.kept`, `Sig.fireHold` and `mateLiteral`.

## Why one signal survives

Call a term lit if it is equal modulo β to u with two arguments. This is stronger than containing a marked occurrence. If a lit term has a marked comparison with Y, then Y is lit. Use confluence to expose the left head u and transport that reduction to the right. Neither application nor the head variable of that prefix can be a whole marked Ω. This proves `Lit.pass`. It asserts no size bound on the auxiliary reduction used to recognize the shape.

A lit term becomes equal to I at u = λa b.I and to a two-argument Ω term at u = Ω. Thus it cannot be a closed parameter, nor can it be equal to Ω with two arguments in open syntax. The right word h(W(z′,Y)) is excluded for the latter reason. Here z′ and Y may themselves use u. The [two closed tests](veil.md) give an open calculation h f →* f n. Substitute W(z′,Y) in this calculation and unfold W once to expose Ω with two arguments. No open selector law was assumed. See `Lit.notWord`.

## Finish the comparison at its given size

Both S Q and R B are lit by the two program steps and their first projections. For a program acting on an input whose first projection is equal to u, a reduct is either early, with its input reduced separately and a prefix passing the packet test after u = Ω, or late, with a prefix equal to u followed by two arguments. The last late argument is an actual reduct of L(z′,c,X), where X is the original call and c the corresponding word. The printed z′ is the supplied closed parameter in false mode and X itself in true mode. See `sides`.

* At two early endpoints, specialize u to Ω. The resulting expressions are identical. Their last arguments give equality of the specialized inputs.
* At a mixed pair the same specialization gives an early prefix equal to Ω applied to one argument. Applying a test packet would yield both I and an Ω term with two arguments.
* At a late pair compare the last lists. The smaller marked comparison with the right word or a fixed parameter is impossible by the lit argument. A true-mode print simply gives back the right old call. The only remaining possibility is therefore a marked comparison of the original two calls with fewer applications on the left.

Induction gives equality of the two specialized inputs. This is `descend`. Applying it to the comparison from `bridge` gives A(t) =β A(s). Project the second fields. This proves the claimed equality for arbitrary closed labels, including labels without a normal form.
