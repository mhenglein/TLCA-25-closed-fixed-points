# Five erasing operators with infinitely many closed fixed classes

19 December 2026 · [#163](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/163) · [Scope and first calculations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/163#issuecomment-7868411504) · [Review and replay](../reviews/five-erasing-calls.md)

Each of the [five remaining operators of #161](abstraction-valued-selfcalls.md#3-the-14-operators-of-161) admits a closed program injecting the entire closed β-quotient into its fixed classes. In particular the count is exactly ℵ₀ for each. Some copies of the input disappear. To see why a copy always survives, it suffices to track the terms at the ends of certain blocks of contractions.

This is an ordinary proof. Lean checks the reductions specified in the review. The [unrestricted count](../research/problem.md) remains open.

## 1. Rotation

Use K(t) = λu.t for a fresh u. Write all applications left associatively. In each row the original F is λx.B(x x), where B(t) means the displayed open text with t inserted. The numbers refer to [the size-13 list](../experiments/small-census/unsettled-13.txt).

| Row | Line | B(t) |
| --- | ---: | --- |
| 1 | 87 | λy.y (λz u.y z) t |
| 2 | 89 | λy.y (λz u.z y) t |
| 3 | 14 | λy z.y (y K(y) t) |
| 4 | 21 | λy z.y K(y) (y t) |
| 5 | 30 | λy z.y y t K(y) |

Set G = λt.B(t) B(t). On closed β-fixed classes of F, the map X ↦ X X lands among the fixed classes of G since B(X X) =β X. Conversely if G T =β T, then F B(T) =β B(T) and B(T) B(T) =β T. These maps are inverse. Neither direction requires normalization.

## 2. Blocks

Write b for B(t). For the moment regard t as a variable. Each block below takes a term to another of the stated forms. It contracts the sole initial redex, possibly below binders or in the operator of an application, and then does some more contractions.

**Row 1.** Write Kⁱ for i iterations of K, and bᵢ = λy.Kⁱ(y (λz u.y z) t). Begin with b₀ b₀. We have

    bᵢ bⱼ → Kⁱ(bⱼ (λz u.bⱼ z) t) → Kⁱ(bⱼ bⱼ₊₁ t).

The last step contracts bⱼ z under the two binders. The general shape is Kᵖ applied as a wrapper around the text bᵢ bⱼ followed by q copies of t as arguments, all inside the p binders. Consume min(i,q) old arguments with the new vacuous binders. The new t lies inside them. Starting at (p,q,i,j) = (0,0,0,0), the update is

    (p + max(i−q,0), 1 + max(q−i,0), j, j+1).

**Row 2.** Put H(v) = λz u.z v and R = b H(b). First b b → R t. Use

    R → H(b) H(H(b)) t → K(H(H(b)) b) t → H(H(b)) b → K(R).

Thus R t reduces by this block and one more step to R. From R the blocks add one binder each, including under all the previous binders.

**Rows 3 and 4.** In both, b b →* K(b b). Continue under each new binder. The calculations inside the first K are

    3.  b (b K(b) t)
        →* b (K(b) (K(b) K(K(b)) t))
        →  b b

    4.  b K(b) (b t)
        →* K(b) K(K(b)) (K(b) t)
        →* b b.

In row 4 the step at b K(b) discards the second argument b t after exposing the vacuous binder. The rightmost K(b) t is a different occurrence.

**Row 5.** Use b b → K(b b t K(b)). After k ≥ 1 blocks the inside of the single K is b b t followed by k arguments K(b). Developing the b b creates a new vacuous binder. Feed it the old t. The new t and K(b) are inside that binder, so the count of trailing K(b) increases by one.

## 3. All powers and arbitrary reductions

Write Uₖ(t) for the completed shape after k blocks, U₀(t) = B(t) B(t). Three facts hold by the displayed forms.

* Every occurrence of t is an argument, never an operator. Even an inserted abstraction creates no initial redex at its boundary.
* Apart from work inside the copies of t, the sole initial redex is the indicated one. It can be contracted as part of a full development. Thus if t* →* t′, where star develops all initially present redexes, then Uₖ(t)* →* Uₖ₊₁(t′). Indeed first finish the developed copies of t in the contractum and then perform the rest of the block.
* Each shape contains t, and with t a fresh variable every subterm has a free variable when considered by itself. For example λz u.y z and λu.y depend on y. No binder wrapper around a whole recurring application closes it, since t is still free. Both properties are preserved on filling t with an open term containing a fresh free input and having no closed subterm. Subterms that contained the slot acquire the free input, and the others are unchanged.

Fix any n and a fresh z. Nest Uₖ around z exactly n times, with the same k throughout. At k = 0 we have a reduct of Gⁿ z. By induction on n the step from k to k+1 continues a full development, using the second fact at each level. Every stage contains z and has no closed subterm, also for n = 0.

Such stages are cofinal among reducts. Given a reduction from stage zero in r parallel rounds, the triangle property continues the first round to the full development, hence to stage one. Project the remaining r−1 rounds across this continuation by the parallel diamond, leaving at most r−1 rounds out of stage one and a continuation of the given endpoint. Induct. Confluence handles the initial reduction from the literal Gⁿ z to stage zero, as well as an initial identity applied to Gⁿ z.

It follows that no reduct of Gⁿ z loses z, since further reduction cannot restore it. Also the mixed calls of [the injection theorem](unreadable-cycles.md#3-a-stronger-injection-and-a-directional-consequence) each contain a literal closed Q. They are therefore absent at every completed stage, even when their labels are open. The theorem applies with the identity observation and its closed decoder for G. It gives a closed program Y with G(Y s) =β Y s and Y s =β Y t only if s =β t, for **all** closed labels including divergent ones. The required program for F is λs.B(Y s). Countability of finite syntax supplies the upper bound.

## 4. Boundary

This settles the five specified cases among the 33 left by the [flow analysis](abstraction-valued-selfcalls.md#6-limits). It does not classify the other 28 or depend on correctness of the count 33. The two erasing controls on lines 90 and 111 have a closed subterm already in the rotated text and lose the input by the second original power. A single observed surviving copy would be insufficient. The next question is whether one can recognize families of completed shapes with several active redexes and keep the full development guarantee.
