# What the first different slot can hide

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7769829269) · [Controls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7770257523) · [Review](../reviews/first-disagreement.md)

The [interval test](gate-intervals.md#6-an-instruction-usable-before-separation) needs the two shifts of a route to stay together. Can we stop as soon as they pick different slots, or freeze the closed terminal until after reaching that slot? Both local arguments fail. These are ordinary counterexamples to intermediate claims. The second has an actual fixedness proof and a **shortest** display. Neither meets the full test for the coupled candidate.

## 1. A common prefix of arbitrary length

In pure β put L(x,y) = λa b.b (a x) (a y) and D = λr t.L(r r t,t). With any fixed closed P take V = D D P. Two steps give L(V,P). Compare staying at V with exposing m positive left levels and retaining the identical V. In both use the same route from that V consisting of n left choices followed by the right P, with n > m. The two routes agree through n levels. They can be observed in the same additively labelled tree by expanding to n+m+1 levels in the left branch. The shorter route's right choice leaves this branch untouched.

Take the path to the binder after i left choices, m < i ≤ n. Give one unit to each wrapper edge into its selected payload and zero elsewhere. Back through the last expansion, the new binder comes from the first half and its path adds no units. The preceding recursive call takes its operator from the second half, grouping the incoming wrapper unit on the edge from the first D to the second D. At each earlier expansion that operand comes from the second half again, with its current units now inside the path to the second r of r r t. Thus at V the same single edge groups all i units. At the copy of V after m choices it groups i−m. The intervals [0,i] and [m,i] are nested. Each exposed outer λa has weight two and its following λb has weight zero, since each new call uses an unweighted application root and two unweighted binders. No bound on the common prefix follows merely from these intervals or bounded binder weights. The routes here are **not** shortest.

## 2. Premature openings on a shortest route

We now use a different, single-field forest. Its front and back really compute specified terms by ordinary β. Define with parameters f,g and with fresh a

    G       = g g f a
    H(x,v)  = f f g a (a x) v
    B(x)    = λa.H(x,G)
    C(x,y)  = λa.H(x,H(y,G) G)
    D       = λr.B(r r)                  P = D D
    A       = λr t.B(r r t)              S = A A I,   I = λv.v
    Pⱼ      = Bʲ(P).

These are templates. H and G inside a field use its bound a. Use subscripts (f,g) to specify the two parameters when needed. Choose integers n ≥ 1, u ≥ 2 and N = un. Install the following finite closed terms as the parameters.

    f = λr e a w v.r r e a (a P_N(r,e)) ((r r e a w (e e r a)) v)
    g = λe r a.(r r e a (a S(r,e)) (e e r a)) (e e r a).

The expressions P_N(r,e), S(r,e) are the above templates with free parameters r,e. There is no recursive macro expansion. In particular nothing requires deciding a β-equivalence. The closed operator is λx.B(x). We have

    P → B(P),         S →* B(S),
    B(x) →* C(P_N,x),       B(x) →* C(x,S).

The last two paths take five head steps under a or three in its final G. Thus B(S) and B(P_N) reach C(P_N,S). Since P_N = P, this intentionally forces **P = S**. These are not the printers of §94.

A finished stage has form H(x,v), with tail v either G or a finished stage applied to another tail. A display may reduce to a literal P and stop. Otherwise reduce to a field λa with a finished stage, choose any one of its wrapper payloads and continue inside it, keeping a free. Depth counts those choices. Reductions are arbitrary, including under binders and inside generators.

**Which payloads can occur?** From B(x) each selected payload is a reduct of x, P_N or S. From C(x,y) also allow y. To see this use [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). On the head path of a stage the numbers of pending arguments are 5,4,3,2,1 and repeat. A literal stage can be met only at a five-argument stop, since in the remaining non-head part the spine length stays fixed. Each completed block replaces the front by P_N, putting the old wrapper into a new stage at the beginning of the tail. The remaining reductions to a finished stage act on its two final operands separately. The front variable cannot consume its operand.

A stage has no abstraction reduct by the same head computation. A nonempty tail therefore retains its outer application and cannot become G, whose operator has an abstraction reduct. Conversely G can reach a nonempty tail only after its three head steps since the earlier stops still have operators reaching binders. That block introduces S. Induction in the finished target gives the asserted alternatives, since a stage in a nonempty tail comparison and the continuation tail are both smaller. The proof allows internal reductions of f and g. It never assumes they are normal.

**Minimum at the auxiliary.** Every display at P_N has depth at least N, and every display at S has depth at least N+1. Indeed take the smallest depth over both terms, which exists from the literal path at P_N. S cannot stop at P before consuming I, since its last operand then remains I, different from D. After consumption it has reached a reduct of B(S), an abstraction. It would have to select S or P_N up to forward reduction, contradicting minimality. At P_N the N literal abstractions cannot stop at P. Any departure from the old input gives a smaller display on one of the same two terms. Thus the minimum is N. S needs one more choice and attains N+1 by going through C(P_N,S).

**A long return.** Define

    R = λr.C(P,r r),    Tₙ = R R,    Tᵢ = C(P_{u(n−i)},Tᵢ₊₁)   for 0 ≤ i < n.

Each Tᵢ with i > 0 reduces to Tᵢ₋₁. Expose the bottom R R once and advance every front by u steps, also the newly exposed P. In particular

    T₀ = C(P_N,T₁) →* C(P_N,T₀) ←* B(T₀).

This is fixedness with an identity return on the selected payload. It uses no inference from equality after applying an argument.

The least depth at Tᵢ is n−i+1. At the bottom a single choice reaches P. A root hit before self-application would require R to reduce to D, impossible since its nonempty tail cannot become G, including after additional front blocks. After self-application the field is an abstraction. At higher levels a new payload P_N or S cannot help. The old front needs at least u(n−i) further choices by the same literal-level argument as for P_N. Induction now gives the formula by taking the child. All these arguments use the fact that a display at any reduct can be prepended to a display from its source.

Start at T₀ with the shortest path, n children and a front. The selected P is already a literal closed subterm of R. Repeat the specified comparison in the old child. After j blocks, 0 ≤ j ≤ n, the chain has j initial exposed copies of the pair of slots (P_N, continuation), then T₀. The selected front at the original level n now sits at level n−j in that last T₀, counting levels from zero. Its content is P_{uj}. Indeed each comparison advances every old front in the selected child by u, leaving it in place. For the bottom level first use the exposure of R R in that comparison, or do it in the display first with the same result. After n blocks the first different choice takes **the old auxiliary P_N** instead of the child. No display there can avoid paying N levels. In particular, even allowing arbitrary normalization order at the destination cannot give a uniform additive bound on the excess using only closure of the incoming gate. The original depth n+1 becomes at least n+1+un along this prefix with that front selected. The minimum at the whole term need not increase by this amount.

## 3. Limits of the obstruction

The example deliberately identifies its two reference points. Its ratio of minimum auxiliary depth to minimum input depth is un/(n+1). It refutes a local postponement claim even at an arbitrarily large initial margin. It does **not** evade the full [bounded negative test](gate-intervals.md#5-a-decision-on-all-fixed-inputs). The written child chain alone gives right depth at least n, with further edges at the last field. In the first example the common prefix was unbounded at fixed syntax, but minimality failed. The two failures cannot simply be combined.

A second idea was to reset the [late widths of §81](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f1/notes/overnight-coupled-r2.md) at a block with two or more openings using the bounded active histories of §94. Even granting a reset to a constant at each such block does not suffice numerically. In units of a period m ≥ 2 the depth estimate adds t−m for t openings. A run of k blocks with t = 2m followed by k blocks with t = 1 leaves excess k, while multiplying a reset width by a factor up to Mᵏ if the return comparison has multiplier M > 1. Neither a fixed depth allowance nor a fixed width allowance covers the resulting bounds. This calculation does not assert the run exists on that printer.

Other attempts to use one long interval for each translated route encounter the partition [im,C], [C,d+Σt] at a fixed common cut C between all starts and all ends. These partitions are pairwise noncrossing for nonnegative t. Charging only the left part would need the cut to persist when passing to a printed auxiliary, where the calculation instead restarts at its root. No such persistence is proved.

Freeze the first-disagreement test. A future positive result here would need to use **both** bounded source syntax and minimality, or an additional property of the actual printers. The [original problem](../research/problem.md) remains open.
