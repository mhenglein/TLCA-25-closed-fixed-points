# Many safe anchors and a failure of strict descent

29 December 2026 · [Plan](arc-plan.md) · [Lean fragment](Gap2.md) · [Scope](arc-limits.md) · [Replay](arc-replay.md) · [Review](../../reviews/moves28/arc.md)

## Two results at the same parameters

Keep the [repeated list and selector notation](twin.md). Equality means β-conversion of closed terms unless a reduction is specified. The size |u| counts applications. A selector g satisfies X(g X) = g X on every closed X. Write

    L(z,a,x) = the literal list with fields I, I, λ_.z, a and old value x
    W(z,x)   = λa.Ω a L(z,a,x)               P(z) = λa.Ω a L(z,a,a)
    F(h,z)   = λX.W(z,h X)                   p(h,z,x) = h(W(z,x)).

A hit is a value x with p(h,z,x) = x. An anchor for g is a z with g(P(z)) = z.

1. For every selector g we construct an injection s ↦ Z_g(s) of **all closed classes** into anchors for g. At each of these parameters, F(h,Z_g(s)) has infinitely many closed fixed classes for **every** selector h. One of two explicit closed suppliers works simultaneously in h in the sense below.
2. For every selector h and factor k there is an anchor z from this construction at which the [proposed strict descent](twin-limits.md) fails. There are reductions z →* x, z →* y and a single r reached from both L(z,I,x) and L(z,I,y). The values x,y are hits, unequal to I, with Ω spines of arbitrary depth. They have a common reduct. **Every** common reduct t of x,y satisfies k |r| < |t|.

The second result concerns representatives of one β-class. The first proves infinitude even at these parameters. The contrast isolates a limitation of a particular proof by size.

## Label separation at a self-referential anchor

Use the [packet construction](veil.md). Pairs are λp.p u v, first applies a pair to K and Ω is (λr.r r)(λr.r r). For clarity set

    ready(h,z,y,w) = (first w) p(h,z,y) L(z,p(h,z,y),y)
    R_g = λl w.ready(g,l l w,l l w,w)
    Q_h,z = λl w.ready(h,z,l l w,w)
    Z_g(s) = R_g R_g ⟨Ω,s⟩.

Each Z = Z_g(s) reduces by two head steps to the corresponding ready term. This gives Z = Ω p(g,Z,Z) L(Z,p(g,Z,Z),Z) = p(g,Z,Z) by selection. The link gives W(Z,Z) = P(Z). In particular all these Z are anchors.

Let B(x) be either R_h R_h ⟨Ω,x⟩ or Q_h,z Q_h,z ⟨Ω,x⟩ with h and z arbitrary, **without** a selector law on h. If B(x) and Z_g(s) both reduce to r, then x and s have a common reduct of size strictly below |r|. This is `Arc.strict`.

Here is the asymmetric point in the proof. Carry the original B(x) on the left. On the right allow either Z or a residual open stream filled with W(Z,Z). Early/early endpoints preserve the literal last packet and its tag up to reduction. An early prefix passes the packet test, so it cannot be a partial Ω application. The same test excludes a mixed endpoint with a right stream residual. At a late/late endpoint compare the **last** arguments. On the right those are lists with old value Z and index on the stream. The stream version of this comparison follows the necessary head call without changing the last argument. The two-list test reads the left old value at a smaller common reduct with one of three right sources.

* The old Z is already a permitted right source.
* A front literal reduces through identities to the residual stream value.
* A back literal reduces through identities and a constant function to Z.

In the last two cases a β equality alone would lose the size bound. At the actual smaller endpoint the unreduced identity or constant applications are excluded by the early packet test and the late Ω shape. Thus `peelLiteral` gives the required directed reduction from the permitted source. Recur at a smaller size. At an early packet, pair inversion gives the smaller tag endpoint. This proves `price` when both terms are Z and gives reflection of β-equality of tags by Church–Rosser. Congruence proves preservation.

## An injection valid for a change of selector

Fix g,s and z = Z_g(s). Choose u from I and Ω so that ⟨I,⟨u,t⟩⟩ differs from s for every closed t. If both choices failed, projection would equate I and Ω. The choice is existential. The proof gives no algorithm deciding which color to use.

For each h apply the [W34 supplier](twin.md) to ⟨u,t⟩. Its raw term is Q_h,z Q_h,z ⟨Ω,⟨I,⟨u,t⟩⟩⟩. Separation prevents this term from equalling z. Hence every resulting value is fixed by F(h,z), avoids P(z), and two outputs are equal exactly when their t inputs are equal. The same u works for all h. The supplier itself uses h and z. These are `uniform` and `uniformMaps`.

## How the two old values miss each other

Fix a printed z and input I. Let O(x) be the level-zero operator, G the back generator at zero, C(x) = O(x) G and J(A,B) = λr.A (B r) with the usual weakening. The list is the literal abstraction over C(x). Every index reduces to I, so any level can return to the same syntax. The stage steps give

    O(x) →* J(O(I),C(x))
    C(x) →* D(x) = O(I) (C(x) G)
    G    →* C(v) G                      whenever z →* v.

Suppose z →* x and z →* y. On the left leave O(x) waiting as a lambda, advance the enclosed C(x) to D(x), and print y from G outside. On the right advance C(y) once. Now leave O(I) waiting. Inside it, C(I) reaches D(x) by printing x from its own G. Both bodies are literally

    J(O(I),D(x)) (C(y) G).

Restore the outer binder to get r. One contact with the back print occurred inside a waiting lambda and one outside. The elementary expansion of the definitions gives |r| ≤ 1000 (|z| + |x| + |y| + 1). The constant is deliberately loose. See `Skew.leftArm`, `rightArm` and `cost`.

## Forcing every old join to be large

Use a separate family of closed labels. Put T₀(a) = Ω and Tᵢ₊₁(a) = Ω Tᵢ(a) a. For a requested factor j set n = 10j + 1 and use

    B  = λa.Tₙ(a)      M₀ = Tₙ(I)        M = Tₙ(M₀)       N = B M₀
    z₀ = B N           x₀ = Tₙ(N)        y₀ = B M.

The term z₀ reduces to x₀ by firing the outer redex and to y₀ by firing the inner one. The body of B and M are rigid, as is Tₙ(M). Here rigidity permits self-steps at Ω. Thus y₀ has only itself and Tₙ(M) as reducts. Every reduct of x₀ retains its two-argument Ω prefix, so it cannot be y₀, whose immediate operator is a lambda. This exhausts *all* joins.

Write p = |B| = |M₀| and m = |M| = 3 + n(p+5). Then |N| = 2p+1, |x₀| ≤ 2m and p+5 ≤ m. Consequently |z₀|+|x₀|+|y₀|+1 ≤ 10m, whereas |Tₙ(M)| ≥ nm. This proves `PriceFan.large` for every j.

Finally wrap all three labels in Z_h. This preserves the two reductions and adds the fixed cost c = |R_h R_h| + |Ω| + 3 to each. Choose j = k · 1000 · (3c+1). The upper bound on the resulting list endpoint yields

    k |r| ≤ j (|z₀| + |x₀| + |y₀| + 1).

Any join of the wrapped old terms gives a strictly smaller join of the original labels by `price`. Its size is at least the right side. This proves the claimed strict inequality. The anchor equation and the reductions give hit membership at the same z for all three terms. The Ω shape persists to arbitrary depth by the selector probe. With k = 1 this directly refutes `Twin.Sync`. See `PriceFan.unbounded` and `fails`.
