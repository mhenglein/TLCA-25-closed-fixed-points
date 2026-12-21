# A fixed class that survives all further presentations

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7922238441) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/projected_trace.py)

**If some finite count k > 1 occurs, there is a presentation with a
fixed class X such that every further lift carries X to a centre of
two open axes.** The same X works for all finite chains and all
choices of the next lift. At every stage the exponential path bound
applies at that centre, even when it is not itself a tagged solution.
The terminal test permits projections through arbitrarily many pairs.
These are ordinary arguments in pure λβ, with equality modulo β.

## Which terminal readings work?

In the [path count](route-c-trace-width.md#proof) let the terminal
open answer be E(z). Previously E(z) had to be z. Simply allowing
applied heads fails. At V = I the term x (y I) gives E(z) = z I on
both axes, by filling the other name with I.

Instead, at the closed centre V allow stopping when some closed
programs R,D and closed W satisfy

    R W = V,                 D(E(R u)) = u   openly in u.            (1)

These data may depend on the terminal play. If two raw paths in the
counting proof coincide, the two-free replay gives B(x,V) = E(x) and
B(V,y) = E(y). Then D(B(R u,R v)) gives u at v = W and v at u = W.
This is impossible. Its weak head must be u or v, as every other
stop or divergence would persist on both axes. On the axis leaving
that head free there are zero pending arguments by confluence. Thus
the open result is that bare variable and the other axis fails.

In particular E(z) can be any word of first and second projections
through actual pairs of V. Rebuild the pairs with the off-path values
held constant to obtain R. Take W = E(V) and D = I. No bound on the
word length is needed. This repairs the terminal test for the
[arity shift](route-c-hidden-trace.md#exact-shift).

**Record translation in that shift.** Records in the two plays
can differ even at the first push of (λq.q) x. The invariant is a
common template, never literal equality of the records. At a push
before dispatch, write the inlined template tuple as L. The tuples
are L[x:=z K,w:=z] and L[x:=x,w:=I], entry by entry. Indeed a push
stores corresponding subterms with corresponding environments. A pop
extends these environments by those same paired closures. A lookup
takes the same binding until a free dispatch. Inlining commutes with
both fillings by induction over the finite environment and syntax,
renaming binders freshly. This includes earlier pending arguments.
A closed program A chosen on the left gives the new template A L
even if its choice depended on the left data. The right strategy
keeps the simulated left play as history. It need not infer that
choice from its own record. The example with delayed identities in
that note applies only to changing a spelling *after* the bound.

## Transport a collision down a chain

Call X an axis centre for F if F X = X and for some d ≥ 1 and closed M

    M(x,X) = Fᵈ x = M(X,x)   openly in x.                             (2)

This is exactly the input to the binary tree in the path proof. Given
(2), n ≥ bd and a closed outer context, any winning long-call observer
on Fⁿ z using (1) at X has a play with at least 2ᵇ distinct matching
closed paths at X in that context. Use the same binary tree, common
bounds and replay there, replacing only the final contradiction as
above. The bound holds with the same spelling and lower-bound choices
as in that proof. A repeated normal-tag seed supplies (2).

A lift G of F here has a closed projection P inducing a bijection of
closed fixed classes and satisfying, for some positive r,s,

    P(Gʳ z) = Fˢ(P z)    openly.

For each G-fixed V require a closed R with R(P V) = V and P(R x) = x
openly. It can depend on V. The [periodic pair construction](route-c-hidden-trace.md#exact-shift)
qualifies with r = s = 1. Compositions qualify by multiplying the
respective exponents and composing the sections in reverse order.

If V has (2) for G at d, then X = P V has (2) for F at sd. Indeed

    N(x,y) = P(G^((r−1)d) (M(R x,R y)))

has both required axes. This transfers the hypotheses of the path
bound without identifying any visit numbers between different machines.

## One choice before all later lifts

For each finite-count F let A(F) be the subset of its fixed classes
obtained by projecting a repeated normal-tag seed of **some** finite
chain above F. Include the empty chain. The set is nonempty by
pigeonhole and consists of axis centres by transport. For every lift

    P(A(G)) ⊆ A(F)

by concatenation. Starting with a proposed example of count k, choose
a finite chain ending at F₀ minimizing |A(F₀)| over all finite chains.
Every further chain has the same minimum, since projections are
injective on fixed classes and the displayed inclusion applies.
Thus the inclusion is equality along every continuation.

Choose any X in A(F₀). At each later G its unique lift lies in A(G),
so a still further chain realizes it by an actual repeated seed.
This last chain can depend on G and X. No single tag, exponent or
effective choice is asserted. At G at most k − |A(F₀)| individual
tags can land outside A(G), since a second tag at any such value
would already put it in A(G).

In particular we can first take one further periodic pair lift and
start there instead. The minimum persists. We may thus require an
injective operator with pair outputs, and choose X at a repeated
seed of this very operator among the first k+1 tags.

Consequently a global negative proof can attack **one specified
centre at a time**. For every such pair presentation of finite count
k > 1, it suffices to find just one collision among the first k+1
tags and a lift where that answer fails (2). Indeed at the minimum
every such collision survives every lift. For example it would
suffice to find winning readings
there at arbitrarily large n with subexponential upper bounds on all
matching path counts. The lift and test may depend on the centre.
The outstanding step is to force such a failure. The arity shift
alone does not do it.

The controls compare translated records, check mixed projection
words with two reducers and exhaust three-stage permutation examples
for the minimum argument. They do not model arbitrary λβ lifts.
