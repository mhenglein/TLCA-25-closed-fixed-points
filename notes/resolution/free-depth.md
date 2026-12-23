# Recovering depth at a free input

23 December 2026. #149 and #150. Base 7f3f339. Question before the
test. Can a closed operator F make the following two open expressions
equal without two of its powers agreeing on a free input?

    B = λr t f h.f (r r (t h) f h)           R = B B
    V(t) = R t F P                            V(t)  vs  F(V(t))

P is any closed term. The proposed test is to read every surviving
free t in a common reduct. Count its operands until it is itself
an operand. At that location replace the entire enclosing application
by a finite iterator of the remaining depth. The risk is that R has
itself taken steps under both binders, perhaps many rounds before t
arrives. Test the transfer in Lean outside the repository. Then try
closing t by a zero with an independently advanced last operand, to
price comparisons on actual fixed points, without assuming any list
observation. A price bound by itself is not a separation of classes.

## Open result

Use finite pure beta throughout. D denotes full parallel development.
Fix F,P. For closed unary terms G,H, let tⱼ denote t applied to j
copies of P. Allow j or k to be zero. Use fresh free t,z. Then

    G(V(tⱼ)) = H(V(tₖ))
      iff
    G(F^(N−j) z) = H(F^(N−k) z) for some N ≥ max(j,k).          (1)

The last identity persists at every greater N by substitution. For an
actual join with costs r,s respectively, every N ≥ max(j+r,k+s)
works. Open terms in other parameters or literal templates in place
of G,H work too, choosing the extra variables distinct from t and z.
Multiple calls may appear on either side, with the same t or with
several different free tags. Use a common N covering the maximum
initial depth on each side plus that side's budget, and a distinct
fresh variable z for each distinct tag.

In fact the forward implication works with arbitrary operands on the
j and k spines. For the reverse implication the operands must extend
to the same spine at the common depth for each shared tag. In the
displayed case substitute V(t_N) for z. Just use the four beta steps

    V(t) = F(V(t P)).

In particular the single equation V(t) = F(V(t)) openly is **exactly**
eventual idempotence in the sense F^N z = F^(N+1) z openly. Here it
is essential that the parameter in this equation is free. The closed
instance below is always fixed.

### Proof of the forward implication

Write Jᵢ(z) = λf h.fⁱ z. For a fixed N read any intermediate term
after k₀ parallel rounds as follows. Its current upper bound b is
the initial maximum depth plus k₀. We will also use a lower bound l,
initially zero. Always take b ≤ N. Copy ordinary variables, binders
and applications, except at the following cuts. A distinguished
letter t is never copied as an ordinary variable. The cut is

    p (t a₁ … a_d)       read as       J_(N−d)(z),

where R ⇒ⁱ p, l ≤ d and d+i ≤ b. Nothing below the cut is read.
All variables are lifted under binders. Initially this reading
is available with i=0. When a reading exists it is unique. A spine
headed by t cannot be read as an ordinary term. In particular its
operator prefixes cannot be cut, since a reduct of R is R or an
abstraction. Thus the right child forces the enclosing application
to be the cut. In the multiple tag variant no distinguished letter
counts as ordinary.

Readings are preserved up to beta through any remaining b-to-N
budget of parallel rounds, with b increased by the rounds used.
Here are the details to handle early exposure of binders. Prove
the assertion by downward induction on l from N, for all budgets
and all terms with readings at that l. It suffices to do one
parallel step by induction on the reading. Ordinary contraction
uses substitution of readings in the body reading. Each cut
survives such substitution since p is closed, the head is free
and the arguments of the spine were arbitrary. At a cut, keeping
the root preserves the reading, since it can increase i by one
and the head spine stays of length d. This includes reducing p.

For contraction at the cut write p = λv.M and let M ⇒ M′, with
argument developing to w of the same head and length d. The
result M′[w/v] is reachable in **i rounds** from

    λf h.f (R (w h) f h).

Indeed the halves B are normal. In R ⇒ⁱ λv.M remove the first
actual root contraction. What remains takes at most i−1 rounds
under the v binder from the displayed body with v in place of w.
Append the step to M′ and substitute w along the entire path,
padding if needed. The new start has a cut with depth d+1, lower
and upper bound d+1. Its reading is

    λf h.f (J_(N−d−1)(z) f h) = J_(N−d)(z).

The induction hypothesis at d+1 applies because d+1+i ≤ b+1 ≤ N.
Loosen the resulting bounds to l and b+1. This also explains the
base case, where there is no budget for a deeper cut. Identical
endpoint syntax has identical reading even for unrelated paths,
after loosening their bounds to 0 and N. The initial readings
reduce to the two finite iterates in (1). No assumption about
persistence of all copies or head-first reduction was used.

## A closed fixed point measuring the open equations

Write j∞(a,b) for the least maximum of the two parallel arm lengths
of a join, and ∞ if there is none. For **every** F there is one
closed fixed q with the following property. From *any* spelling of q
one can reach a ray q₀ ⇒ q₁ ⇒ … of fixed spellings. Simultaneously
for all fixed unary contexts G,H, with constants allowed to depend
on the contexts,

* If G(Fᴺ z) = H(Fᴺ z) openly for some N, then
  j∞(G(qₙ),H(qₙ)) = O(1).
* If there is no such N, this price is ≥ n−O(1). If the two closed
  images at q coincide it is also ≤ n+O(1).

There is a cofinal version with O(1) replaced by O(1+h(n)) on
the first bound and the lower bound. Here h starts at 0, increases
by zero or one and tends to infinity arbitrarily slowly. The ray is
independent of G,H. One may start from **any spelling of A(q)** for
a closed packet A and compare G,H on that ray, testing the open
equations for the composites with A. This is a joint price result,
unlike the two separately directed prices under an observation in
[Shared readings](shared-readings.md).

### Construction and proof

Let Z be the [tower clock](tower-clock.md), K = λx y.x and Ω the
ordinary self-loop. Use

    P = Ω K Z,      E = λr.r r P,      u = E E,      U = u P,
    q = V(U).

A weak head evaluation of u keeps appending P forever, so u and U
are zeros (no abstraction reduct). We have u → u P, U → U P and
q = F(q). First think of V(t) with the *last* P of U singled out
by filling t with u (Dⁿ P). The interior copies of P in u and in V
are not advanced along with that occurrence.

More precisely write L(t)=A(V(t)), including the identity template
for A. If W = L(U) by beta, cofinality gives c with W →* Dᶜ(L(U)).
This is (Dᶜ L)((Dᶜ u) (Dᶜ P)), since u and U are zeros. Use

    Wₙ = (Dᵇ L)((Dᵇ u) (D^(c+n) P)),          b = c or c+h(n).

The resulting fillings remain zeros, since they are reducts of U.
These are successive parallel rounds. The second version is cofinal
by the same calculation as [Shared readings §3](shared-readings.md#3-any-spelling-of-a-shared-packet).
At equal times on the two sides, an open join for G(L(t)), H(L(t))
gives a comparison of the two developed open parts at an added cost
of at most b on each side by projecting over their b rounds. Fill
the common argument unchanged. This proves the first assertion by
(1). Starting from a fixed closed comparison at W₀ gives the general
upper bound n plus a constant by the same rectangles.

Conversely, suppose the images at Wₙ join with both arms of price
at most a. Mark the occurrences of the **whole** inserted zero on
each side. A marked zero cannot supply a binder. Every round lifts
to a round with a variable in place of each marked occurrence,
keeping arbitrary internal reductions in separate copies. Every
surviving mark has the form

    u′ P′       where u′ is a reduct of Dᵇ u,
                      P′ is a reduct of D^(c+n) P.

On either reading, the open endpoint with each mark replaced by a
letter and the individual operators u′ have size bounded by tower
height b+a+O(1). For the open part start with G(L(t)) or H(L(t))
and allow b preliminary rounds under the context. On the other
hand each P′ contains a numeral of size at least tower height
c+n−4 once c+n ≥ 4. No reduct of P properly contains another such
reduct. The clock is lambda-I, preserved under reduction, hence it
cannot contain K. The prefix Ω K is rigid and the remaining parts
are too small or have the wrong outer shape.

Thus if c+n > b+a+C for a sufficiently large fixed C, each P′ from
either reading must coincide exactly with one from the other reading.
To see this also for a possible crossing of a boundary, a P′ that
contains any other mark or contains its P′ would violate the proper
subterm exclusion. A P′ strictly inside the other operator u′ is too
large, as is a P′ entirely outside the marks. At the root of a mark
or above it the proper subterm exclusion applies again. As P′ is
the immediate right child of a mark, their parents also coincide.
All marks therefore match, even if some original copies have been
erased. Open the common marks to one fresh t. This gives an open
join of G(L(t)) and H(L(t)) after prepending the b preliminary
rounds, so (1) gives the finite power law. This proves the bound.

## Consequence for the count, and a failed strengthening

Suppose a finite non-singleton exists. Apply this to its operator.
For each adjacent pair of powers the joint price at this one q grows
at the full rate. Indeed an eventual open law Fᴺ z = F^(N+1) z
would make the fixed set exactly the range on closed inputs of the
Nth power. The [range theorem](../../sources/README.md) rules out
a finite non-singleton range. More generally any pair of expressions
agreeing at q but disagreeing at even one other fixed point has the
same price growth. The latter follows simply by substituting the
other point for z. If F is injective on closed classes, any two
different powers have this growth in the finite non-singleton case.
Otherwise cancellation gives a positive power acting as the identity
on all closed terms, and [C012](../../research/claims/C012.md) applies.
The [C010](../../research/claims/C010.md) transformation is available
if one changes the operator while preserving the count.

With only **one** arm bounded the large marks from the opposite arm
must still land on marks in the bounded arm. There can be extra
marks in the bounded reading. At the open level one would have to
allow some occurrences of a letter to be specialized to a fixed
closed filling. Even allowing such specialization in both directions
does not generally recover equality. Here is a control for this
inference. For arbitrary closed c set

    A(x) = Ω c x,          L = (λr.Ω t (r r)) (λr.Ω t (r r)),
    W = λr x.r r (A(A(x))),            D₀ = W W,
    M = D₀ L,                          N = D₀ (A(L)).

L opens to Ω t L. One free t may then be changed to c, taking M to
N, and the same operation takes N to D₀(A(A(L))) = M. But M and N
are inequivalent. Weak head factorization of any reduct of either
shows an application whose last operand is a reduct of A^k(L), with
k even for M and odd for N. Indeed the only two stops in each cycle
are D₀ and its one-step abstraction applied to this argument. Those
last operands cannot agree across parity. Strip the common A layers
and expose L if needed. The next first field would identify the
free t with a reduct of the closed c. This control is about the
proposed inference on arbitrary open terms. It makes no claim that
the two cheap directed comparisons actually exist for V.

### Validation and limit

On external Depth.lean, SHA-256
e0f2ea31c24430716725230e44dafece72225e7639d0e2c3a5d4ab6811e1da22,
from formal/ using lake env lean --stdin with Lean 4.33.1,
Depth.self, Depth.general and Depth.vstep passed with propext and
Quot.sound. Read back the signatures. The first takes any closed
F,P and a common endpoint of V(t), F(V(t)) within N rounds on each
side. It gives the adjacent power identity for every z over that
free alphabet. The second permits different spine lengths, arbitrary
operands and outer closed G,H. The last checks the literal unfold.
The converse, multiple letters, growth comparison, range consequence
and specialization control are ordinary arguments. The proof does
not convert a sequence of long comparisons into a non-conversion.
The next question is whether a single unrestricted price can
actually evade the depth reading on this particular family.
