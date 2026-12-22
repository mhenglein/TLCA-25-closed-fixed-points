# What a parameter can cost on every unfolding

22 December 2026. #150 and #149. Base c84e60528ad92b0c51a0bdb10967eee71d76ca79.
Try to expose a different delay at every specialization of **one**
function solving an open recurrence. The aim would be to use a
merger of two such functions to contradict an arbitrarily high
delay, chosen even after the price of a finite collection of
posted proofs is known. See [the earlier single wait](stopping-test.md).
There the last link itself carried the high delay. Here choose
the delay by filling a free name in a proof, without issuing
another link. First check whether consecutive iterations really
pay separately. Distinguish specializing the operator from moving
the argument. Use a rigid field for a lower-bound test. Finally
check if moving the argument instead permits two functions whose
speeds differ by an unbounded amount in a way that protects them
against all links.

Use finite untyped terms under pure beta. The directed price d(M,N)
counts parallel rounds on the M side of a join and nothing on the
other side. Use the usual inside-first convention and allow idle
rounds. Simultaneous application and substitution take the maximum
of the bounds, by padding and parallel substitution. Prices add by
the rectangle. A reduction on M first costs nothing extra.

## The maximum bound

Let G be any closed binary program and let k be a one-hole
template acting on terms, possibly using the hole several times
or not at all. No other names are free. Use the actual operator

    H = λx z.G z (x k[z]).

Take any fixed classes X of H and w of k. Thus X w is fixed by
G w. All classes in this assertion are ordinary **closed** classes.
Let f_F(x) and r_F(x) denote the two limits

    lim d(x,Fⁿ x)/n,                 lim d(Fⁿ x,x)/n

at a fixed x. The limits exist by subadditivity. Each is unaffected
by a change of spelling of x or by an open change of the operator.
For x the two costs of changing representatives add a fixed finite
constant, by congruence. For a change on a free input, repeat the
comparison in all nested copies simultaneously by parallel
substitution. The one change of operator has cost bounded independently
of n. We can therefore use a literal one-hole template in those
definitions. See also [the rate rules](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/rate-transfer.md).

The following inequalities include every fixed solution X of this
higher-type equation, with no restriction on its proof or on its
behaviour at any other argument.

    f_{G w}(X w) ≤ max(f_H(X), r_k(w)),                                  (1)
    r_{G w}(X w) ≤ max(r_H(X), f_k(w)).                                  (2)

In particular, at an unchanged parameter the whole cost of
specializing G w to a slow program beta-equal to it can disappear
from **both** rates. An unbounded cost across specializations then
cannot be obtained from a single X. At a moving parameter the clock
contributes the rate in the opposite direction. Taking a sum
instead of the maximum would give a weaker conclusion.

### Proof and finite bounds

Put uᵢ = kⁱ[w]. For p ≥ 1 use

    R = X uₚ,       W(t) = G u₀ (G u₁ (...(G u_{p−1} t)...)).

For (1) write a = d(X,Hᵖ X), b = d(uₚ,w),
l = d(w,uₚ) and r = max_{0≤i≤p} d(uᵢ,w). Then

    d(R,W(R)) ≤ max(a,b)+2.                                             (3)

Indeed compare X uₚ to (Hᵖ X) w by simultaneous application. Take
one inside-first parallel round in Hᵖ X to supply every x, then
one to supply every z including the outer argument w. At the second
round the inner supplies are to expressions k[z] with their
enclosing z still free. The result is literally W(R). Extra work
inside copies of G or k is unnecessary even if they contain
redexes. This proves (3). It follows for j ≥ 0 that

    d(X w,(G w)^{jp}(X w)) ≤ l + j(max(a,b)+2) + r.

To see this, compare first to R, then to Wʲ(R) by (3). Replace
all uᵢ by w together including the last one in R. Only r is
needed for this last step, independently of j. Divide by jp and
let j tend to infinity at fixed p. Then take p to infinity.

For (2) put a' = d(Hᵖ X,X), b' = d(w,uₚ). Comparing
(Hᵖ X) w to X uₚ costs at most max(a',b'). Advance the first
term to W(R) for free. Starting at (G w)^{jp}(X w), replace all
arguments w by the uᵢ of the corresponding block to get Wʲ(R)
at a cost at most max_{0≤i≤p} d(w,uᵢ). Use the reverse comparison
j times and change R to X w at cost at most b. The same two
limits prove (2).

An elementary version applies without fixedness of any one
argument. If d(X uᵢ,G uᵢ(X u_{i+1})) ≤ A for i<n and
d(uᵢ,u₀) ≤ r for i≤n, then for any L with d(G u₀,L) ≤ c,

    d(X u₀,Lⁿ(X u₀)) ≤ n A + r + c.

Unroll the n steps, then replace the arguments simultaneously,
then the operators simultaneously. In particular paying c at
every level here would be erroneous.

## An exact test with normal parameters

Put I = λx.x and take k[t] = t I. For each h ≥ 0 use h separate
dummy binders and h separate arguments I in these displays.

    Dₕ = λs₁ ... sₕ d x.x d I ... I d
    pₕ = λx.x Dₕ I ... I Dₕ.

These are closed normal forms. For all n ≥ 0,

    d(kⁿ[pₕ],pₕ) = n(h+3).                                               (4)

One lap starts at pₕ I, supplies I, then Dₕ to I, then the h
copies of I and finally Dₕ. Until the lap is over there is
precisely one redex anywhere, even with more trailing copies of
I. All partial bodies have a variable head, and the next redex
is created by the previous step. The target is normal. This also
proves f_k(pₕ) = 0 and r_k(pₕ) = h+3.

For a control take G z t = ⟨z,t⟩ literally, with Church pairs.
At **every** fixed X of H, writing w = pₕ and n ≥ 1,

    d(X w, ⟨w, ... ⟨w,X w⟩ ...⟩) ≥ (n−1)(h+3)                            (5)

with n pairs. Indeed with z still free, X z equals n nested
pairs with first entries z, z I, ..., z I^{n−1}. In a common
reduct those entries are literally present, since the constructors
persist and the entries are normal. Specialize that reduction to
w, leaving those spines intact. Advance the left arm by it for
free and strip the n pair constructors at any comparison with
the right. In particular its last first entry compares to normal
w within the same bound. Equation (4) gives (5). Renaming under
fresh pair binders makes no difference, or one can use (4)
directly in the enlarged scope.

By (1) the rate in (5) is **exactly h+3 for all sufficiently
large h**, for each fixed X. One can take h+3 ≥ f_H(X).
By (2) the reverse rates are bounded by r_H(X) for all h.
This is the same one X evaluated at all these closed normal
arguments. X may be any fixed point, since (5) only uses its
open equation, obtained by applying the closed equation to z.
This example is about rates across different operators G w.

## Scope of the test

Consider instead G z t = z (L_z(t)) for a list or any other
template L. With unchanged update, X z = G z (X z) openly
might appear to give an arbitrarily slow solution when z is
specialized to a program that takes a long time to expose the
field. Even if G w reduces to a literal list only after very
many steps, (1) bounds the rate at that list by f_H(X).
For example with V = λv z.z (L_z(v v z)) and X = V V there
is a cheap opening under the neutral z. One can make all those
openings before specializing z and perform the slow computation
in all copies at once.

For a moving update, rigidly observing the successive arguments
does force unbounded rates. But (5) holds also at the proposed
fast answer. To make one answer exempt by adding a list link
that changes the update requires checking that very link. For
example a stationary choice S(z) satisfying S(z) = L_z(S(z))
can be admitted to the moving equation by linking S(z) and
S(k[z]) in L_z. After specialization, turning the second parameter
back into the first in the literal print can cost the entire h+3
of (4). It is not justified to apply the estimate for an unchanged
argument to that print. Also the rigid-pair lower bound does not
apply to a choice of one payload inside a list with other
alternatives. Freeze the inference from an expensive specialization
alone. A useful further test would have to distinguish **which**
parameter changes reach compulsory observations across arbitrary
joins. Neither direction of the general count follows from (1)–(5).

## Focused Lean checks

In formal/ at the named base with Lean 4.33.1, lake env lean --stdin
on each of the following external files. All three printed dependency
reports list propext and Quot.sound.

* Param.lean SHA-256
  3cf27eb7d7278a475e11e4b5cb1656b2035d5363206686f268aa14c0759de6e5.
  Specialize.bound proves the elementary finite bound for arbitrary
  sequences of terms.
* Blocks.lean SHA-256
  1bddbd0df2142493a6beeb4784e3270ed999c2d9d6fb870ecb33f72447b2d913.
  Specialize.uniform checks the finite bound for jp with the cost
  of the two supply rounds left as a parameter. It assumes the
  indicated comparisons on the terms and checks the maximum,
  iteration and replacement of all the arguments.
* RoundTrip.lean SHA-256
  d66c328438241b22f0a22363380b6e4138919750a807cd74a9fb247c1f68ee36.
  Trips.exactPrice proves (4) at arbitrary scopes, including
  necessity under all parallel reductions with idling.

The two supply rounds, reverse bound, limits, and control using
the free argument are ordinary arguments.
