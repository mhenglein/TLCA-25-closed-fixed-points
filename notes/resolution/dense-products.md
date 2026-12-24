# Multiplication along a rational interval

24 December 2026. #150 and #149. Draft base cf4e5df. Use pure
lambda beta for closed terms throughout unless a larger congruence
is expressly named.

## Target and tests

The [monoid route](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/finite-joins.md#2-from-finitely-many-idempotents-to-every-count)
asks for a closed retraction with a commutative multiplication and
just two idempotents, the absorber and the unit. This would give
every positive finite fixed count. The
[positive weight argument](positive-products.md) permits arbitrarily
deep divisibility along an order. The
[distance argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/deep-products.md#2-how-much-of-a-power-is-enough)
then identifies absorbed products in maximal extensions. But
absorption at **two different levels** does not give idempotence
at either one.

Can we make the levels arbitrarily close while retaining all those
divisibilities? Consecutive products have to be comparable **at
the stated price**, even when one contains extremely high powers
of the other. Try a translation of the entire list of powers and
then test refinement at the old coordinates. Use the
[subdivisible distance](rational-paths.md) to force absorption,
then try to derive actual idempotence. Before using zero distance
as an equality, test whether one can choose the terms to forbid
this very equality in beta without losing the distances. Use
temporary Lean for the coefficients and compare finite grids
independently.

## 1. Statement

Let ρ be a closed retraction on closed beta classes, with
commutative monoid M as image and closed multiplication. Write
p(x,y) for the term multiplying ρ x and ρ y. We use juxtaposition
for the monoid product. Suppose 0,1 are distinct, with 0 absorbing
and 1 the unit. Suppose moreover some element of M has **no
abstraction reduct**. This last hypothesis is used only in §4.

There is one computable family X(r) in M for rational 0 ≤ r ≤ 1,
with X(0)=0, X(1)=1 and

    X(s)^k divides X(r)       for r < s and every positive k.           (1)

For each rational subinterval [a,b] of positive length there
is a compatible pseudometric d on all closed beta classes with
the following properties. Use f(t) = max(0,min(1,(t−a)/(b−a))).

    d(0,1) ≥ 1/2
    d(X(r),X(s)) ≤ |r−s|/(b−a)
    d(X(r),0) = 0 for r ≤ a,           d(X(s),1) = 0 for s ≥ b
    d(X(r) X(s), X(min(r,s))) = 0        for ALL r,s.                  (2)

The distances have c.e. strict upper cuts, admit subdivision as
in [Rational paths](rational-paths.md#1-result), and use maximum
input distance for every program. In particular **one** compatible
pseudometric sees a rational interval of idempotents, with lower
bound at every scale. Take

    D(x,y) = sup over [a,b] of (b−a) d(x,y).

Pseudometric and compatibility inequalities survive the supremum.
For r < s take [a,b]=[r,s] in the lower bound. Thus

    (s−r)/2 ≤ D(X(r),X(s)) ≤ s−r.                                     (3)

The product has distance zero to the smaller entry. The supremum
need not retain c.e. strict upper cuts. In particular the theory
generated over beta by **just the printed minimum equations** on
this rational family is c.e. and keeps all entries distinct. Here
theory means an equivalence on closed terms compatible with
application. For the separation use the zero-distance equivalence
of D, which contains that theory. The equations give actual fixed
points of the square in the extension.

For every monoid proposed in the two-idempotent approach one
can impose the following additional requirement even without
the no-abstraction hypothesis. More generally assume there is
c in M with cⁱ dividing cʲ exactly for i ≤ j, as in
[Positive products §1](positive-products.md#1-statement). Then

* in **beta** every finite product of the internal X(r), including
  the empty product, is nonzero. One such word divides another in
  the whole M exactly when its multiplicities are lexicographically
  at most those of the second, comparing at the **least** rational
  of disagreement.

Thus even on a family which is free commutative in beta we can
have an entire interval with multiplication given by minimum at
zero distance. If the monoid exists with only the two idempotents,
**none** of the internal entries from this argument is a third
beta idempotent. This is a conditional test. No realization of
such a monoid is assumed as a known fact.

## 2. Simultaneous refinement

At stage n ≥ 1 use N=n! equal intervals. Use letters U(n,i) in M
for the internal grid nodes 0<i<N. Put U(n,0)=0 and U(n,i)=1 for
i≥N. Form the finite products

    Y(n,i) = product for 0 ≤ l < N of U(n,i+l)^(2^l),       0 ≤ i ≤ N.

Thus Y(n,0)=0 and Y(n,N)=1. Define X(r) by Y(n,Nr) at any fixed
computable first stage having r on the grid.

An ordinary instruction expresses each internal letter as a
product on the finer grid of size Nm, m=n+1,

    U(n,i) = product for 0 ≤ j < Nm−mi of U(n+1,mi+j)^q(j),
    q(j)   = 2^j                        for j<m,
             2^j − 2·2^(j−m)            for j≥m.                      (4)

These exponents are positive, since m≥2. Each ordinary change of
grid gives exactly

    Y(n,i) = Y(n+1,mi).

For i=0,N use the endpoints. Otherwise, in the expansion count
at displacement j from mi, up to but excluding the last grid
point. The multiplicity w(j) is q(j) plus, when j≥m, twice
w(j−m). Indeed shift the remaining coarse factors back one coarse
step. Induction gives w(j)=2^j. The omitted last point always
carries the unit. Consequently all earlier X terms can be
calculated on one later grid if every intervening instruction
was ordinary. This needs only finite changes of grid.

Given all ordinary instructions, (1) follows immediately. Shift
the start from r to s in the product. The common suffix on the
grid for r carries every multiplicity in the one for s increased
by a factor 2^(N(s−r)), which eventually exceeds k. The endpoint
cases use absorption or the unit.

## 3. Scheduling the tests

Use [Rational paths](rational-paths.md) on the two classes 0,1
with η=1/2. If necessary reverse the parameter. Write W for a
working row. One row suffices below.

For each [a,b] in §1 take the step metric of Rational paths §2
generated by these edges.

* Between X(r),X(s) in [a,b] use cost |r−s|/(b−a).
* Join every X(r) at r≤a to 0 at cost zero, and similarly join
  every X(s) at s≥b to 1 at cost zero.

In the first item the interval refers to the **indices** r,s.
Steps can use any positive finite number of these edges through
any closed program, mixed freely, charging the maximum. As
before take infima over chains. Write d for the result for this
particular [a,b]. The interval edges allow direct subdivision.
Zero moves can be performed at any one time within an arbitrarily
short positive duration. This proves the nonexpansiveness,
subdivision and upper bounds in (2), even before protection.
In fact the input upper bound is |f(r)−f(s)|.

Schedule all potential finite certificates of a chain in one of
these metrics from 0 to 1 at price strictly below 1/2. Each
certificate is tested at a stage n on which all its rational
positions have appeared. The checks are on the actual finite
syntax. For an invalid proof use (4). On a valid proof give
the internal letters of this grid the replies

    U(n,i) = ρ(W(f(i/N))).

These satisfy the same formula also at the boundary with the
stipulated letters. Suppose this is the first exception. All
displayed X terms in the slots of the certificate equal the Y's
on this grid. Every position at or below a gives 0 because of
its first factor. Every position at or above b gives 1 because
all its factors are units.

Between any two positions i/N and j/N within [a,b], use the
full displayed products for Y at both positions, matching each
factor l to the same l. At and beyond N pad by 1. The underlying
row parameters differ by at most |i−j|/(N(b−a)), by clipping
first the index and then f. The multiplicities match, repeated
values can be supplied as often as needed, and **no price is
added for the number of copies**. This is one W-step at the
claimed price. Combining the slots gives the original chain
at no extra price on W, an impossibility.

### Optional word tests in the same search

Assume c as in §1. In additional slots test a divisibility proof
between words for which the first left multiplicity excess occurs
at the **first** unequal position r. This is an equation with an
arbitrary multiplier from M, which can be supplied as ρ applied
to a closed input. On a hit give just the letter at r the value c
and all other internal letters the unit. At a first exception the
earlier equal factors contribute equally to the two powers of c.
The coefficient of r itself is one and later positions contribute
nothing. Thus a larger power divides a smaller, a contradiction.
On a certificate that a word equals zero use all units, giving
the separate contradiction 1=0.

For the converse, cancel the common prefix **as a formal list**,
keeping the common factors for reattachment. At the first
difference the surplus on the right includes at least one X(r).
By taking a sufficiently fine common grid this supplies every
later factor in the left word simultaneously. Indeed each
required copy starting at s>r costs a fraction 2^(−N(s−r)) of
the exponent array of X(r) on its own suffix. The sum of those
finitely many fractions is eventually at most one. Reattach
the common prefix. This is divisibility, without any cancellation
assumption on M. The equal-list case is immediate. The test in
both directions gives equality precisely at equal multiplicities.

### Implementation

Use one common deterministic schedule, for example assigning
successive encoded tests to strictly increasing stages subject
to the grid restrictions, with ordinary instructions in unused
slots. Validity checks are bounded on proposed proofs, including
the proposed beta derivations, and do not have to run the programs
mentioned in the proofs. Every letter is retracted, which does
not change any of the prescribed outputs. The ordinary product
can be computed by finite iteration on the numerical indices,
building applications to later calls without evaluating them.
The numerical recursion theorem installs the syntax of the
actual calls for the checks, as in
[the earlier construction](positive-products.md).
Even at a potential exceptional stage the program is total on
its numerical tests. The first-exception arguments above use no
later instruction. Thus all instructions are ordinary.

## 4. Absorption, including at the same coordinate

Now use the no-abstraction hypothesis. At distinct free inputs
p has no abstraction reduct, since one could substitute an
element without one and the unit. It is associative on closed
inputs. Use the
[two-colour comparison, §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/product-paths.md#2-what-happens-to-paths).
For any symmetric reflexive relation T compatible with application,
and any u,v in M, this says

    u T t T v    implies    u²v T uv².

It permits t outside M and needs only commutation of the chosen
pair. Here each finite radius relation for d has the required
properties. Between points at finite distance we can take t
within any radius strictly above half their distance from both:
subdivide a path of less than twice the radius. Thus

    d(u²v,uv²) ≤ d(u,v)/2.                                              (5)

All of M is at finite distance, since d(0,x) ≤ d(0,1) by
multiplying the endpoints by x. For s>r write w=X(s), z=X(r).
Iterating (5) at the pair 1,w gives

    d(w^m,w^(m+1)) ≤ 2^(−j) d(1,w),     m=(3^j−1)/2.

Each step changes m to 3m+1. Use (1) to write z=w^m v for
a suitable v in M. Multiplication by v is nonexpansive, hence
d(z,wz)=0. Now let s decrease to r along rationals. Since
d(X(s),X(r)) tends to zero, d(z,z²)=0. At r=1 use the unit
law directly. This proves all of (2). The case of equal
coordinates is exactly where continuity of **these terms**
was needed.

We can replace 1/2 by any fixed rational strictly between zero
and one, adjusting the initial row and the test for the first
exception. No choice of precision changes the beta inequalities
in §3 when the optional tests are imposed.

## 5. Checks and limits

In formal/ at cf4e5df use `lake env lean --stdin`, Lean 4.33.1,
with external RefineCost.lean, SHA-256
3bd7c56879229a9c1c2577972380c321b766c5f1232e928d016e257e4f7e82ef.
It checked positivity and the exact recurrence for the coefficients,
and clipping of shifted indices. It did not check the iteration on
syntax, the earlier comparison or the metric proof.

A separate Python 3.12 finite check used [gridcheck.py](../../experiments/resolution/gridcheck.py),
SHA-256 bd1ca87a435a03c84dc1efcdd6e4a27ef3492c8a0f2b089ae55b19f7ac3ebcc3.
For n=1 through 5 expand each of the 158 coarse positions
directly by (4) and compare the entire array of internal and
initial multiplicities with the direct finer product, omitting
the unit. For every ordered pair of four-letter multiplicity
vectors with entries in {0,1,2}, put the four starting positions
at gaps of 3, 5 and 8 grid steps. Compare the four cumulative
exponents componentwise against the lexicographic test. All
19,683 comparisons agreed. These finite integers check indexing,
not the beta claims.

The obstruction to using (5) for pure beta is specific. A
distance separating z from z² may put the unit infinitely far
from the multipliers w, or need not have X(s) close to X(r).
The word test deliberately forces z and z² apart. Thus
combining refinement, divisibility and distance alone does not
give another beta idempotent. The unresolved question is
whether any such monoid can be a closed retract in the first
place. The argument uses no-abstraction only for (5), which
also leaves monoids whose elements all admit binders untreated
at that step.
