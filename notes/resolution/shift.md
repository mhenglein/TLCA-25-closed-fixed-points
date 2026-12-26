# Recovery after a fixed number of fresh applications

25 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8068490352)
and [one-class control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8069003429). Use
finite terms and pure beta. Count all closed fixed classes.

## 1. The test

Write D(F,n,X,Y) if X →* C[Y] for some C with
C[z] =β Fⁿ(z) at a fresh z, with no other free names.
Substitute without capture. By joining in the open we can
require Fⁿ(z) →* C[z] instead. Let d_F(X,Y) be the least
such n or infinity, as in [the table example](distance.md).

Use the [normal call](cover-test.md#1-three-tests) at a
closed normal tag, with a closed normal decoder Q satisfying
Q I →* F. More generally the first result only needs V to
be a closed term satisfying

    V is not syntactically an abstraction,     ΔV →* F V,          (1)

where Δ contracts all initial redexes in one full parallel
development, children first. In particular V is fixed. For
the normal call the root is the only redex of the initial
term and its contraction can be continued by the chosen
unfolding. There is **no** restriction on F or on what V
may subsequently do at the head.

Say there is a bound after k applications at V when

    sup { d_F(Fᵏ(X), V) | X closed, X =β V } < ∞.                   (2)

The k applications are new. No bound on how X was obtained
is imposed. Nor can one insist on first advancing the new
exterior in arbitrary ways.

**Theorem.** A collision between two different normal labels
of the same call gives (2) at **both** colliding calls
for some k. In fact one pair k,n in (5) works simultaneously
for both targets and the entire class. The open contexts
and paths may vary. If there are only finitely many fixed classes
this holds at every such call. In the other direction, even
with one fixed class the **least** k in (2) can be any given
positive integer. The integer zero occurs for a constant
operator, since an erasing context of depth one suffices
throughout its unique class.

The test for infinitude is failure at **all** k. We first
check exactly how many rounds can touch a literal V in a
context. Failure under a binder, copying or a later use as
an operator would prevent the transfer from two axes. Then
we use a rotation with one table to test sharpness, including
open reductions through projections. The missing global step
is to force failure of the test, or otherwise separate solutions,
given just two distinct classes.

## 2. Completing a path to a literal call

Write ⇒ for parallel beta with idling. A useful one-sided fact
for *any* context C, with any number of occurrences, is

    C[V] ⇒ᵖ W    implies    W →* D[V] with D[z] =β C[Fᵖ(z)].        (3)

For p = 0 take C itself. For the first round, C[V] ⇒ T gives
T ⇒ Δ(C[V]) by the parallel triangle. Since V does not start
with a binder,

    Δ(C[V]) = (ΔC)[ΔV] →* (ΔC)[F V].

The equality follows by induction through the binders. A
substitution for z cannot create a redex at an application
root at the **start** of this round. At an existing redex
use ordinary composition of substitutions. The reduction
uses (1) in all copies. Project this continuation from T
across the p−1 remaining rounds. We get a reduct of W in
p−1 rounds from (ΔC)[F V]. Use induction with open context
(ΔC)[F z]. A later application of a lambda exposed by V
causes no problem, since the argument restarts with a
literal V at each induction step.

Here are two consequences. In the first take C[z] = z
and a common reduct with V. In the second start a reading,
then project it over the specified advance.

* If V =β X, then d_F(X,V) is finite. A join with p rounds
  on V gives d_F(X,V) ≤ p.
* If d_F(X,V) = h < ∞ and X ⇒ᵖ Y, then d_F(Y,V) ≤ h+p.
  More generally a witness of depth h produces one of
  depth h+p whether or not h is minimal.

## 3. Two open equations give one uniform depth

Suppose for some closed M and k,l ≥ 0,

    M z V =β Fᵏ(z)                      M V z =β Fˡ(z).           (4)

Fix a join M z V ⇒ᵖ C[z] ←* Fᵏ(z) at the fresh z. We claim

    D(F,l+p,Fᵏ(X),V)      for every closed X =β V.               (5)

Indeed M X z =β Fˡ(z) by the other equation. Join these
open terms at D[z]. Now use both joins on M X V. The first
one, filled by X, still takes just p rounds to reach C[X]
and does no work in X. The second, filled by V, reaches
D[V] without working in V. Neither the length nor the
exterior of that path needs to be uniform in X. By the
parallel rectangle C[X] reduces to a term reached in p
rounds from D[V]. Apply (3) and prepend Fᵏ(X) →* C[X].
This proves (5).

For two distinct normal labels with beta-equal outputs,
[the finite cut](nested-guards.md#2-a-source-of-changes-in-each-late-image)
gives (4) with equal powers. To recall why, at a joint
endpoint of the two calls track the surviving recursive
calls in each history. At a root firing keep its designated
successor. At a common sufficiently large depth read a
generation i survivor as F raised to the remaining depth
on an independent variable. Choose the depth at least the
largest generation in both entire histories, including
branches later erased. This replays its own history
up to conversion. The marked calls have normal halves
and hence no proper redexes, and the two different labels
exclude equality of their roots. Their two sets of
surviving occurrences are disjoint. Making both changes
in one expression, then restoring either set at V by
fixedness and the collision, gives the two equations.
They hold at either call. Pad the shorter first comparison
by idling to use the same p in (5). For any other V in
that class satisfying (1), congruence gives the same k
with a new p possibly depending on V.

At finite count all the closed labels agree by the
[closed range argument](nested-guards.md#2-a-source-of-changes-in-each-late-image).
Conversely, if (2) fails for every k at a given normal
label, this label has no such collision. In particular
there are infinitely many fixed classes. This does not
give a criterion for uniqueness from a bound.

## 4. Every least number of fresh applications

Use the operator H of [the table example](distance.md), with
normal call V, and d_H. We need these proved properties.

1. H has one closed fixed class. The values d_H(Y,V) on
   that class are finite and unbounded.
2. For every closed Y and W in that class, H(Y) has a reading
   for W of depth i+1, where i is any table entry printing
   W literally before the i iterations. In the proof of
   [distance §4](distance.md#4-reading-a-literal-term) start
   at H(Y) instead of unfolding V. The join in the new child
   works because Y is in the same class. Thus the bound for
   this extra field depends on W alone.

Fix m ≥ 1. Use tuples [y₁,…,yₘ] = λc.c y₁ … yₘ and
projections πᵢ = λy₁ … yₘ.yᵢ, also at m = 1. Set

    G = λx.[x π₂, …, x πₘ, H(x π₁)].

Every fixed X is a tuple by its equation. Projecting shows
that all X πᵢ are beta-equal and fixed by H. The tuple of
m copies of V works, so G has one closed fixed class.
In fact projection and forming the diagonal tuple give
inverse maps on all closed fixed classes even without
uniqueness. The fixed equation itself gives the tuple
expansion. No η law is used. Write P for any normal call
of G as above. In particular
(1) holds for G,P. Each Wᵢ = P πᵢ satisfies

    Wᵢ →* H(Wᵢ).                                                    (6)

Indeed one unfolding and projection gives Wᵢ₊₁ or H(W₁)
at the last position. Complete the cycle, also under H,
leaving the final call untouched. Also, at a fresh name z,

    Gᵐ(z) =β [H(z π₁), …, H(z πₘ)].                               (7)

For n > 0 obtain the nth power by moving each coordinate n
places around the cycle and putting an H for each crossing
of the end. At n = 0 the power is z, and only the formula
after a projection applies. In all cases, for 1 ≤ j ≤ m,

    Gⁿ(z) πⱼ →* H^floor((n+j−1)/m)(z π_{1+((n+j−1) mod m)}).

These are actual reductions by beta on the finitely many
projections.

**The upper bound.** For X =β P put Yᵢ = X πᵢ. Use property
2 to reduce H(Yᵢ) to a reading for Wᵢ, choosing one index
for each Wᵢ in advance. By (6) we can increase the individual
depths until they are all the same r, independent of X.
Combine the m resulting contexts in a tuple, inserting
z πᵢ in place of Wᵢ in the i-th. By (7) the resulting open
term is beta-equal to G raised to mr at z. Applied to P the
context yields exactly the reduct of Gᵐ(X) just constructed.
Hence d_G(Gᵐ(X),P) ≤ mr.

**The lower bound.** Fix 0 ≤ k < m and use X = [Y,…,Y]
where Y is any member of the H class. At the first
projection the explicit computation gives

    (Gᵏ(X)) π₁ ⇒ᵗ Y

with t = k(m+2)+m+1 as an upper bound. Each rotation takes
one G supply, one tuple supply and m selector supplies.
The initial tuple takes just the last m+1. Follow the first
coordinate through k rotations. It still selects the
(k+1)-st original entry and never crosses H. Take no
step inside Y.

Suppose d_G(Gᵏ(X),P) = n. Put that reading under the
first projection. Its open context applied to π₁ is
beta-equal at z to

    H^q(z πᵢ)              q = floor(n/m),       i = 1+(n mod m).

Join this equality in the open and fill by P. A marked
occurrence of z πᵢ has no internal redex and cannot be the
abstraction of an enclosing redex. Consequently the entire
path on the displayed side replays with a fresh name at that
input, following all copies and erasures. It suffices to
induct on one contraction at a time, renaming binders first.
The join therefore comes from an open reduct of H^q with
z πᵢ inserted in its holes. This also covers q = 0 and
requires no hypothesis on how H uses its argument.
This exhibits
a reduct of (Gᵏ(X)) π₁ which is a reading for Wᵢ of depth
q with respect to H. Compose there with a reading for V
from Wᵢ. By (3) and its second consequence,

    d_H(Y,V) ≤ floor(n/m) + maxᵢ d_H(Wᵢ,V) + t.                  (8)

Indeed the work in this last reading could conflict with
the projections choosing Y. Project the comparison using
the t rounds instead of assuming they occurred first.
All summands after floor(n/m) are bounded independently
of Y. Thus n must be unbounded. This proves that the
least k in (2) for G at P is exactly m.

In fact the choice of target anywhere in the class of P
does not change the threshold. For any X =β P we have
d_G(X,P) finite by (3). For d_G(P,X), project Gᵐ(P) to
the tuple of (7). For each i use property 2 with target
X πᵢ. To obtain equal depths, first unfold Wᵢ by (6) as
often as needed **before** the lookup in H(Wᵢ). This
does not assume any literal unfolding at X. Combine the
readings as in the upper bound. Now use P →* Gᵐ(P) by
(1) and the triangle inequality in both directions.

The role of m is essential. Even testing all shifts up
to a fixed large integer cannot establish failure of (2)
at every shift. A remaining test is whether unboundedly
many necessary rotations can be forced for a single
operator without already assuming an infinite fixed set.

## 5. Checks and limits

From `formal/` build
`lake build FrontierResearch.FastestPoint.Development`, then
pipe the first block in [the external tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8069844522)
through `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
Lean 4.33.1 passed at 92aeb8577f55bb3d632ef7b443324027f44b1d02.
The SHA-256 of the fenced source with the final newline is
`795a652002f0b5c773d1a5fe2aff457a2c9eefa9c6f5b252ecd672213dc65059`.
Theorem `Recovery.uniform` checks the two-equation implication
for arbitrary closed terms satisfying (1) and (4), using
the definition with a forward open reduction. `cofinal`
checks recovery on the whole class. Neither theorem assumes
a classification of the fixed points. The cut proving (4)
and the sharpness example remain ordinary arguments.

From the root run `python3.12 experiments/resolution/rotate.py`
without optimization. Python 3.12.5 passed 920 checks of
the commutation used in (3), all open terms through six
nodes on z with five supplies. The negative control fails
commutation as expected on z z supplied with the identity.
There are 224 projection checks for 1 ≤ m ≤ 6 using a free
H. The test also follows the explicit steps to untouched
inputs at k < m, including inputs with redexes. It does
not prove a minimum over arbitrary paths. The
[independent review](../../reviews/recovery.md) gives a Lean
check of the lower transfer and a second projection test.
