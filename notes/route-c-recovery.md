# Two compatible changes cannot recover a finite list of pairs

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7888629055) · [Problem](../research/problem.md) · 20 December 2026

**The two-step equations in [87b873f](route-c-two-step.md) are
impossible in pure λβ.** The argument also applies when both changes
can use many pairs in either direction. It requires no tags, no
normal forms of the points and no assumption on a fixed count.
All terms are finite and closed unless variables are indicated.
This is an ordinary proof using two results from Route A.

## A square halves distance to the centre

A tolerance is a reflexive symmetric relation on closed β-classes
preserved by application. In particular applying a common program to
two lists of related values gives related outputs. Let d be shortest
path distance, infinite between components. Every program is
nonexpansive for maximum distance on tuples. Run paths in parallel,
padding shorter ones by identities.

Use two inputs, with both results fixed at the linked revision.

1. [Symmetric pins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/symmetric-pins.md#2-several-paths-at-once)
   gives any prescribed positive integer distance between two distinct
   classes in some tolerance. We only need distance 8. For the single
   pair take k = 56 in the row argument. It gives finite distance
   L > 56. Relate points within ⌈L/8⌉ steps to get distance 8, since
   7⌈L/8⌉ < L ≤ 8⌈L/8⌉.
2. [Switch perturbation §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/switch-perturbation.md#2-two-different-controls)
   gives the interpolation below from the two control equations alone.
   Its construction of M does not assume a second solution.

Let D(t,t) = b on all closed inputs and let A b = C b = p. Set
T x = D(A x,C x). The second input gives a closed M with

    M(u,v,p,p) = A(D(u,v)),       M(p,p,u,v) = C(D(u,v)).

In that proof the two independent waiting terms first occupy the two
pairs of constant positions. On permanent waiting both readings with
the corresponding diagonal inputs agree at p. The disjoint marked
join frees the inputs, so the search for these identities succeeds
and returns p at both waits. Only closed instances are needed here.

Set L(x,y) = M(A x,C x,A y,C y) and N(x,y) = D(L(x,y),L(y,x)).
Then for **every** x,

    N(x,x) = b,                     N(x,b) = T² x.                     (1)

Indeed L(x,b) = A(T x) and L(b,x) = C(T x). Take any shortest
path from x to b of finite length l and a middle vertex m. The inputs
(x,b) and (m,m) have maximum distance ⌈l/2⌉. Applying N gives

    d(T² x,b) ≤ ⌈d(x,b)/2⌉.                                            (2)

This applies in every tolerance. The same D with **new controls**
will be used in the second application.

## No return after two changes

Suppose arbitrary closed binary P,Q satisfy

    P(a,b) = Q(a,b),        B(s,y) = D(P(s,y),Q(s,y)),       B(b,a) = a.    (3)

Then a = b. If different, take a tolerance with d(a,b) = 8.
Put H(y) = B(a,y). The controls agree at b. By (2) the distances
to b at H² a, H⁴ a, H⁶ a are at most 4, 2, 1 respectively.

Define h(z) by starting at a and applying y ↦ B(z,y) six times.
Then h(b) = a exactly, and h(a) = H⁶ a is within one step of b.
Now use T(x) = B(h(x),x). Its controls at b are exactly P(a,b)
and Q(a,b). Thus d(T² a,b) ≤ 4. But T a = B(h(a),a) lies within
one step of B(b,a) = a. By nonexpansiveness d(T² a,T a) ≤ 1.
The triangle inequality gives **8 ≤ 1 + 1 + 4**, impossible.

For the earlier directed question take P(s,y) = P₀ s and
Q(s,y) = Q₀ y. In particular the conditional orbits and missed
solutions in the previous note cannot arise with those hypotheses.

## Simultaneous recovery

For a set E of unordered pairs of distinct classes write R(E) for
the least tolerance containing E. Its pairs are precisely the two
outputs of a common program on a finite list of edges with their two
orientations available. This description includes constants, is
symmetric by swapping slots, and is compatible by pointwise
application. Conversely every tolerance containing E admits these
evaluations.

Call {c,d} obtainable from E if, in one of the two orders,

    D(t,t) = c for every t,        D(u,v) = d,      u R(E) w R(E) v.     (4)

The program, witness and intermediate values are unrestricted.
Postprocessing is allowed by composition. **No nonempty finite E
has every member obtainable from E.**

Otherwise orient each pair as (aᵢ,bᵢ) with bᵢ the diagonal value in
its chosen witness. Form Church tuples a,b of those entries, using
the same coordinate order. They are distinct by projection. Each
R(E) step now has the form P(b,a),P(a,b), by projecting either
tuple as needed. Explicitly, given the common program W of an edge,
form P(s,y) by supplying W with πⱼ s for each usage of bⱼ → aⱼ
and πⱼ y for each usage of aⱼ → bⱼ. Constants stay unchanged.
Evaluating at (b,a) reads all sources. At (a,b) it reads all targets.
Thus for each i choose

    Pᵢ(b,a) = uᵢ,      Pᵢ(a,b) = wᵢ = Qᵢ(a,b),      Qᵢ(b,a) = vᵢ.

Pack the Pᵢ and the Qᵢ into tuple programs P,Q. Define D(r,s) to
pack Dᵢ(πᵢ r,πᵢ s) over i. It gives b on identical inputs even
when those inputs are not tuples. These are exactly (3), a
contradiction. No equality of tuples from agreement only on an
arbitrary family of tests is used.

## What a finite fixed set must exclude

For a closed F start with E₀ all distinct unordered pairs of its
closed fixed classes. Let Eₙ₊₁ consist of all pairs in E₀ obtainable
from Eₙ. One can also allow the two outputs in (4) to reach the two
fixed classes after different finite numbers of F steps. Postcompose
by the larger power, since both destinations are fixed.

If the full count is k < ∞, **Eₙ is empty by n = k(k−1)/2**.
Indeed E₁ ⊆ E₀ by definition. If Eₙ ⊆ Eₙ₋₁ then R(Eₙ) ⊆ R(Eₙ₋₁),
so every witness for Eₙ₊₁ is a witness for Eₙ. Each nonempty
finite set must lose at least one pair by simultaneous recovery.
Consequently a construction keeping some pair at every depth, even
with different pairs and different witnesses, would force infinitely
many fixed classes. No such construction follows here from two fixed
points. In particular a longer zigzag in the full congruence of E
does not give the two-step hypothesis. TLCA 25 remains open.

[Checks](../experiments/route-c/recovery.py) test the distance bounds
and both interpolation readings. To see why the second use of (2)
matters, use the integer path from −8 to 8, a = 8, b = 0,
P(s,y) = y, Q(s,y) = max(−8,s−8), D(x,y) = ⌈max(0,x−y)/2⌉.
These operations preserve adjacency, including simultaneous moves.
They satisfy (3) and the bound for H, yet T² a = 8. This control
lacks the second interpolation law. It is no λβ model.
