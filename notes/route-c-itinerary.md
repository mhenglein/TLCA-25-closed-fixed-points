# Route C · Can the same exit pay forever? · 20 December 2026

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7885290125) · [Problem](../research/problem.md).
The numerical route constraints below permit an infinite itinerary
using **one** nondefault exit, with arbitrarily large padding, even
with a stronger two-route gap. This is a countermodel to a depth-only
descent. It supplies no λ-term, approval trace or merger. Q001 is open.

## A test across two visits

Use the route facts of [Release balance §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/release-balance.md#2-what-happens-after-a-shared-prefix)
and [Route discrepancy §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/route-discrepancy.md#1-which-comparisons).
At spelling x let E be the routes admitting a display to P, d their
least depths, and h the least raw print depth, assumed finite.
Common prefix lengths count choices. For distinct routes r,t in E
with common prefix i the gap says

    d(r) ≤ i    implies    d(t) ≥ i+h−2.                              (1)

Suppose a prefix map T from y to x adds ℓ to all common prefix
lengths and dₓ(Ts) ≤ ℓ + C + dᵧ(s). At y the old map L adds one,
fixes a route α outside E and costs at most B+1 in depth.
Let j be the common prefix of s and α. Then

    dₓ(Ts) > ℓ+j    or    C+B ≥ h+j−dᵧ(s)−3.                         (2)

Indeed s,Ls agree exactly j places. Apply (1) to Ts,T(Ls), then
use the two upper bounds. This also works if s=Ts at one spelling.

For example suppose T = Lₓᵏ R, where R includes one exit and padding
and adds at most c beyond its length. Let x's forward and reverse
comparison budgets be A and Bₓ. For each 0 ≤ m ≤ k,

    dₓ(Ts) + m A ≤ ℓ+j    implies
    c + (k−m) Bₓ + B ≥ h+j−dᵧ(s)−3.                                (3)

Delete m old steps using the [inverse bound (4)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/route-discrepancy.md#3-earlier-splits-force-their-own-witnesses).
This adds at most m(A−1) to depth and removes m from the prefix.
Use (2) on the shorter map. The hypothesis on R requires an actual
upper bound, including any work inside an already exposed exit.
A naked numerical shift of the address does not justify that bound.

## A necessary discontinuity even without a repeated address

Under a merger, for **every** s in E at y and j ≥ dᵧ(s) there is a t
splitting from s after exactly j places with dᵧ(t) ≤ j+1+h.
Take a shortest display and open its P along the canonical path up
to the split. In the next field keep the old wrapper and introduce
a print realizing h. Follow this other wrapper and its display.
Here take the raw minimum over prints obtainable by the exterior
expansions from a fresh field, as in the computation of δ(S)=1+h
in [Meeting prefix §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/meeting-prefix.md#4-the-first-exit-of-an-approved-input).

Take **any** map T adding ℓ to common prefixes, and write
g(s)=dₓ(Ts)−dᵧ(s). For every sufficiently large j take the t just
constructed. Since dₓ(Ts) ≤ j+ℓ, (1) gives

    g(t) ≥ j+ℓ+h−2 − (j+1+h) = ℓ−3.                                  (4)

Factor T into individual forward or reverse β steps on routes and
insertions into an already present wrapper of a finished field.
An insertion adds one to every depth. Indeed the outside binder
excludes literal P, and the old wrapper travels whole with only
internal work on its payload. Restricting a display through it
recovers the child display. Each directed step has increment in
{0,1} forward or {−1,0} backward. Thus at least

    ℓ − 3 + dᵧ(s) − dₓ(Ts)                                           (5)

individual steps increase their increment by one on the **same** t
compared with s. This follows by telescoping, with no contribution
from insertions. There are finitely many steps, so one such subset
works at arbitrarily large j. Each step in it has discontinuous
increment at the corresponding intermediate route, since intermediate
maps preserve or increase agreement. Negative lower bounds are vacuous.

In particular follow any [infinite itinerary](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/release-balance.md#3-an-interior-tag-and-the-cost-of-repeated-exits)
from a fixed display r. Invert any finite segment starting there,
including the specified paths at each reset. This gives T with Ts=r
and ℓ the number of choices. Thus at least ℓ−3−d(r) step occurrences
must have the above simultaneous changes. No periodicity of the
itinerary is needed. On a literal return Ts=s with ℓ>0 one can
drop the 3 as well. For any other u, Tⁿu agrees with s at least nℓ
places. By (1) its depth is eventually at least nℓ+h−2. Hence
g(Tⁿu) ≥ ℓ infinitely often by integrality, whereas g(s)=0.

This counts step occurrences, not distinct redexes in the source.
To exclude a whole group of steps one can subtract its maximum
possible change from (5). For example a decoding traversed backwards
costs at most five in this account **if** its forward increase at
the selected route is at most five. A bound just on minimum depths
over different routes does not suffice. No such exclusion is needed
in (4)–(5).

## A model with no unfiltered input

Take N ≥ 10, M=N+10, k=M+1, D=12k and h=D+M. Each state has all
infinite words on a countable alphabet as routes. The letter 0 is
old. It loops at X, P, S. In a pad of n levels above X or S it
consumes one level. Every nonzero letter at every state enters a
raw pad. Letters 1,3,4 go to the M-pad over X. Other letters can give
arbitrarily many copies of this or any pad of length ≥ M over S.
The destination of each nonzero letter is independent of the state.

Use W = 0ᵏ 1 0ᴹ of length 2k. E consists exactly of routes eventually
following W forever starting at X, together with the all-old route
at P. Every state and every finite prefix admits such a continuation.
At X and S the all-old route is excluded. Starting from X the route
W forever repeatedly takes the **same** exit to the padded X after k
old choices. No exit delivers P.

Give the all-old P route depth 0 and the repeating W route at X
depth D. Compute other depths backwards from these tails. Each
edge costs 1 except an old X edge starting a suffix

    0ʲ 1 0ᴹ u     with 1 ≤ j ≤ k.

Charge −1 if u is W forever, and 3 if u does not start with WW.
Otherwise keep 1. There is one override. If a 3 or 4 is followed by
M zeros and then W forever, every earlier edge costs 1. Hence at
**any** prefix of length i we can split with depth i+1+h, choosing
whichever of these two exits is different. Without this override,
charging earlier blocks could spoil this upper bound.
These prices describe differences of depths,
not negative distances. One W on the repeating tail costs −k+1+M=0,
so the definition is independent of where we stop. Every non-P tail
in E has depth at least D. Before the first discount all prices are
positive, and from that discount the cost to the canonical tail is
k−j ≥ 0. This also applies at P after an eventual departure.

The raw minimum is h. Through the M-pad one can attain M+D, and
an earlier departure starts another full pad. At S the least depth
is 1+h. Thus N+D is the minimum of padding parameter plus input
depth, and h is ten more, within the [threshold bounds](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/meeting-prefix.md#4-the-first-exit-of-an-approved-input).
At X the old map s ↦ 0s changes depth by −1 to 3, so A=Bₓ=2 suffice.
Indeed give the compared child on s depth max(d(s),d(0s)−1).
The child rises by at most two from d(s) and the enclosing field
rises by at most two from d(0s). Other children need no adjustment.
Raising depths preserves (1). The first-exit estimate also holds.
For j old X steps before an exit we need h ≤ d+(j+1)(A−1).
This follows by charging at least −1 per old step before a cost
of at least 1+h. In fact d>j since at most k steps are discounted.

## The gap at all splits

We get d(t) ≥ i+h+1 under the premise of (1). If t has an overriding
exit at or after i this is immediate. If the common state after
i steps is P then r must be all-old, as an eventual departure
would cost more than i. The exit at i on t proves the claim.

Otherwise the suffix of r has depth ≥ D. Hence the shared prefix,
priced on r, contains at least D/2=6k discounts. From the first
one r enters its repeating W tail within 2k steps. If t had an
overriding exit before i, r shares that letter. It must precede
the first discount on r, since no such letter occurs thereafter.
The shared repeating blocks would synchronize t and r forever,
contradicting the split. There are at least two full W blocks
before the split on this tail. On t the
last two such complete blocks both lack WW immediately after them,
since the next block is broken. They charge 2k extra **each**.
On t at most k discounts occur before the split. Indeed a discounted
run completed through its padding already forces the entire future
from that boundary. If the boundary is within the last two complete
blocks, the 1 marking it lies at a prescribed 1, so the future has
the same phase as r. If earlier, a whole shared block synchronizes
the phase. Either contradicts the split. Only a run whose padding
or initial letters extend across the split can contribute, at most k.
Thus d(t) ≥ i + D + 4k − 2k ≥ i+h+1.

## Comparisons of entire trees

Between non-P states use the identical words. Only the last k zeros
before the first exit can differ in price, by at most four each.
Every word in E there has infinitely many exits. This gives a
prefix-preserving bijection with uniformly bounded depth change.

For any chosen r in E at a non-P state, send the all-old ray of P to
r by swapping 0 with the next letter of r at each matching node.
After the first mismatch keep all later letters unchanged. This
tree isometry takes E onto E. The unmatched subtrees are non-P.
Costs along the shared prefix on the target differ from its length
by a bounded amount depending only on r. Before its periodic tail
there are finitely many edges. Along the tail only its last two
complete blocks before a mismatch and one partial block can change
from unit prices, by the same synchronization argument. The mismatch
edge costs at most three in absolute value. Then use the non-P
bound. This gives finite distortion separately for each comparison,
even for arbitrarily late splits. Our initial rule charging 3 on
the old X steps of **every** preceding block failed this test.
Here T prefixes W. Its increment is zero on the periodic route
but exactly 2k on any other route starting with WW.

[Checks](../experiments/route-c/itinerary.py) enumerate short prefixes,
compare the minima in distinct child subtrees and test late departures.
They use one approved and one default destination. The argument for
all words above is separate. The model leaves out term size, labelled
residuals, origin of a tag and the actual tests for an approval.
To exclude this itinerary one needs a further constraint, for example
on how far a single comparison can condition its depth change on the
remaining route.
