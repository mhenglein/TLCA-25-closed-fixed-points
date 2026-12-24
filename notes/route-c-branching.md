# Route C · Ordering the costs of nested departures · 20 December 2026

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7885685360) · [Problem](../research/problem.md).
A single fixed comparison can pay for only finitely many of the
nested changes below, even if they alternate between its two arms.
This rules out a proposed repeated return and restricts every
nonperiodic itinerary of the padded one-list candidate. It does not
decide the merger.

Use the hypotheses and actual transports of
[All departures after one display](route-c-late.md).
These are ordinary arguments in pure λβ. Assume a merger. Let h ≥ 15
be the minimum raw display depth, E the displayed routes and d
the least display depth of an individual route. If r,t in E have
common prefix length k, we use two facts.

* If d(r) ≤ k then d(t) ≥ k+h−2, by the
  [gap](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/release-balance.md#2-what-happens-after-a-shared-prefix).
* Along a specified forward path each parallel round raises d by
  zero or one. If the final depth of r is at most k, the **whole**
  increase of t is at most three, by [the comparison bound (2)](route-c-late.md#a-comparison-and-its-powers)
  applied with no inserted choices and the forward endpoint as Z.

## A finite budget on one branch

Identify routes along a fixed join X →* Z ←* Y with b and c parallel
rounds. Take routes rᵢ in E leaving one common branch at strictly
increasing kᵢ. Equivalently, rᵢ and every later route agree exactly
kᵢ places. Keep the indices with

    pᵢ = kᵢ − min(d_X(rᵢ), d_Y(rᵢ)) ≥ 4,
    |d_X(rᵢ) − d_Y(rᵢ)| ≥ 4.

Group by the cheaper side. In any finite nonempty subsequence with
X cheaper, let l be its last index. Then

    b ≥ ∑_{i before l} (pᵢ−3) + d_Y(rₗ) − d_X(rₗ).                   (1)

Here and below the sum is over the chosen subsequence. In particular
there are at most max(0,b−3) such indices, and max(0,c−3) with Y cheaper.

Indeed the X arm must raise each depth at least four since the Y arm
cannot lower it. Let τᵢ be the first round reaching the fourth increase.
At round τⱼ for a later j the current depth of rᵢ must exceed kᵢ.
Otherwise the second fact bounds the increase of rⱼ by three on this
initial path. Hence τⱼ ≥ τᵢ+pᵢ−3. Start at τ ≥ 4 and allow the last
route to finish its required increase. This proves (1). No incidence
between redexes on the two arms is needed.

For example take two margins of four. Raising both routes by four
in four rounds would put the earlier one **at** its split depth.
Apply the forward bound from the initial term to this very fourth
round, with the earlier route as the reference and the later one
as the competitor. Equality at the threshold is enough. The later
route could have risen by at most three. Testing only the final
join after both have passed their splits would miss this obstruction.

## Consequence for every approval

Let L be any return at X inserting ℓ ≥ 1 choices, with arms

    X →* C[Z],             v : X →* Z in b parallel rounds.

It transports along v, inserts the choices, then pulls back along
the first arm. Let α be its unique fixed route, obtained prefix by
prefix. For any displayed r ≠ α put k = lcp(r,α), p = k−d_X(r).
When ℓ ≤ h−2,

    ∑_{r with p ≥ 4} (p−3) ≤ max(0, b−h−1+ℓ).                         (2)

In fact r,Lr split at k because Lr agrees with α for k+ℓ places.
For p ≥ 4, the gap gives d_X(Lr) ≥ k+h−2. Prepending the first arm
gives d_Z(vr) ≥ k+h−2−ℓ. So the increase along v is at least
p+h−2−ℓ ≥ 4. No two such r can leave at the same k, since their
agreement would be at least k while both depths were below k.
Apply (1) to any finite sorted subfamily with the other arm empty.
The last increase is at least (p−3)+h+1−ℓ. This proves (2).

In particular at an approval, ℓ=1 and b is the cost of the restriction
to the designated child. At most max(0,b−h) displayed routes can
follow the repeated choices for four or more places past their own
minimum depth. The bound concerns **all** displayed routes at that
input under this comparison, with no minimality among instructions.

Apply [Return across prints §§3–6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/return-across-prints.md#6-forcing-repeated-large-alternatives)
with its padding rule (8). Choose its quota qᵢ=bᵢ+uᵢ for any positive
computable uᵢ, using zero for bᵢ at failed trials. In any suffix of
an itinerary with no state repeated, the same finite horizon there
now contains **more than uᵢ rises at one address i** satisfying

    fᵢ < k ≤ d+3.                                                       (3)

Indeed the quota gives more than qᵢ rises there. The routes at that
address are distinct, since the state is the address and the route.
Remove at most bᵢ exceptions using (2). Here a rise means that the
next padding plus depth does not decrease. The original lower bound
k>fᵢ holds on every rise. Repetitions of an identical state would
invalidate this subtraction.

## Why swapping the two subtrees at each return fails

Take a fixed join as in (1). Try to repeat one pair of prefixed
subtrees so that a cheap route on X becomes a cheap route on Y at
the next level, then back to X, indefinitely. More precisely, on
a common branch suppose rᵢ leaves at k+iL for i ≥ 0, L ≥ 1.
On X for even i and Y for odd i require depth at most a+iL,
where k−a ≥ 4 and L ≤ k−a+h−6. This is impossible.

For i ≥ 1 the gap on the preceding cheap side forces depth at least
k+(i−1)L+h−2. This exceeds the new cheap bound by at least four.
Apply (1) to both subsequences. In particular, two prefix maps
adding L choices, one from Y to X and the other from X to Y, cannot
act as the **same map** under the join and each add at most L to
depth if a starting route of depth a on X splits from its image
after such a k. Iteration would give exactly this sequence by
prefix preservation. Agreement only along this orbit also suffices.

A numerical test uses L=k+1+M, h=M+L. Start at depths (L,0), swap
the columns and add L at each step. The rows pass all pair gaps.
They represent the proposed swap of the continuation with a padded
exit, allowing the whole remaining tree to switch sides each time.
The signed discrepancy has constant magnitude L. Merely allowing
both arms L rounds could reconcile all endpoint depths by increasing
the lower column simultaneously. The intermediate fourth round
already violates the forward bound. Even arbitrarily many fixed
rounds cannot suffice by (1).

[Tests](../experiments/route-c/branching.py) check 792 such rows
and use breadth first search over unit increases for 252 small
schedules. Margin three really allows simultaneous fourth increases
in the numerical test. These are tests of necessary conditions,
not a λ implementation. An authorized return need not interchange
the subtrees under one fixed join. It can change the correspondence
on other routes or pay extra on successive transfers. Excluding
those possibilities, and rises in (3), remains open.
