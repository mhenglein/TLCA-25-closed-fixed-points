# What survives a repeated comparison?

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7900086604) · [Control](../experiments/route-c/return_cut.py) · [Problem](../research/problem.md)

For arbitrary comparisons the opening has a single lineage of contractions
contributing inside the child forever. The return can disappear arbitrarily
late. A finite test can certify disappearance in advance. This removes the
[register hypothesis](route-c-register-joins.md) for these conclusions.
It leaves the case of sustained returns open. Ordinary arguments in λβ.

## Two tests on the same square

Take finite paths a : x →* T[U], b : x →* U. Here x,U are closed and
the selected proper child travels exactly once in every continuation
of T[U]. Its changes are precisely the internal steps. This includes
the old payload in the finished J field of
[Key projection §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-projection.md#1-reductions-to-keep).
Use actual residuals r/s of r across s, deleting coincidences and
developing copies inside first. Retain parallel groups and fix the
order throughout. With semicolon denoting path composition put

    e₀ = id,      eᵢ₊₁ = b ; (eᵢ/a)|U,      xᵢ = end(eᵢ).
    eᵢ₊₁ = eᵢ ; dᵢ,                         pᵢ = a/eᵢ.

The prefix assertion follows by induction, projecting each new suffix
across the opposite residual at the preceding corner. Restriction to
the travelling child preserves concatenation. Thus d₀ = b and

    pᵢ : xᵢ →* Tᵢ[xᵢ₊₁],     pᵢ₊₁ = pᵢ/dᵢ,     dᵢ₊₁ = (dᵢ/pᵢ)|child.

The exterior need not be finished at this corner. Write Pₙ,Dₙ for the
original steps of a,b respectively with descendants in pₙ,dₙ. Both
sets decrease. Track ancestry of steps even when their positions change.

Give syntax nodes initial heights w ≥ 0 in the integers. For a set S of
steps, rˢ(w) gives final heights, charging those steps one and others
zero. Write r⁰ for all zero charges. A contraction with binder height v
and charge c takes maxima with v+c at the result and at each insertion.
Also take maxima with the application and replaced variable heights at
the respective roots. Other heights travel unchanged. Price is the
largest height ever present. Use [Repeated residuals §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/repeated-residuals.md)
with charges inherited on copies. Pointwise,

    (r/s)ˢ(s⁰(w)) ≤ (s/r)⁰(rˢ(w)),    price(r/s,s⁰(w)) ≤ price(r,w).

Here S on the left denotes descendants. Coincidences can only lower the
left side. Unit charges are artificial throughout these tests.

For any finite n, seek w on x in each row independently.

    Opening     aᴾⁿ(w)|U ≤ b⁰(w)        off the root of U     impossible
    Return      bᴰⁿ(w) ≤ a⁰(w)|U        on all nodes          implies some dⱼ empty

Both are decidable. Each output is a maximum of starting variables
plus nonnegative integers. Choose one right predecessor per row to
dominate every left summand. Draw an edge from each left variable to
that predecessor weighted by the increment. A choice works iff no
cycle has positive weight, by taking greatest incoming path weights.
Any solution gives a choice by taking right maximizers.

**Opening.** Suppose it passes. Set wᵢ = eᵢ⁰(w). Starting pᵢ at wᵢ
costs at most price(a,w) with charges Pₙ. The final child heights
off its root are at most

    ((eᵢ/a)|U)⁰(b⁰(w)) = wᵢ₊₁.

Indeed projection first gives the same expression with aᴾⁿ(w)|U as
input. A discrepancy confined to the root stays there under internal
reduction, since the root is never a contracted operator binder.
Exterior contributions can only reach that root.

From i = n on every pᵢ step has unit charge. Run pₙ then pₙ₊₁ inside
its child, and so on. The same bound holds by monotonicity, since
any extra root value already lies within the bound. Infinitely many
steps must occur, as eventually empty openings would give infinite
proper descent in one finite term. This contradicts
[bounded-height termination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/erasure-transfer.md#1-a-finite-part-of-the-labelled-reduction-graph)
with pruning threshold one above the bound. No pruning occurs.

**A coherent choice.** At every i restart with pᵢ,dᵢ and n = 0.
At zero input some single opening step charged alone must raise a
proper child position. Indeed all-unit positivity at an output requires
a positive increment along one predecessor path. Such a step at i+1
has an ancestor with this property at i. Charge only that ancestor
and project over dᵢ with zero charges. Its copies include the chosen
step. By the pointwise inequality a positive interior value requires
one before projection, since dᵢ₊₁ cannot move a root value inward.
Finite branching gives one infinite lineage. This identifies neither
a unique position nor a step eligible for the printer's actual charge.

**Return.** Charge just Dₙ on b and inherit along the recurrence for e.
Then price(eᵢ,w) ≤ price(b,w) by induction. After b start the internal
projection of eᵢ across a at heights dominated by a⁰(w)|U and use the
price inequality. Restoring unit charges adds at most n|b| to this
bound. The omitted steps occur only in the first n increments, with at
most |b| groups per increment. Inside first, firing one group adds at
most one to the discrepancy, as the remaining operator binders in the
group are untouched. Bounded-height termination on the nested paths
now forces some empty increment. All later increments stay empty.
Conversely if dₙ is empty the return test at n passes at zero.
Hence eventual stopping is equivalent to passing at **some** horizon.

## Consequence for the two-list printer

Use the [first-pair convention](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/free-substitutions.md#1-measuring-at-the-first-pair).
F[x] = ⟨G[x],J_B[x]⟩ with B = G[Ω]. Let C₀ bound the supplied path
lengths from B to the initial sites in T, including auxiliary keys.
For any computable finite horizon chosen from the comparison data,
run the return test before padding. On success compute the first j
with empty dⱼ by iteration. Require the trial index k ≥ C₀+j|b|
on that branch. Failure requires no extra padding or rejection.

Indeed eᵢ has at most j|b| groups for every i. Projecting across a and
completing the exterior as in [Key projection §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/key-projection.md#4-uniform-bound-on-the-projected-return)
costs at most this many rounds at every site beyond C₀. Use one
all-redex wave per group, finishing generator blocks separately with
no internal work. New threads copy their current value. Omit extra
work in the old payload. This uses the printer's directed cost d,
bounded above by counting all rounds. If h = d(B,A*) is finite,
a minimizing ordinary release at k allows only L = h−k−1 further
paid rounds to the protected call R. Entering any other slot would
give h ≤ C₀+j|b|+L ≤ h−1 by its first key comparison with A*.
Thus the old child is forced at every depth, excluded by the linked
negative tests. In this padded version a minimizing ordinary trial
must fail **both** tests at the chosen horizon. We have no computable
horizon catching every eventual stop.

## An arbitrarily late stop

Use applications associated to the left. With f,g bound outside, put

    I = λv.v,     W(x) = λp.p x I,      H = λx.f x (x W(x)),
    T = λy.g y (y (λx u.u H x)),        D = λf g.H T.

In six contractions H T becomes f T (g W(T) (H T)). Use four
turns inside D, always on the recursive call. The first step of each
turn is eligible even for the printer, by f = g = λu v.u.
The [finite calculation](../experiments/route-c/return_cut.py)
propagates all starting variables symbolically by the root rules.
At address 00111111101001 (0 for body or left, 1 for right)
each of the 23 initial predecessors is strictly inside D and occurs
with positive increment, charging only these four steps. To reproduce,
start each node with its own singleton (address,0), replace maxima
by multiset unions and add the charge on the two binder transfers.
Zeroing charges retains exactly the same support.

Take N ≥ 1 registers initially D. Write V(z) for a reduct of B
with an exposed tag z at z = D. Specifically use the released
Q(B,D) of [Fresh guards §6](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/fresh-guards.md#6-the-unrestricted-printer-can-pay-at-every-level)
in a front expansion of B, replacing only the D in its last Ω D
by z. This release can be made first with empty return. Put

    Y = λy r₀ … rₙ₋₁ t.⟨G[y y r₀ … rₙ₋₁ t],
                          J_{V(r₀)}[y y r₁ … rₙ₋₁ r₀ t]⟩,
    x = Y Y D … D (Ω I),                      n = N.

For a open this pair and perform the four turns only in the last
register of the old J child. For b perform them in the last register
of x. This is a fixedness comparison. On F[x] take b there and
reduce both threads from B to V(D). No auxiliary is required.
The return moves one place left per projection. Thus eᵢ advances the
last min(i,N) registers once each. When it reaches the first register,
the copy rotated to last coincides with the work in a and cancels,
while the thread copies receive the work. Hence d_N is first empty.

At every earlier horizon all b steps survive. On proper coordinates
of the unadvanced registers the return inequality requires
w₀ ≤ … ≤ w_{N−1} by rotation. At the displayed address of the
advanced register it compares the charged output from the last
register to the zero-charge output from the first. The positive
increments on the entire support contradict this. At N zero works.
So even the first passing horizon is unbounded for fixed |b| = 24.

The script checks the four turns with two reducers and projects real
β paths for N = 1,…,4 with a two-child stub retaining the first
register and the selected child. It does not simulate the lists,
certify the general proof or show a merger. Q001 remains open.
