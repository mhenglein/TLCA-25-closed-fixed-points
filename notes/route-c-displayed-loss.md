# Every displayed visit has arbitrarily costly predecessors

21 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7900473216) · [Control](../experiments/route-c/displayed_loss.py) · [Problem](../research/problem.md)

Use the [serial list with the full negative test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/carried-activations.md#3-a-variant-with-measurable-costs).
A visit is a successful front address with a displayed route on its
approved input. Its successor is given by the [actual transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/return-across-prints.md#3-one-transfer)
with the installed decoding and supplied arms. Write p for the
[eventual tag height](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/route-discrepancy.md#4-a-signed-test-at-actual-positions)
restarted at zero on the input of each visit.

**Result.** For any visit of height h, two later approvals, fixed
independently of k, give the following consecutive visits for every
k ≥ 0 and n > k. Numbers above arrows count indicated choices before
departure. The arrows point in the direction of transfer.

    X at h   ── n ──▶   Y at h+k+3   ── k ──▶   original visit at h.

The same two approvals work for every display at the original address.
This strengthens the [individual loss example](route-c-floor.md) to
actual successive transfers. One comparison also supplies quadratically
many disjoint sites in one run, **each used for a terminal reading**.
All statements are ordinary arguments. Existence of even one visit in
this program is equivalent to a merger. Q001 remains open.

## The two approvals

Use the same construction as [the floor test](route-c-floor.md#testing-the-bound-on-displays).
At the original address j write T for the input. A print at i decodes
to lᵢ literal fields B on its input, including the first ten. In B[v]
do i+1 fronts descending with the old payload v. Replace only the last
new print by u to obtain Cᵢ[u,v]. Write ⟨r,s⟩ = λq.q r s with q fresh,
π₁,π₂ for projections, I for identity and Ω for the usual self-loop.
In T[d] wrap each syntax node, even a variable, in an application of
a fresh d. For instance an application becomes d (u[d] v[d]). Set

    G = λg d.⟨T[d], g g (d I)⟩,       z = G G I,      J(t) = ⟨T,t⟩,
    Y(t) = V V t Ω,        V = λy t o.Cⱼ[B^lⱼ[π₁ t], y y (π₂ t) o].

Open z to J(z) by two heads, stripping the identity at every node
and contracting the tail I I. Leave every original T redex alone.
Submit Y(z). Use three heads and project the two copies of z to
T and z. On the other arm do the fronts and decode j. The old
restriction is empty. Take an approval m > j. Next submit

    X(t) = R R t Ω,        R = λs t o.Cₘ[B^lₘ[Y(t)], s s J(t) o]

at t = z. Use three heads. The other arm does the fronts, decodes
m and opens z once in the old X(z). These give X(J(z)) at the same
old wrapper. Take an approval i > m. Both certificates work for
any required finite walk. The controller steps leave the old call
available before register work. At Y the pending projection can
be completed there. At X an opening commutes through the heads into
both copies, under J in the next call. The last Ω excludes the normal
final operand of the gate before the binder, and the binder persists.
This is the [negative walk with these heads](route-c-directions.md#three-submissions-in-order).
In particular the approvals do not need the display or k,n.

## Exact heights and the return to j

Let s be the given display on T. On Y(z) take k old choices, then
the j exit, its literal layers by old choices, then s on the selected
entry. At X(z) first take n old choices, then the m exit and its old
layers, then the same Y choices. Use the input arm for these displays.
At the m exit the register is Jⁿ(z). Taking k tails and a head
selects a copy of T. Denote the displays by yₖ and xₙₖ.

The first transfer removes the n old choices, including their
transports. In detail an opening of the stored z before the X heads
goes to an opening at the m exit and one in the old register under J.
A projection of a pair keeps just its selected copy. Thus pulling
back the chosen continuation along the restriction opens the same
entry if still required and can omit an opening of a discarded tail.
This proves xₙₖ = Lⁿ x₀ₖ for the indicated insertion L, by induction.
The supplied arm at the m exit uses the actual decoding of m. Pulling
back and decoding forward therefore gives exactly yₖ. At Y the old
restriction is empty and each projection of the tail returns z.
The j exit similarly returns s. No alternative proof of equivalence
between the chosen terms is used to identify the transports.

At entry u of the z stream, numbered from zero, the operator G has
root height u. Its proper interior is untouched. Its application to
the other G gives the d binder height u+1. Substituting d puts
height u+2 on each stripping identity and on the operator of d I.
Indeed the original d argument is I at zero, and thereafter the
previous d I produces an I of height u+2 at entry u. The two g
insertions give the next G copies height u+1. Prefixes from moving
a whole stream can raise only its outer application root, hence
the resulting pair root, without entering either component.
These statements follow by induction starting with the literal z.

Each identity stripped from T[d] now leaves height u+3 at its node.
Thus **every proper node** of T starts the continuation with that
same height. In a literal entry of J it starts with zero. The
whole T root can acquire extra prefixes from projections, but under
internal reduction a root discrepancy can only stay at the root.
The observed tag is strictly inside. The maximum updates commute
with adding a constant everywhere. Consequently, for h = p_T(s),

    p_Y(yₖ) = h+k+3,        p_X(xₙₖ) = h+k−n+3              if n ≤ k,
                            p_X(xₙₖ) = h                    if n > k.

## One run and arbitrarily many visits

Expose N successive X fields along the old choices. At level n
starting at zero the m alternative contains Y(Jⁿ(z)). On the input
side this is literal prefixing. From the raw side take the supplied
decoding and n register openings. These are the actual projected
copies by the same square. For every k < n the kth entry has
proper heights zero on the input side and at least k+3 on the raw
side, even restarting at zero on the decoded Y. In that very entry
choose a proper site maximizing the eventual reading of s on T.
Such a site exists by the maximum formula and root isolation.
Its contribution on the other arm is larger by at least k+3.
The terminal reading on xₙₖ therefore uses that exact site.

With N = 2l+1, levels l+1 through 2l and entries l through n−1
give l(l+1)/2 disjoint sites with difference at least l+3.
For each fixed k these readings are on **one shift orbit**. In
particular a single orbit supplies arbitrarily many consecutive
large discrepancies by choosing k and N sufficiently large.
This strengthens the finite simultaneous example of
[Route discrepancy §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a883ce2e3c9d62b5660013cb355b2050eb214359/notes/route-discrepancy.md#5-can-one-comparison-supply-arbitrarily-many-large-differences)
conditionally with every nondefault instruction subject to its negative test.

Repeat the construction with i in place of j. The addresses can be
chosen before any k,n. Working backwards from any visit produces
an infinite past with independently prescribed peaks h+k+3 and
returns to h every two transfers. The construction is effective
given the initial visit. It uses increasing addresses **backwards**.
Every finite segment is traversed by one display. This gives no
infinite forward sequence of these particular blocks.

For h = 0 under a merger, first use a default front in place of j
and take T = P with its canonical display. On Y's two arms join
the projected P and the decoded S using the assumed merger.
This affects only the exit, leaving the repeated old steps unchanged.
The X and Y heights and the transfer X → Y still hold. Start the
backwards construction at this X visit. The Y exit uses the merger proof here.
There is no need for a successful front on P itself. At the base the contributing site
is literally the observed r in the right half of P.

The earlier-input bound of [the floor test](route-c-floor.md#a-bound-from-any-other-print)
explains the limit. In every ordinary block the low display enters
the earlier T via literal choices. With the increasing guards there
it cannot minimize. The argument leaves open whether large savings
can persist **forward from a minimum**.

Run `python3.12 -B experiments/route-c/displayed_loss.py`. It uses
the actual tag with a smaller normal gate code and two-slot fields.
It checks both openings of the terminal, all 15 simultaneous entries
through level five, the shift boundary and nested additions. It
omits the printer, approvals and global count.
