# How often could one comparison move the inspecting clock?

23 December 2026. #150. Base 34264cc. Continue the
[exposure strip](crossing-exposures.md) for the [inspecting clock](checked-index.md).
Even trajectories of actual meetings can have arbitrarily large rank
between two low ranks, as [the two trees](history-orbits.md) show.
This time use the **distances between two events of the same horizontal
path**. Test whether a bounded distance can be repeated infinitely often.
Start with just one ordinary horizontal contraction per cut, with no
bound on how many operands it copies or the number of vertical steps.
Try expanding the horizontal register breadth first to evade the test.
Also ask what survives for arbitrary width. For the original question,
even a time bound under a width assumption would still need control
of changes between approvals and coverage for unrestricted terms.

## Two conclusions

Write aᵢ for the vertical exposure and bᵢ for the horizontal move in
[the history calculation](history-orbits.md#reading-the-same-redex-along-a-diagonal).
The aᵢ need not have bounded ordinary size. Use r(e) at
a step of bᵢ for the rank on the binder when starting with all ranks
zero and reading b₀ ; … ; bᵢ in order up to that step. Keep the
chosen orders of the individual developments. Let H(i) count the
steps on the outside clock from projecting the first i horizontal
moves across a₀. Thus H(0)=0. Here and below a gap counts horizontal
moves, even when there are many ordinary contractions in one move.

* If the clock advances without bound and there is just one ordinary
  contraction in each bᵢ, then **the gaps between consecutive head
  steps tend to infinity**. This applies to every head step in the
  long inspections, including the individual supplies. In fact for
  any fixed length, eventually no step in any window of that length
  directly supplies another step in the window.
* Without any bound on the number of copies, if arbitrarily long
  intervals of moves have a fixed positive average advance, at least
  one infinite chain e₀,e₁,… with eᵢ in bᵢ and each eᵢ₊₁ a surviving
  copy of eᵢ has r(eᵢ) ≥ c(i+1)−1 for a constant c>0. Such a chain
  eventually avoids every meeting at its own cut. There must also
  be meetings at arbitrarily late cuts. The steps in them need
  not extend to an infinite chain.

There is a quantitative obstruction even for a sparse sequence of
advances. It does not by itself give a finite bound. See the binary
example below.

## Projecting a supply backwards

Use the single mark of [the supply test](shifted-stack.md). For
a chosen individual contraction e mark its result root and every
inserted root. Always retain any old application mark on its result
and any replaced variable's mark on its insertion. Other steps do
not copy their binder mark into their results. Write e → f if f
consumes a marked binder. In a single path this gives

    r(e) + 1 ≤ r(f).                                                    (1)

Suppose two events of a projected path have this relation. Then
their sources did too. To check this, mark just the source of the
first, and use no special marks on the other arm. At a strict
interchange the step mark follows every residual and the square
commutes. The operation prefixes the same bits at each surviving
root on either side by substitution and union, as in
[the bit calculation](crossing-exposures.md#focused-check). In a
coincident cell, keeping the bit of the source on the first path
and dropping it on the path through the other arm can only decrease
the marks there. The same holds for forgetting copies outside a
selected slot. All later transports are monotone in the incoming
marks. The binder on a residual of the second event carries its
old bit, or at most that bit after such losses. There is no need
for a converse. A marked path to an earlier copy of the very same
event could not supply a surviving copy of itself by this argument.

For consecutive advances of the outside clock there is a direct
supply. At the earlier stop its head redex was the unique redex
outside the payload. Its contraction creates the next one, by
exposing a binder on the result or substituting at an operator
variable. At the pulse the two copies of the final argument include
the new operator. Reductions in the payload cannot touch the head
binder. These assertions also follow by inspecting
[the stops](checked-index.md#one-redex-outside-the-moving-argument).
Thus the two corresponding events of the horizontal path supply
one another in time order. And between horizontal paths there is
an extra rule

    e → f  in b₁ ; … ; bₙ   implies   parent(e) → parent(f)
                                       in b₀ ; … ; bₙ₋₁.             (2)

Indeed the former is the restriction to the slot of the projection
of the latter over a₀. Prefixing or removing b₀ does not affect a
fresh single mark introduced at e. For ordered parallel developments
one can equivalently do the calculation by step rectangles. Two
copies of a single source event cannot directly supply one another.
In a development the steps are residuals of the initial choice,
and contracting one cannot mark the binder of another. Reordering
independent developments does not create such a supply.

At a meeting of aᵢ against bᵢ, the corresponding event of bᵢ satisfies

    r(e) < A,                                                          (3)

where A≥1 bounds the parallel rounds of a₀. Read the meeting with
horizontal labels. Every step on the other arm is then a residual of
a step of a₀, whose binder had rank below A. A residual in the cell
still has that same binder rank. If H is unbounded, (3) occurs for
arbitrarily large i. Otherwise all late squares would be separate,
contrary to [the clean path bound](crossing-exposures.md#a-bound-independent-of-the-number-of-cuts).
This use of the bound needs the actual inspection, as opposed to a
counter merely retaining its current numeral.

## One surviving contraction at each cut

Denote the contraction by its index. An empty horizontal move gives
empty moves forever after, so “at most one” would suffice. If p → q
with gap d = q−p > 0, (2) gives

    j → j+d                       for all 0 ≤ j ≤ p.

Therefore for **every** m ≤ q we have

    kd ≤ m   implies   k ≤ r(m).                                       (4)

Follow the chain from m−kd to m using (1). In particular any earlier
m with r(m) ≤ L forces m < (L+1)d. Given any proposed bound D on
gaps, take m ≥ AD satisfying (3). Every supply ending at q ≥ m now
has d>D. This proves both conclusions for one step. In this case a
move on the clock is at most one head step, by the parallel square
and the unique external redex.

## What positive density would require at arbitrary widths

Every horizontal move has advance ≤ B, the parallel length of b₀.
Suppose intervals [u,v) of arbitrarily large length give
H(v)−H(u) ≥ 2c(v−u) for c>0. In each choose an endpoint j in [u,v]
maximizing

    H(j)−H(u)−c(j−u).

This maximum is at least c(v−u), so the distances j−u are unbounded,
and every suffix [j−k−1,j), 0≤k<j−u, has at least c(k+1) head steps.
The final move contributes. Select the event of bⱼ₋₁ paying the
last head step and follow its ancestors back to b₀. The last k+1
moves give a direct chain of all those head steps ending at the
chosen event, lifted first to the horizontal path, then back another
j−1−k times by (2). It now ends in bₖ, at the selected ancestor, so
(1) gives rank at least c(k+1)−1 there. Use all finite sequences
of ancestors satisfying these inequalities from zero. Each cut
has only finitely many events. Arbitrarily long sequences give
an infinite one by successively choosing a child with unbounded
extensions. This does not require the bᵢ to have uniformly bounded
ordinary lengths. Equation (3) applies on that branch only finitely
often.

## A test of sharpness

Here is an abstract single sequence satisfying the rank and direct
supply conditions, even with growth and shrinkage of at most one per
move. It is not a construction of a beta strip. Let r(i) count the
runs of ones in the binary notation of i, r(0)=0. Increment changes
this by at most one, and r(2ⁿ−1)=1 for every n>0. Put

    t₀=0,      tₙ₊₁=tₙ+4ⁿ,      j → j+4ⁿ  for all j≤tₙ.

Use these tₙ as the only times of advancement. Then (2) holds,
and (1) holds with equality since tₙ=(4ⁿ−1)/3 < 4ⁿ/2. Adding 4ⁿ
inserts a separate run, including at n=0 when j=0. One can give
every positive rank its exact predecessor rank as well. Include
the arrows j → j+2ᵏ for every k≥1 and j<2ᵏ⁻¹, and 0 → 1. To
reach a number whose top run has more than one bit, also allow
j → j+l where l is any single run starting at bit k, with the
same bound on j (only j=0 for k=0). Removing the top run gives
the required j. All extra arrows still obey (1) and (2). The
positions of rank one allow arbitrarily late meetings under (3)
with A=2. This rules out deducing a bound on total progress from
these inequalities alone.

An alternative proposal was to locate each advancing clock at
one fixed position already active on the horizontal path, then
compare the times of the infinitely many root steps there. This
fails even for one initial parallel projection. Put
R=λs.(λx.s s) I with x unused. Start at R R and contract the self
application repeatedly, always inside the newly retained body.
The positions go strictly deeper. First removing the eraser in
both halves gives the usual Ω, and the projected path contracts
at its root forever. No fixed position has that behavior before
projection. The example concerns localization, not a clock with
inspections.

## Verification and limit

Lean 4.33.1 on 34264cc, from formal/ with lake env lean --stdin,
external Gaps.lean, SHA-256
68385eec686c77b629e6325d9a46f3b9a3ea835a667b1667343195abc415008e.
Gaps.shift, Gaps.lower, Gaps.gap and Gaps.sparse verify the
one-event argument from (1), (2) and the arbitrarily late rank
bounds. Axioms for sparse are propext and Quot.sound. The
interpretation by actual supplies, the arbitrary width argument
and the examples are ordinary proofs.

An advance may take arbitrarily many returns. A sparsity theorem
does not exclude using them all. Nor would a per-comparison
conclusion by itself control passage to other comparisons.
The unbounded case remains open. Test whether a concrete beta
strip can realize a sparse schedule with inspection, or if the
placement of the active sites rules it out. No counting result
follows yet.
