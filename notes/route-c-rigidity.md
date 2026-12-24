# Route C · A displayed return acts exactly on late continuations · 20 December 2026

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7885901607) · [Problem](../research/problem.md).

For the tagged single list, a return T fixing a displayed route acts
on a whole sufficiently deep subtree by inserting its number of
canonical P choices. This includes **all continuations**, even ones
with no display. In particular two such returns of equal length agree
there. For a positive length ℓ and any other displayed t,

    d(Tⁿt) − nℓ eventually stays in one interval of width three.

This strengthens the [logarithmic estimate](route-c-late.md#a-comparison-and-its-powers).
It does not decide whether any authorized cycle has a displayed
route. These are ordinary arguments with the post-reset route facts
below. Only the numerical conclusion needs the merger and gap bounds.

## Path conventions

Use the [literal syntax](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/meeting-prefix.md#1-a-tag-with-a-known-origin)
and [specified transports](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/return-across-prints.md#1-the-program-and-its-routes).
P = H Q, H = D D, with D,Q closed normal. Write o for the old
route of P and O for the map inserting one old choice by the
prescribed opening P →* B[P]. A display A of s at X is a specified
path X →* C[P] through j selected finished fields whose continuation
by o gives s. Also write A for the inverse transport after inserting
the selected wrappers. This sends P routes bijectively onto the
routes at X agreeing with s through j choices. Composition is right
to left. Thus A O is the display extended by one prescribed opening.

We use additive labelled completion, persistence and reflection of
selected wrappers, and the [reset rule](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/key-feedback.md#4-routes-under-a-directed-bound).
At a common labelled endpoint agreed selections are at the same
positions after exterior completion. In a finished field each old
wrapper travels whole and once. Along a further path its payload
has only its own internal reduction, with no supply from outside.
This holds also on the way to a completed extension by factoring
the front and back blocks. We keep local names fresh.

## At literal P the equality is immediate on the entire subtree

**Claim.** Every length-k display of o at P induces exactly Oᵏ.

First recall the [generation test from #175](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/175#issuecomment-7885824504).
Mark the initial H with generation 0. At a marked contraction

    (λr q.q J I I I (q J C K I r (r r q))) D

of generation i, colour the outer binder of the bare D supplied
for the tag with i. Mark only the new D D under q with i+1.
Other steps retain colours on surviving lambda nodes, copy or
discard whole marks and never mark by pattern matching. The rules
commute with the additive residual squares. Indeed a marked call
has closed normal halves. A contraction around it may copy it,
erase it or change a root weight. Acting before that contraction
gives the same annotated copies as firing the residuals afterwards.
Inside it there is no competing step. The tag colour is copied
with its lambda and has no effect on the arithmetic.

For completeness the terminal H of the proposed display must be
marked k. Compare arbitrarily long canonical extensions from its
terminal with the canonical path from P, using a joint additive
and coloured completion. The routes agree at every depth, so at
level k+n the rigid tags coincide. They are normal under a permanent
variable head. The canonical tag has colour k+n. If the alternative
terminal has an unmarked H it has no mark anywhere inside P, since
there is no other redex. Its future tag colours are then drawn from
a finite set, impossible. A marked H of generation g gives colour
g+n, forcing g=k. This reasoning concerns the final call only.
Other copies, even copies of generation k, may have fired earlier.

Now project the canonical k openings against the proposed display
by the [residual rectangle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/b0784900d6a3058a5d6cf667642d3282cb65ffed/notes/terminal-forks.md#2-finishing-without-opening-the-next-call).
The steps projected **from the canonical path** can fire marked
calls only of generations below k. To check this in one square,
take subsets of existing redexes and develop inside first. A shared
redex is gone on both outgoing edges. Any residual of an unshared
marked redex retains its generation. An ordinary redex cannot have
a marked residual. The only new mark is made at the application
r r inside a normal half, which was not a redex. Substitution
moves an existing mark whole. The same check iterates across each
row and column. Newly enabled redexes are not part of the residual
development.

Consequently on the proposed-display side the projected steps leave
its terminal P untouched. Its only redex is marked k. Finish the
exterior without work inside that payload. On the canonical side
the same selected position also started at a marked k terminal.
Its restriction must end at the same marked k call applied to Q.
It cannot have taken a first step. That would fire the sole mark
and every further mark there would have strictly larger generation.
At k=0 use the entire term as the payload.

Thus at the common completion the two terminal restrictions are
empty and their surrounding selections agree. For **any finite
continuation** perform its witnessing reduction in this very payload
on both arms, with the common inherited weights. The positions
still agree. Resetting the initial weights on the continuation
does not change the transport. This proves the claim by truncation.
No substitution into an arbitrary earlier β-expansion is needed.

## At an arbitrary source equality holds after finitely many choices

Let A,B be displays of the same s at X of the same length.
Complete them by additive residual squares and finish the exterior.
Restrict the two arms to their last selected payloads. We get

    P →* V ←* P

with o transported to the same route at V. That route has a display
by forward projection. Choose one of length m. Prepending the two
restrictions gives two length-m displays of o at P. By the claim
both act as Oᵐ. Hence

    A Oᵐ = B Oᵐ.                                                      (1)

This uses the common continuation at V, not independence of arbitrary
unlabelled paths. A finite m can be found by projecting o along
one restriction using the marked parallel squares. The conclusion
persists for any larger m.

## One bound for every power

Take a [section](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2bc131d9373a716dadbb27160c5318b5f3fa0674/notes/return-across-prints.md#5-deciding-a-specified-cycle)
T via X →* C[Z] and v : X →* Z, inserting ℓ choices. Suppose Ts=s
for a displayed s. At Z choose a display of the image of s under v.
Prepend v to obtain a display A of length j at X, and prepend
the arm through C to obtain B of length j+ℓ. Then T A = B on all
tails by construction. Apply (1) to `A O^ℓ` and B. For R = A Oᵐ
of length b=j+m we get

    T R = R O^ℓ,                 Tⁿ R = R O^(nℓ).                      (2)

One may use **any** chosen initial display of s instead of A after
extending both to a common length and applying (1) again. Thus
finitely many returns fixing s can use one common R by taking
the largest required extension. They commute on that subtree.
In particular every length-zero loop fixing s is the identity on
a whole neighbourhood of s. A loop moving routes arbitrarily close
to its fixed route would certify that the latter is not displayed.

For ℓ>0 and t ≠ s in E(X), choose n₀ with n₀ℓ ≥ b. Then `T^n₀ t = R u`
for a displayed u ≠ o, since T adds ℓ to agreement lengths. By (2),
`T^(n₀+i) t` is given by the display R extended by iℓ canonical openings,
with **the same** tail u. Apply [the whole-subtree estimate (1)](route-c-late.md#the-whole-subtree-at-a-display)
to this extended display of s. For all i ≥ 0,

    b+d_P(u)−3 ≤ d_X(T^(n₀+i)t) − iℓ ≤ b+d_P(u).

The chosen displays need not be shortest. The estimate does not
claim that the normalized depths are eventually constant.

## Different comparisons on the same itinerary

Choose a display Aᵢ of length dᵢ at every visited spelling Xᵢ.
For a section Tᵢ mapping its next displayed route to the current
one and inserting ℓᵢ choices, there is a finite threshold cᵢ with

    Tᵢ Aᵢ₊₁ O^(q−dᵢ₊₁) = Aᵢ O^(q+ℓᵢ−dᵢ)       for every q ≥ cᵢ.

Indeed form the two displays through the join as in (2), now at
different spellings. Extend their common terminal by enough old
choices to identify each with the chosen display at its own source
using (1), after equalizing lengths there. Increase cᵢ if necessary
so both exponents are nonnegative.

For a segment from Xₙ back to X₀ the threshold for q at Xₙ is thus

    max over 0 ≤ i < n of (cᵢ − ∑_{i<j<n} ℓⱼ).

At each step the depth already inserted counts towards the next
threshold. On that entire subtree the expression at every visit
uses the same P tail. For a noncentral displayed competitor the
depths corrected for inserted lengths lie in one interval of width
three. In particular a finite collection of these specified maps
and chosen displays has a single sufficient threshold for all
composable strings. There is no uniformity here over infinitely
many different cuts or comparisons.

[Checks](../experiments/route-c/rigidity.py) use the literal D and a
smaller normal two-pass Q with a duplicated, then discarded argument.
They compare every terminal node weight, the surviving mark and the
tag colours through four openings. The named reducer independently
replays selected paths. This probes the marking argument, not the
installed printer. The open question is whether the actual repeated
decoder comparisons can be shown to act differently on arbitrarily
late continuations, or must have the same action as (2).
