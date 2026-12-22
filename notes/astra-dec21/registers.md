# Literal returns miss a full copy of the closed β-quotient

22 December 2026 · [Question and external proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7936825402) · [Installation](install-registers.md) · [List notation](onto.md#2-a-single-operator).

## Question and answer

Consider an attempted two-class operator. Plant one fixed class by a
special link, and make all calls and all terms with positive literal
cycles collapse to a second class. Could every remaining fixed class
have some spelling that passes the cycle test?

**No.** For the list and the decoder condition below there is an
injection from all closed β-classes into fixed classes missing both
designated points. In each of these further classes **no spelling**
passes the cycle test. Separation of the designated points is unnecessary.

This is a different installation from the original Meeting-prefix P and S,
from the [onto construction](onto.md), and from the [printer accepting
all proofs of β-fixedness](certified.md). The last two include other kinds
of links. There is no conclusion about their counts from the present test.

## Fixed syntax

Use finite pure λβ, with capture-avoiding substitution and with the
indices, list L, literal pairs and α of [§2](onto.md#2-a-single-operator).
Write Nⱼ = λh.h I … I with j+1 arguments, u₀ = N₀ and
uⱼ₊₁ = λh.uⱼ h I. The two sides of the list have raw programs

    uⱼ I Cδ uⱼ ⟨uⱼ,δ⟩.

Here Cδ and δ are closed and rigid under a parallel step on each side.
The two sides need not be distinct. Choose them and n once and put

    F[x] = Ω (L[αx]),     F = λx.F[x],      W = Ω n̄,       Y = F[W].

Brackets denote literal substitution. Use F⁰[z] = z and
Fᵖ⁺¹[z] = F[Fᵖ[z]]. Call z a competitor when z is literally W, literally Y,
or has a finite reduction z →* Fᵖ[z] for some p > 0. This last test is
on a representative, not its class. A certificate ending in p nested
applications of the abstraction F suffices by contracting these applications.

The only dispatch condition, called **Installed**, is that for each
side δ and j the literal ready term

    Cδ Nⱼ ⟨Nⱼ,δ⟩

is β-equal to the filler ⟨1̄,I⟩ or reduces **forward** to αz for a
competitor z. A proof of β-equality to a live packet alone is insufficient.
The [installation argument](install-registers.md) describes how to print
the link W to Y, the calls S(t) to U and all certified z to U. The actual
guarded calls S(t) reduce in nine parallel rounds to F[S(t)] and U = S(I).
They are therefore competitors in the same fixed syntax. No assumption
about how often any packet is printed occurs in the theorem.

## The family

Write K = λx y.x and let t be an arbitrary closed tag. Use fresh binders.

    θ = λx.K(x x),       r = θ θ,        R₀ = r,       Rᵢ₊₁ = K Rᵢ,
    N = λv s t.F[v v (K s) t],           Xᵢ(t) = N N Rᵢ t.

All three applications in Xᵢ open to F[Xᵢ₊₁(t)]. Since r → K r we also
have Xᵢ(t) →* Xᵢ₊₁(t). Consequently all Xᵢ(t) are fixed under F and are
in the same class for fixed t. The tag is a real operand. No observation
of it by a normalizing context is needed.

Write μ(a) for the least number of syntax nodes among forward reducts
of a, counting one node per variable, abstraction or application. Then

    μ(Rᵢ) = i + 11,
    μ(Xᵢ(t)) = 2 μ(N) + μ(t) + i + 14.

This does not make μ an invariant of β-conversion. The calculation
compares minima of reduct sets of different sources. The second formula
works for any open template f in place of F[·] whose every reduct retains
the hole and whose every closed filling has no abstraction reduct.

To see the source of the lower bound, a surviving hole cannot consume
a filling with no abstraction reduct as an operator. Pull each exterior
reduction through the filling, retaining a possibly further reduced copy
at a surviving occurrence. The argument works with free parameters, so
it also applies inside a binder waiting for a tag. A shortest reduct
cannot have passed the unfolding that leaves a strictly smaller copy of
the recursive application with the added K layer. In the intermediate
pending forms one must count disjoint copies of the separate operands,
including the tag, even before the last argument fires. The formal
statements `leastTaggedShape` and `actualTaggedMinimum` give the precise
induction and lower bound. Conversely reduce the two occurrences of N
and each operand separately, leaving all three applications intact.
The live-hole hypothesis for the list follows by following its old
payload at unfinished stages as well as after each whole expansion.

## The comparison that cannot recur

For a fixed t suppose a competitor z is β-equal to some Xᵢ(t). Take a
join and minimize k, the number of parallel rounds from **z alone**,
over all such comparisons with any competitor and any i. The other
side has arbitrary length. A parallel step can idle and can contract
under binders. The diamond rectangle lets us advance z by any reduction
without raising k. It may add steps to the unbounded side. This asymmetry
is essential.

1. W is impossible. Its numeral cannot meet the list, whose body
   under the list binder has no abstraction reduct. A pending stage
   of Xᵢ with the final tag still waiting cannot match the Ω head.
2. With right source F[y], follow the old left packet down the two
   lists, inside their common endpoint. Either y compares with Xᵢ₊₁(t)
   at price at most k, or a right raw program compares with αXᵢ₊₁(t)
   at that price. In `stagePaid` and `gPaid`, head factorization
   preserves the budget when the other side forces a completed block.
   The recursive comparison `select` uses smaller subterms of the same
   endpoint. One cannot charge nothing for an arbitrary change of
   endpoint on the left.
3. In the raw case, advance the right source to I Cδ Nⱼ ⟨Nⱼ,δ⟩.
   It has only the displayed I contraction available apart from idling.
   To meet an abstraction that contraction must occur. The new redex it
   can expose cannot be taken in that same parallel round. Thus the
   ready term reaches the same endpoint at price strictly below k.
   Advance to the literal packet, again by rectangle. Filler is excluded
   by the distinct first fields. Project the live fields for a cheaper
   comparison with a competitor. This contradicts minimality. Only this
   one I step was needed, with no bound on decoder time.
4. Y now reduces the comparison to W. In the remaining case advance
   z to Fᵖ[z] on the right, and use the old-old alternative p times.
   The comparison now has right source **exactly z again**, left source
   Xᵢ₊ₚ(t), and price at most k. Repeat. From one finite z there is a
   bound on the sizes of all reducts in at most k rounds. The growing
   minimum on the other side contradicts that bound.

This rules out every competitor in the class of every Xᵢ(t). If a
raw program were β-equal to αX₀(t), that would also contradict the
strict saving by comparing it with αX₁(t). Finally, `tagTest` follows a
collision of two tagged points inside their common endpoint. Either
the tags are β-equal, or the first point has a printed packet. Thus

    X₀(t) =β X₀(u)   if and only if   t =β u.

The reverse implication is congruence. Taking infinitely many pairwise
different normal tags proves countable infinitude. Church-Rosser covers
all finite conversions, including expansions.

## Evidence and boundary

Independent review checked the two generators, the address numerals,
the payloads, the price orientation and source restoration. An early
abstract descent ranged over arbitrary sources and so could not restore
a fixed competitor. The proof above restores the same z after one
period. The size proof also handles contractions before the final
operand is used.

The external Lean input is [part 1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7936793300)
and [part 2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7936825402).
Concatenation with no extra separators gives SHA-256
`d0f6eb6f1162fdcd52a4c39d3f7cde2a9ed17c8a097ba8e7b527efe3a24c2605`.
The optional independent live example appends nvTail.lean to give
`8a60ee793d91d748c007b7c2f484d7d09c9651150836a90eb72227c7759458cb`.
Both replayed from the issue copies with identical logs in Lean 4.33.1,
`lake env lean -DwarningAsError=true -j1 --stdin` from formal at b93cc68.
All 74 and 75 axiom reports respectively used at most propext,
Classical.choice and Quot.sound. The extra example uses a real W output
at every address and does not implement the enumerator.

**What changes for a broader test.** A certificate accepting a uniform
open update P(s,t) →* F[P(K s,t)] already catches this entire family
with P(s,t) = N N s t. The right source then need not reset at fixed cost.
The next question is whether such a broader system can guarantee both
separation and coverage of all fixed points of one unchanged operator.
Q001 and the original P versus S remain open.
