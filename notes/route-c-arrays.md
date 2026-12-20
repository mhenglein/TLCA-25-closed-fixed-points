# Independent inputs at arbitrary finite length

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7892680036) · [Problem](../research/problem.md) · 20 December 2026

**No finite number of successive changes works at all choices of
inputs between two different closed terms.** Consequently constant
diagonals cannot recover any nontrivial finitely generated theory,
even allowing arbitrary related inputs and mixed proofs. No endpoint
needs a tag, a normal form or a fixed point equation. This ordinary
proof extends [Two changes](route-c-schedules.md). All terms are finite
and closed modulo pure β except at explicitly free variables.

## The path test on sets

For closed u,v,p a step [u,v → p] goes from C(u,v) to C(p,p) for
any closed binary program C. Write R(w;u,v) for the converse step
from C(w,w) to C(u,v). Each relation is reflexive by constants and
preserved by application by applying programs pointwise. In particular
a common program can use several such changes simultaneously.

Take nonempty computably enumerable (c.e.) sets A,B of β-classes.
Let Hₙ(A,B) mean that **for every** choice of n triples

    uᵢ ∈ A,     vᵢ ∈ B,     pᵢ arbitrary,

there is a walk from some member of A to some member of B using
[uᵢ,vᵢ → pᵢ] in order. The ends, intermediate values and programs may
all depend on the entire list. H₀ means the sets meet.

Let T be any c.e. tolerance, a reflexive symmetric relation preserved
by application. Use shortest path distance d with infinity allowed.
Every program is nonexpansive in the maximum distance of its inputs,
by running padded paths in parallel. Suppose d(A,B) is finite. Then

    Hₙ(A,B) implies d(A,B) ≤ cₙ,       c₀ = 0,   cₙ = 2n cₙ₋₁ + 1.     (1)

### Moving the inputs while keeping the final target

Fix a permanent clean wait w, two closed terms u,v, and R = R(w;u,v).
Write AR for the set of all R successors of members of A, and similarly
for BR. These are c.e. and contain the original sets.

Suppose for every j-slot list with sources from A,B there is a walk
from A to some fixed c.e. set Z. Then for **every** j-slot list with
sources from AR,BR there is a walk from AR to **Z itself**.

Fix the entire requested list first. For each uᵢ′ ∈ AR take uᵢ ∈ A
with uᵢ R uᵢ′, and similarly vᵢ ∈ B with vᵢ R vᵢ′. This is precisely
membership in the two image sets. No uniform preimage map is needed.
Use fresh waits tᵢ in place of the requested pins. Search for the
desired new walk with these wait texts as pins, including proofs of
membership at both ends and β certificates. On a hit return the
requested pins. Race against equality of any tᵢ with w, returning I
at every tᵢ on that event. This event cannot win since w has no
abstraction reduct. Use a fixed priority. The waits use numerical
self-reference on finite syntax as in
[Diagonal chains §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/diagonal-chains.md#2-extending-two-equations-at-once).

In permanent waiting take an old walk at the preimages and tᵢ.
For each old vertex h choose a replacement h′ with h R h′ and
with the entire new suffix already in place. Initialize at the old
end in Z with the identity R step. Work backwards. Suppose
one old step and the already chosen change of its target are

    C(uᵢ,vᵢ) → C(tᵢ,tᵢ) = P(w,w) R P(u,v).

The disjoint wait lift in the cited section gives L with

    L(X,Y,w,w) = C(X,Y),         L(tᵢ,tᵢ,U,V) = P(U,V).

Use [Joint seeds (3)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/joint-seeds.md#1-two-kinds-of-marked-terms)
for the two roles of each wait. Only opposite groups must be disjoint.
This is exactly the two-by-two statement there. At each join mark
only the displayed pair of arguments to C and the displayed pair
to P. All earlier programs, other waits and constants are unmarked.
No simultaneous lift of the whole schedule is needed.
Now C(uᵢ,vᵢ) moves by R to L(uᵢ′,vᵢ′,u,v) since all four arguments
can move together. This new value has the required step to P(u,v)
by changing uᵢ′,vᵢ′ to tᵢ,tᵢ. This supplies the change for the next
backwards step. Thus the search succeeds. The certified walk survives
the replies. The empty walk uses reflexivity.

### Induction

For n = 0 the bound is immediate. Otherwise let m = d(A,B). Choose
u ∈ A and v ∈ B at distance m, and a midpoint r within ⌈m/2⌉ of both.
These are fixed finite choices. No effective minimization is needed.

Let w search for **d(AR,B) ≤ n cₙ₋₁** using R = R(w;u,v) at its own
text. This is a positive test by finite witnesses. Reply r on success.

Suppose w waits forever. Apply the preceding argument twice.

1. Append [u,v → w] to any n−1 requested slots with sources in A,B.
   The penultimate vertex in the Hₙ walk belongs to BR, by reversing
   the last step. Move the earlier sources to AR,BR with Z = BR.
   This gives Hₙ₋₁(AR,BR). Their distance is finite by inclusion.
   By induction choose x ∈ AR and y ∈ BR with d(x,y) ≤ cₙ₋₁.
2. Keep all n slots and take **Z = B**. Use x,y as sources and x
   as pin in every slot. The resulting walk goes from AR to B.
   Each step C(x,y) → C(x,x) costs at most cₙ₋₁. This supplies
   exactly the requested certificate.

Thus w returns r. Every R step P(r,r) → P(u,v) now costs at most
max{d(r,u),d(r,v)} ≤ ⌈m/2⌉ in T. Concatenate
the certified R step out of A and the walk to B to obtain

    m ≤ ⌈m/2⌉ + n cₙ₋₁.

This proves (1). There is no use of cleanliness after a reply.
The inner searches are justified under the assumption that the outer
wait is permanent. Its own test mentions no inner searches or failure
conditions, only a finite path.

## Arbitrary signed proofs

For a ≠ b, [Symmetric pins §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/symmetric-pins.md#2-several-paths-at-once)
gives a finitely generated tolerance with finite distance greater
than any prescribed integer. It is c.e. by enumerating common programs
on its finite generators in both orientations. Hence Hₙ({a},{b})
fails for **every** n by (1).

A theory is an equivalence on closed β-classes preserved by application.
Given Θ let GΘ consist of pairs admitting a fixed finite word of steps
[uᵢ,vᵢ → pᵢ] or their converses, with uᵢ Θ vᵢ fixed per occurrence,
working for every independent choice of the pins pᵢ. Only the inputs
and signs are fixed. Programs and intermediate vertices may change.
Reversal, concatenation and postcomposition show GΘ is a theory.
For application first change the operator holding its operand fixed,
then the operand holding the new operator fixed. Concatenate the two
words on separate pins. Their lengths need not agree.
Choosing each pᵢ = uᵢ gives GΘ ⊆ Θ. The [constant diagonal theory](route-c-diagonals.md)
ΔΘ is contained in GΘ by one-step words and closure.

**If Θ is nontrivial and finitely generated then GΘ is strictly smaller.**
Otherwise take words for the original generators and collect the finite
list of input pairs (aᵢ,bᵢ) appearing in them. These generate Θ since
choosing pins equal to the first inputs recovers every original generator.
In particular some pair differs. Conversely each aᵢ,bᵢ has a finite
word on this same list, by replacing the original equations throughout
a finite contextual proof by their words. Use separate slots on each
occurrence. Let m ≥ 1 bound the lengths of these input words.

For an array slot j write Kⱼ for the least reflexive compatible relation
containing aᵢ → pⱼᵢ and bᵢ → pⱼᵢ for every i. First, for any m slots,
each aᵢ,bᵢ has a common predecessor reaching both via K₁,…,Kₘ.
Use [Forks, Step 1](route-c-forks.md#keeping-an-arbitrary-suffix)
on its word. To spell out the quantifiers, at distinct permanent waits
the word gives a connected zigzag. Exchange a forward then backward
move by the disjoint wait lift, giving a backward then forward move
with the same respective inputs and pins. Sorting gives two outward
legs. A joint search for these legs at the waits, replying on a hit
with any prescribed pins, transfers their existence to all assignments.
Race against equal waits with distinct numeral replies as in Forks.
The intermediate vertices need not be the same across assignments.
The left leg lists backward occurrences in reverse order and the right
leg lists forward ones in order. At position j on a leg assign
the slot j pin for the type at that position. Pad both legs with identities.

Now give each position of an input word m consecutive array slots.
A forward move uses its first slot. For a backward move of type h,
prescribe as pin the common predecessor for aₕ,bₕ obtained by
the preceding sorted fork on that block's m slots.
These choices precede obtaining the walk. The backward move goes
from C(p,p) to C(aₕ,bₕ), so run the two legs in parallel inside C.
Thus every input pair is joined in order in any array of m² slots.

Pack the aᵢ as A and bᵢ as B in matching Church tuples. They differ
by projection. Given arbitrary pins tⱼ set pⱼᵢ equal to projection i
of tⱼ. Every Kⱼ step is then an [A,B → tⱼ] step by projection and
compatibility. Pack the m²-step walks in parallel, contradicting
the singleton result at A,B. The walk assertion is independent of T,
so we may choose a tolerance separating A,B by more than c at index
m². This proves strictness, including ΔΘ ⊊ Θ.

## What a finite fixed set must avoid

Suppose F has a finite exhaustive set S of at least two fixed classes.
Choose distinct a,b in S with Θ = Θ(a,b) minimal by inclusion among
the theories of distinct pairs in S. **GΘ identifies no two distinct
members of S.** Otherwise the theory of that pair lies inside GΘ,
contradicting minimality. Thus if the ends of any such word reach
fixed classes under F they reach the same one. Postcompose by the
larger power. A period alone does not give arrival.

In particular even a mixed path of arbitrary finite length using

    D(u,v) — c      with D(t,t) = c for every closed t and u Θ v

cannot reach two different fixed destinations. All programs, constants
and input proofs may vary across links. This removes the input radius
bound and the tagged-end assumption in [Forks](route-c-forks.md).
The missing implication for TLCA 25 is to force such an identification
from a finite fixed cover above one. The scheduled result also does
not supply one repeated pin blocking paths of every length.
The obstruction concerns a fixed word working on **all** assignments.
A path at specially chosen pins alone is insufficient. See
[Two histories](route-c-infinite.md) for a result with reusable pins
at a tagged endpoint.

**Actual histories.** For each N ≥ 1 take N columns. Consider every
word using a,b as inputs, either sign at each slot, and any selection
of distinct columns in any order. For each word and each ordered
distinct target pair in S there is a missed pin assignment by the
preceding result. These finitely many choices can be hardcoded.
Use the [history search](route-c-schedules.md#simultaneous-fixed-set-test)
jointly on all columns. At the first certified walk to different
listed answers, return its missed assignment at the current level,
using a on unused columns. Earlier entries are F powers of these
replies. Precomposing each step in both arguments with its power
works in either direction since F fixes a,b. This would give a walk
at the missed assignment, impossible. Thus all columns are computable
F-histories and no such walk exists, even using a different level
in each column. Repeated use of a column is outside this argument.

[Finite controls](../experiments/route-c/arrays.py) check ordering
and padding on 8,191 sign patterns. On the integer interval 0,…,6
all 49 two-slot schedules pass with nonexpansive operations. At the
midpoint the enlarged sets meet, yet identity moves from the enlarged
start miss the original end. This tests why preserving Z and the
disjoint lift matter. It gives no λβ model.
