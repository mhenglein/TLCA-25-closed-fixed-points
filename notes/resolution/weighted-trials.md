# Separating two answers by comparing node weights

26 December 2026 · [Question and plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8097181443) ·
[Base e8bdc4a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/e8bdc4aa9da702b47f0fa51d2e905138379b6693) ·
[Checks](../../reviews/weighted-trials.md)

In the [original padded enumeration](padded-minimum.md) the argument
excludes a minimizing trial with at most eight left rounds. Here we
change what the list accepts. With the finite key test of §5, the
pointwise comparison and charged delivery separate P from the
default at K for **every** left budget. The comparison and delivery
already prevent the required coverage. [A hidden state](hidden-state.md)
gives infinitely many closed fixed classes at **every** key of
this modified program. A comparison restricted to one marked
binder still gives [infinite rows](ordered-histories.md) under all
three price assumptions, including a strict increase on delivery.
Thus the rule supplies no finite count above one. Neither conclusion
transfers to unrestricted approvals.

These are ordinary proofs in pure β, conditional on the specified
single-list construction and its occurrence and reduction lemmas.
All equalities of terms up to renaming are literal unless marked β.

## 1. The modified enumeration

Use [Heights §§2–4](heights.md#2-one-link-per-trial), including
[the tail clause](../../reviews/heights.md#the-application-of-a-child-to-a-tail).
Keep the same normal halves and list generators with the new
syntax producers below. The notation is

    [c,v] = λa.a c v,       V(c,v) = List([c,v])
    F_c(v) = Ω c V(c,v) P
    R_c = λz.F_c(z z),      b(c) = R_c R_c
    M = λi l d.d,           B = λx.x M x D I (x x),      P = B B.

I is identity and Ω is the application of λx.x x to itself. D has
the five parameters j,r,s,t,u of Heights. The old argument in its
protected list is s s. Starting P gives a field at K with old input P.
The extra P at the far right of a field is separate. Here b(c) is fixed at c and P is fixed at K without any approval.

Give each syntax node a natural weight. On firing (λx.m) n, first
add the weight of each substituted variable to the root of its
inserted copy. Then add the weights of the application and operator
binder plus one to the result root. Both additions can affect the
same node. Keep all other weights, including in copies. Work
inside first in each parallel round.

**Two elementary properties.** The residual rectangles can use
exactly equal weights at the common end. Increasing all initial
weights by at least k increases every final weight by at least k
on the same path. For the first assertion a root addition commutes
with internal work and passes to the result at a root contraction.
Substitution composes, adding the variable prefixes in order. At
a common root step use that identity and at an overlap with work
in the body or argument use its substituted copies. This gives
the usual parallel diamond with the indicated weights. For the
second assertion use the same path and retain any one contributing
node. Under a binder, substitution leaves its new variable alone
with its original weight. Projection to ordinary syntax and lift
along specified selections follow by induction on a round.

Enumerate finite literal proposals at indices i from zero. Each
gives closed c,x, weights w on x and a pair of finite paths

    A₀ : x ⇒ᵖ T ⇐ᑫ F_c(x),          T = C₀[U].                      (1)

Here ⇒ᵖ allows idling. The right path identifies the old pair,
so C₀[z] is an open reduct of F_c(z) and B₀ : x ⇒ᑫ U is its
restriction inside the old operand. No other wrapper can act
on this closed operand. On the left start with w. On the right
start with w on that x and zero elsewhere. Require

    left weights at T ≥ right weights at T, at every node.           (2)

The weights are distinct from the ordered words used later.
One may impose (2) only on U and the list exterior. We use
the whole test. Section 5 gives the finite key exclusion.

At rejection print I on both sides. At approval print the
two answers of Heights with Nᵢ = i,

    [cᵢ, F_{cᵢ}^(i+1)(xᵢ)]           [cᵢ, b(cᵢ)].                   (3)

Change how the front delivers the displayed xᵢ. In the syntax
being encoded, process its nodes from the inside out. At a node
of weight w put w+1 successive wrappers around the result, each

    (λa b.result) π π,              π = λa b.a,

using fresh names. Restore that finite syntax first. Remove the
wrappers by supplying their two arguments, without contracting
any redex of the original xᵢ. This whole delivery is free in the
sense of [Heights §3](heights.md#3-printing-without-opening-the-bottom).
Each resulting node has weight at least its proposed weight plus
one, even from zero. The literal answer and the two list moves
identifying the two sides are unchanged. Thus an approved xᵢ
is β-equal to b(cᵢ), by fixedness and congruence as in Heights §2.

As there, use the actual joint program indices when writing the
finite texts against which proofs are checked. The producer
computes syntax and tests literal paths. Neither checking (2)
nor the test of §5 invokes any printed program. All operations
on the proposed paths terminate, with no bound on their input
lengths. No decision procedure for open β equality is assumed.

**Why keep the key test?** Omit it and approve every trial satisfying
(1) and (2). Take c = K, x = P and all weights zero. Open P to
F_K(P) on the left and do nothing on the right. Every right weight
is zero, so (2) holds. The link (3) then gives P =β b(K).

## 2. A price retained through arbitrarily many openings

Fix a key class [c]β. An exterior E[z] can be **any open
reduct of F_d(z)** with d =β c. The old occurrence of z stays
unique, in the second component of a pair under the list name.
It has no boundary contraction. A field in a reading specifies
such an exterior and the chosen old site. Permitting different
spellings of the key avoids treating an open reduct at d as a
literal reduct at c. If necessary one can join the two open
fields first, leaving the hole alone.

At c = K, a reading is a path to h nested fields ending at
literal P, with h ≥ 0. Its price is the weight of the first
binder of **M inside the right B** of this last P. The outer
binder of B would give the wrong price. For instance in the finite
control the right root goes from 4 to 151 on the first opening
while that M stays at 93.

A reading can be continued after arbitrary further reduction,
retaining every chosen site and its price, possibly increasing
its depth. At a bottom start the right B is supplied via the
second x in x M x D I. Its copy for s supplies both B's of
s s. Only the roots receive the additional prefixes. In a
normal B there is no internal step. This verifies the assertion
on the canonical opening. For arbitrary work, use the complete
developments and completion of
[Heights §5](heights.md#5-the-old-height-and-the-minimum).
The eight-round development reaches the still unopened old
B B with the last two supplies around it. The indicated M
survives there. The successive full developments can be
taken cofinally, then the pending supplies and guards removed.
The parallel triangle lifts with these same weights, by the
substitution argument for a complete set of redexes. Thus this
completion also works after a competing path, with the original
weight. Along *free* work the depth can be retained since
the root of B B is not free. Earlier fields preserve their
old sites by linearity. On a path competing from the start
of a reading, first form the weighted rectangle.

## 3. Exclusion of prints at a minimum

The following part works also at other keys with the terminal
and order convention of [Hidden state §§2–3](hidden-state.md#2-pending-applications).
It uses these properties.

1. The terminal cannot be an exposed field or an intact default
   with work in its halves. Its marked node is internal. The
   continuation and free-depth properties of §2 hold.
2. Stripping the first field keeps the price and yields an
   allowed reading of its chosen child, one field shorter.
   For P there is no change of order.

Take the sources consisting of every approved (xᵢ,wᵢ) with
cᵢ =β c and every b(d) at d =β c with zero weights. Suppose
some source has a reading. Minimize its natural price μ over
all sources and readings. There is **no** bound on the depth
or the time of a minimizing path.

**Claim.** Every reading from a zero-start default costs more
than μ. So does a reading inside the second component of a
closed matching pair obtained from any raw print, starting
its program and index at zero. Use the actual inherited
weights at the pair. Both conclusions persist from larger
weights.

Here is the detail for a print in an unfinished list. Use the
linear atoms of [Heights §4](heights.md#4-finding-a-printed-pair-in-an-unfinished-list).
A selected wrapper with closed pair is either the old wrapper
or a raw occurrence. In a raw payload only index names may be
pending. On filling them by arbitrary unreduced index iterates
at zero, the payload dominates a weighted reduct of a zero
raw with some unreduced index. Indeed the analogous assertion
holds for the indices. At a supply choose the unreduced
iterate witnessing the assertion for the argument. Use it at
the missing parameter in the old assertion. Replay the index
reductions in every surviving copy. Actual variable prefixes
and supply costs are nonnegative. Internal work preserves
the comparison by replay and exterior moves preserve it by
the atom invariant. At an observed closed pair remaining
fillings do nothing. This proves the claimed lower comparison
also for partially supplied templates.

Prove the claim by induction on depth, handling the default
before a print at each depth. An intact default has to open.
Factor this contraction first, commuting internal work in its
halves by the same weighted tiles. The result is a field with
a default child and nonnegative weights. It cannot reach a bare
terminal. Its selected first wrapper leads to an old default
or a print at smaller depth. This gives the default case.

For a print, compare the actual path to the observed pair and
reading with free delivery. The residual continuation from the
observed side is free. The first pair persists, and the reading
retains depth and price. A filler I is impossible by its head
under the binder. A back gives the default already handled.
On a front, strip the delivered fields of (3). A first change
to another print costs more than μ by induction at smaller
depth. If there are too few fields, a bare terminal would have
to be an exposed field. Otherwise the remaining reading starts
at xᵢ with at least one extra unit at **every** node. Replay
with wᵢ to obtain a price smaller by at least one. Its key
agrees by persistence of the first component of the printed
pair. This proves the claim. In particular a minimizing source
is an approved x.

## 4. Keeping the same sites at every depth

Suppose now P =β b(K). A reading exists by confluence and
the completion of §2. Choose a minimizing x by §3. Use
[the residual grid](padded-minimum.md#2-pricing-a-key-when-the-initial-height-is-known)
of its actual (1), with u₀ = x and u₁ = U,

    Aⱼ : uⱼ ⇒ᵖ Cⱼ[uⱼ₊₁],           Bⱼ : uⱼ ⇒ᑫ uⱼ₊₁.

Project Aⱼ across Bⱼ, cancel overlaps and restrict the opposite
projection to the old operand for Bⱼ₊₁. Give u₀ weight w and
uⱼ₊₁ the weights inherited on Aⱼ. Then

* Bⱼ delivers at most the assigned weights on uⱼ₊₁.
* The exterior on Aⱼ dominates an inherited exterior from an
  initially zero F_c(z) with the actual right path and its
  subsequent projections.

At j = 0 this is (2). In the next square first start Aⱼ₊₁
with Bⱼ's result. Its endpoint agrees in weights with continuing
Aⱼ by the opposite projection. The old part is Bⱼ₊₁ on
the assigned input. The exterior continues the previous
lower bound. Increasing the start of Aⱼ₊₁ to the assigned
weights preserves both inequalities.

A reading at uⱼ₊₁ pulls back by Bⱼ with no increase of price
or depth. Hence no price less than μ is possible anywhere
in this grid. Conversely take a μ-reading at uⱼ and compare it
with Aⱼ. Complete its terminal as in §2. There must now be
a first field. Its selected child cannot come from a print
on the prescribed side, by §3 and the exterior inequality.
It is the actual old child. Thus uⱼ₊₁ also admits a μ-reading.
The same reasoning forces any finite number of prescribed
old sites in succession. It puts no upper bound on the number
of new bottom openings.

## 5. The finite key test

We spell out the change to [Padded minimum §§3–5](padded-minimum.md#3-two-histories-paid-by-the-written-arm).
Choose the least depth l of a μ-reading of U. Project A₁
followed by A₂ in its old operand over this reading. There
must be at least two starts down the old bottom. If there is
none, or only one, complete the latter without another start
using the pending-supply calculation there. The first two
selected fields must be the prescribed ones by §4. If there
are fewer than two, a bare P would match a field. Otherwise
u₃ has a μ-reading of depth at most l−1. Pull back twice to
U, a contradiction.

Compute J from **the written paths**, before testing the key.
Use fresh preorder words on U and take the largest bracket
count on any fired operator in A₁ followed by A₂ inside its
old child, zero for an empty path. These paths can be computed
by projection without knowing l. The two starts force the B M
supply between them. The identical residual binder word pays
for both halves of the selected terminal, as in (4) of
Padded minimum. Its two histories use at most J brackets
together. The repair of [§4 there](padded-minimum.md#4-finding-the-actual-operand)
now takes at most J individual steps from U to W, preserving
the last application with its actual right binder through the
remaining reading. These repairs use projected steps which
cannot open that P. They retain l and μ, carrying additive
weights throughout, even when preorder numbers are reset.
Let R be the maximum right depth of **all** terms within J
individual steps of U, including U. This finite, computable
bound need not be small.

Use the repaired reading on both arms of (1). From x take B₀
and then the reading, of depth l. From x take A₀ and the
identical reduction inside U, giving one prescribed field
and l more. Both prices are μ by §4. Compare the first with
the prescribed path through Aₗ and the second from their
shared A₀ endpoint with its remaining suffix. Complete the
short side with at least one further old opening. By §4 the
first l+1 sites on each continuation are the prescribed ones.
Join these continuations **from that one prescribed endpoint**
marking its l+1 old sites. Each has a unique residual. All
label systems use the same reduction choices.

At the end of those l+1 sites, follow last operands to the
intrinsic right B in the reduct of P. Extra openings there
add no selected right edges. The [noncrossing argument](padded-minimum.md#5-aligning-the-two-readings)
now applies. The l units above the repaired terminal edge
give the same ordered list of widths in W, with an offset of
one on the long arm. The extra short unit at the next old
opening returns through the right s and the second x to that
terminal edge. Its survival prevents grouping this unit with
the preceding ones. Width greater than one would cross its
unit translate. Hence l ≤ R.

Finally take a **separate** rectangle comparing the short
reading with just the first l prescribed fields from x,
costing lp rounds. Their last selected pair applications
agree at the corner by §4, with completion if needed.
The [budgeted operand lemma](padded-minimum.md#2-pricing-a-key-when-the-initial-height-is-known)
gives a closed Z reducing to the original P on one side and
reaching uₗ in at most lp rounds on the other. At l = 0
take Z = x directly. Appending Aₗ exposes a field with key
kₗ and a last operand which is a reduct of P. Also
c ⇒^((l+1)q) kₗ. By [retention](retained-key.md#3-what-an-unbounded-reduction-to-p-buys)
the least total parallel join length satisfies

    j(c,K) ≤ (l+1)(2p+q)+1 ≤ (R+1)(2p+q)+1.

Reject at trial time if c and K have a join within the last
bound. This is a finite test. It contradicts approval here
and proves separation. The [failure of coverage](hidden-state.md)
already occurs without this final rejection, for any set of
approvals satisfying (1)–(3) with the stated delivery.
