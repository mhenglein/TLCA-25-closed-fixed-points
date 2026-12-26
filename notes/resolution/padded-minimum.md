# Charging a trial for the proof it submits

26 December 2026 · [Question and plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8093124155) · [Base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/a6ca487ae188883f474f3268fbf9a62397e4f626) · [Review](../../reviews/padded-minimum.md)

An [eight-round trial](payments.md) can merge the two proposed answers
when it gets a low enough index. Can one choose an enumeration before
installing the program that excludes **every** such minimum, regardless
of the second arm? Yes, under the single-list assumptions below. We
charge for applications in the written terms, including the endpoint.
A fixed polynomial in the literal proof length suffices as a lower
bound on the index. This is a bound on the required padding of each
record. The index must also respect the order of earlier records.

This is an ordinary argument. The [Lean inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8093927804)
check individual steps. The conclusion still permits a merger with a
slower minimizing trial. It gives no new total fixed-point count.

**Different test, 26 December.** Adding [pointwise dominance](weighted-trials.md)
and extra free wrappers, with the finite key test of that note,
gives separation with no left-round restriction.
The [resulting program](hidden-state.md) loses coverage even away
from K. The question about longer proofs here remains open.

## 1. An enumeration and a prediction

Take the [single list](heights.md#2-one-link-per-trial) with the
[tail rule](../../reviews/heights.md#the-application-of-a-child-to-a-tail).
Keep the templates, the free delivery and the two different occurrences
of P. Use finite untyped terms up to α and β reduction under arbitrary
binders. Each proposal specifies closed c and x and two paths with
literal common end T. Write ⇒ᵖ for p parallel rounds with idling.

    x ⇒ᵖ T ⇐ᑫ F_c(x),        F_c(x) = Ω c List([c,x]) P.
    P = B B,                 b(c) = R_c R_c,   R_c = λz.F_c(z z).

Here [c,x] = λt.t c x and K is the fixed closed exceptional key.
Let j(c,K) be the least sum of parallel lengths to a common reduct,
infinite if the terms are inequivalent. Index i starts at zero.
Choose Nᵢ = i. Approve a valid proposal exactly when

    j(c,K) > i + 2p + q + 1.                                          (1)

List all finite records in length-lexicographic order, writing each
term out and specifying each round by its selected positions. Malformed
records fail. For p ≤ 8 let n ≥ 1 bound the number of applications in
each term of the left path, including T. Use

    R(n) = (n−1) ((4n+1)^8−1)/2.
    i ≥ R(n) (2p+q).                                                   (2)

Use the first index above the previous one meeting this inequality.
Start with previous index −1. Other records can take the next index.
Fill gaps by rejections. One can use the entire record length as n
and encode both budgets in unary. Padding through index i requires
looking at at most i+1 records. Nothing here checks unbounded β
equality, runs a printed program or asks for the least height. The
ordinary simultaneous self-reference of [heights §2](heights.md#2-one-link-per-trial)
then fixes the two syntax producers. Validate against that very
installation. Every bounded search in (1) is finite.

At an approval the front and back packets have the same key c and
respective children F_c^(Nᵢ+1)(x) and b(c). Rejection prints I on
both sides. At c ≠β K, **every** closed fixed x has a written join by
confluence and passes at its actual index. The old token crosses the
approved link by [the two expansions](payments.md#1-the-terms-and-the-test),
so x =β b(c). This includes fixed classes with no normal form. No
projection from an arbitrary equality of lists is required for coverage.

A reading of depth h is a reduction to h nested open reducts of F_K(z)
ending in literal P at the old operand. At zero the endpoint must be P.
Write a(y) for least reading depth, possibly infinite. Define

    L = 2 + min { Nᵢ + a(xᵢ) | approved i with cᵢ =β K }.

An empty minimum is infinite. At a merger P =β b(K), L is finite
by [heights §5](heights.md#5-the-old-height-and-the-minimum).
Take **any** minimizing trial, with h = a(x) and L = h+Nᵢ+2.
Our prediction for (2) is p ≥ 9. To prove it, first bound the cost
of the key using h. Then bound h itself using the written arm.

## 2. Pricing a key when the initial height is known

We use the following inputs from [heights §§3–5](heights.md#3-printing-without-opening-the-bottom)
and [the retained key](retained-key.md#3-what-an-unbounded-reduction-to-p-buys).

* An old closed operand persists once in an open field under a neutral
  pair head. No step crosses its boundary. A closed pair with key in
  the class of K found elsewhere under the list wrapper is a print.
  Its child reaches a reduct of an approved end by free steps, even in
  a partially supplied list. Its height is at least L−1. This follows
  by [the least-depth argument](payments.md#3-why-seven-rounds-fail).
  In particular a field at a K-equivalent key around y has height
  between min(L,1+a(y)) and 1+a(y). This also holds for a reduced
  open exterior before inserting y.
* If a recorded reading of depth l undergoes t rounds its old sites
  persist, and its bottom can be completed with at most ceil(t/8)
  extra old levels. Use the parallel triangle and the calculation
  of Δ⁸P in [heights (4)](heights.md#5-the-old-height-and-the-minimum).
  Thus y ⇒ᵗ y′ implies a(y) ≤ a(y′) ≤ a(y)+ceil(t/8) at finite height.
* If Z →* P and Z ⇒ʳ Ω k V T′ with P →* T′, then k and K join
  in at most r+1 and r rounds respectively. This is [retention (4)–(5)](retained-key.md).
  The last operand T′ pays for this test. It is separate from the
  chosen old input inside V.

Split the right arm at its old operand and form the [residual grid (7)](retained-key.md#4-a-recurrence-on-actual-terms).

    u₀ = x,   Aⱼ : uⱼ ⇒ᵖ Cⱼ[uⱼ₊₁],      Bⱼ : uⱼ ⇒ᑫ uⱼ₊₁,
    C₀[u₁] = T,    Cⱼ[z] = Ω kⱼ Vⱼ[z] Tⱼ,    c ⇒^((j+1)q) kⱼ.

Cⱼ is an open reduct of F_c(z), P →* Tⱼ. Project Aⱼ across Bⱼ.
The projection is Aⱼ₊₁ and the opposite q rounds restrict inside
the old operand to Bⱼ₊₁. Overlapping selections cancel. Always use
the tiles projecting the selected redexes, without additional work.

**Operand lemma.** On two paths from one source, choose closed right
operands of applications in their endpoints. Suppose in the residual
rectangle these applications survive on chosen lineages to the same
application. There is a common earlier closed term reaching the two
*original operands* within the respective original budgets.

To see this, initially label each node by its whole subtree in its
local scope. Rename inside labels and substitute the argument's top
label for a supplied variable in each label. At the variable itself
put its substituted label over the inserted root. At a contraction
put the application's label over the result root. The top label is
therefore unchanged by internal reduction, including a root step.
These operations commute with composing substitutions by the ordinary
substitution identity, also at the overwritten roots. Thus the usual
parallel tiles have equal labels at the corner. At each node after t
rounds the label reaches the current subtree in at most t rounds.
Induct on the rounds, using simultaneous substitution of the two
child reductions at a firing and idling as needed. In a surviving
application its operand label can only undergo renaming or substitution
from outside. Those operations preserve the path to the originally
chosen closed operand. Close any remaining local variables at the
common label with I. This proves the lemma with no cost for reaching
a later spelling from either endpoint.

Suppose h p ≤ 8(h+Nᵢ). Then r p ≤ 8(r+Nᵢ) for 0 ≤ r ≤ h, by
maximizing r(p−8). Inductively obtain Zⱼ for 0 ≤ j ≤ h reaching a
reading at h−j and satisfying Zⱼ ⇒^(jp) uⱼ. Start at x. For
j < h put r = j+1 and compare that reading with the path followed
by Aⱼ. At the corner the first recorded old child can read at depth

    h−r+ceil(rp/8) ≤ h+Nᵢ = L−2.

Hence its pair cannot be a print of Cⱼ. It is the actual old pair.
Apply the operand lemma to its last application, with the original
child of the reading on one side and uⱼ₊₁ on the other. The
result supplies Zⱼ₊₁. Finally Zₕ →* P and appending Aₕ exposes the
key kₕ in (h+1)p rounds. Retention and the key path give

    h p ≤ 8(h+Nᵢ)  implies  j(c,K) ≤ (h+1)(2p+q)+1.                   (3)

The argument includes h = 0. For p ≤ 8 the premise is automatic.

## 3. Two histories paid by the written arm

Assume p ≤ 8 and put U = u₁. Since a(U) ≥ h and the height at T
is at most h+1 < L, the field bound gives a(U) = h. Take a least
reading U →* V. Compare it to A₁ followed by A₂ inside the old
operand. This endpoint has height at least min(L,h+2) = h+2.
At the corner one must therefore have started at least two openings
down the old children of the original bottom P. With just one start
one can complete to depth h+1, and with none the same h persists.

For clarity, the half, selector and decoder are those of
[heights §2](heights.md#2-one-link-per-trial).

    B = λx.x M x D I (x x),       M = λi l d.d,
    D = λj r s t u. j δ δ Kʲ Vʲ(K,s s).

A start is B B. Before the next start the required contractions
are B M, the three selector supplies, then j,r,s. Each needs a
redex created in a previous round. Before s the old s s is neutral.
Restoring the identity guards can be projected over any earlier
body work while tracking this slot. After s the remaining t and u
discard their own arguments, leaving the fresh old B B alone.
Finish these supplies and any guards around the child. Thus a start
without a further one indeed gives one extra field, independently
of reductions at the unrelated terminal. Between the first B M
and the second start there are at least seven further rounds.
In 2p ≤ 16 rounds this puts the first B M by **round nine**.

Use ordered words, initially distinct preorder numbers, operator
before operand. At a β contraction let a be the application word,
w the operator binder word and v a substituted occurrence word.
Prefix the inserted root with v A[w] and the result root with a R[w],
in that order if both changes concern one node. The two brackets
are distinct constructors. Write br for the count of all brackets,
including nested ones. These rules commute with the residual tiles.
A root prefix passes to the result of a contraction there. In a
body a substituted variable adds its prefix before the argument
copy, and iterated prefixes associate. For a common selection the
two sides use the same binder. In a surviving redex a copy prefix
can land on the application, never between it and its operator λ.
Internal work there is under the λ. Each projected contraction thus
has the identical binder word of a selection in the original round.

Let K₀ be the largest br of any contracted operator word along A₀
or any operator of a redex **already present at T**, starting with
fresh numbers at x. Use zero for an empty collection. Pad A₀ to
eight rounds with idle steps at the end if necessary. Equivalently
use the [eight-round lower bound](payments.md#3-why-seven-rounds-fail)
to take p = 8. Project A₀ followed by the first round of A₁ inside
U across B₀. This gives A₁ followed by the first round of A₂
inside its selected operand. Projection restricts exactly to B₁
there, since the operand is closed, linear and never supplied.
Every extra selected operator was present at T. Fresh numbering at U
can only lower the counts, since substituting the words inherited
via B₀ restores the previous labels and cannot remove brackets.

Now project over the reading. If l and r are the words on its
terminal left and right B, the first B M operator has word

    v A[l] r,        so      br(l)+br(r)+1 ≤ K₀.                       (4)

Here v belongs to the first x of the body. The result prefix of
B B lands on the outer application of the whole result. It cannot
prefix the B M operator. The two histories in (4) come from this
one projection, even if the terminal application was built by a
substitution from far outside its final position.

If round t of the written A₀ selects nₜ redexes and starts with all
node counts ≤ κ, its maximum at any stage in inside-first order is
at most κ+nₜ(4κ+2). Induct on the parallel step. Without a selected
root take the larger child bound. With i and j selections in body
and operand, an insertion adds their two bounds and at most κ+1.
A further result prefix adds at most 2κ+1. The total is at most
κ+(i+j+1)(4κ+2). Apply the formula to twice the maximum plus one,
starting with zero brackets. We obtain

    K₀ ≤ (∏ₜ(4nₜ+1)−1)/2 ≤ ((4n+1)^8−1)/2.                          (5)

## 4. Finding the actual operand

A tempting cut uses just the application of the selected P.
It fails already for

    (λv.F_K^d(B v)) B → F_K^d(B B).

The application survives. Its right B arrives from outside. In the
width comparison below, an interval of width d+1 can then contain
the translate of an interval of width d. The [control](../../experiments/resolution/padded_minimum.py)
also creates 32 fields from an input of right depth 24. We need the
edge to the actual right binder before expanding those fields.

Start at U with the reading of §3. At each new source number nodes
afresh in preorder starting at zero. In either terminal word l,r look
for innermost brackets. Each encloses a single number, since joining
two histories always introduces a bracket. Call such a number eligible
unless its singleton is the whole word l.

A singleton at a contracted binder retained its original parent and
side. Indeed exposing a body root or inserting an argument prefixes
a bracket. Moving a whole application preserves the edge. Thus each
eligible number identifies an actual redex at this source. Contract
the **least** eligible one and project the step across the reading.
No residual can open the selected P. Its binder would need word l,
and the two halves are normal. The selected occurrence persists
through the closed old operands, even if its address changes. The
new source has another reading of the same depth h.

At the corner both terminal words are unchanged on the reading side.
Substituting the old words of the one-step successor for its new
numbers recovers both previous terminal words on the other side.
This follows directly from the two prefix rules. The contracted
number disappeared as a bare singleton from the successor but occurs
in the recovered pair. Thus at least one substitution inserted a
word with a bracket, and none removed a bracket. The sum of the two
counts strictly decreases. After at most J = br(l)+br(r) steps,
using the *initial* words, we have a source W and a reading from W
with no eligible number.

### Why both edges now survive

At stopping l is a singleton c₀, since otherwise its own innermost
bracket qualifies. Let g = c₀−1 be its original application.
The surviving g could not have been the operator child of a further
application in W. Such a parent cannot fire with g still on its
left. Copying that parent keeps the edge, yet the selected P is the
whole term or a right child. In particular no application numbered
below g has g as its operator.

Call a word dirty if an innermost bracket encloses a number other
than c₀. Prefixing leaves dirt in place. A dirty binder or a
singleton binder other than c₀ adds dirt to every inserted root
and to the result. Take a node's origin to be its last letter.
Two properties hold together along the reading.

1. Every node of origin below g is singleton or dirty.
2. The operator of each application of origin below g is dirty or a
   singleton of origin below g.

Initially use preorder and the qualification on g. A first prefix
on an earlier singleton comes from exposing a body through its
earlier binder or inserting an operand of its earlier application.
In either case the pre-step properties make the new prefix dirty.
For an earlier application, changing a singleton operator at its
root requires contracting that operator if it is an application,
or supplying its variable from an earlier binder. Again the result
is dirty. Copying preserves both internal assertions. A surviving
bound variable still has a binder of its original origin, by
capture avoidance.

Inspect the operand on the surviving g lineage, stopping at dirty
roots. Initially all visible nodes are original singletons of that
operand. A visible contraction has a dirty operator or a visible
original binder distinct from c₀, hence dirties the result. A
substitution from outside at a visible variable must use a binder
originally above g. The original edges to that variable are still
present. Property 1 therefore makes the insertion dirty. Copying g
keeps this assertion and work behind dirt never removes the barrier.
The final right binder is clean by stopping. It is the original
operand root with that very edge intact. The operand need not have
been closed at W.

### Why this order keeps W small

Write r(t) for the largest number of right application edges on a
path in t, and z(t) for the largest such length from a λ to a use
it binds, zero for no uses. At a repair of application number p₀
the binder is p₀+1. For i < p₀ the singleton i has exactly one
preimage under substitution of the old words, the unchanged number
i. Everything replaced or copied was in the subtree at p₀. Thus
an innermost bracket at i after the step was present before it.
The left exception cannot have vanished either, since the only
word mapping to singleton i is singleton i. By least choice there
is no eligible i < p₀ at the next source.

After any first repair inside a λ numbered t < p₀ this λ therefore
stays at t. The next eligible binder must be above t numerically,
and its parent cannot be t, which is a λ. Repeat. No later repair
can consume, move or copy that λ. This argument allows the next
application number to decrease.

Trace any consumed λ through the preceding **repair** steps. No
work took place inside a predecessor copy, by the preceding paragraph.
Exposing or copying it preserves its internal paths. Substituting
for an outside variable replaces leaves and neither creates nor
moves any use bound by this λ. Thus every path to such a use has
right length at most z(U). At a contraction under a prefix of right
length a with operand N, inserting at a use of right length e gives
at most a+e+r(N), against a previously available a+1+r(N).
All other paths do not gain. Since r(U) ≥ 1 and z(U) ≤ r(U),

    r(W) ≤ r(U) + J max(0,z(U)−1),
    r(W)−1 ≤ (J+1)(r(U)−1) ≤ K₀(r(T)−1).                              (6)

This bounds the chosen cut. A different order can violate the
per-step estimate. See the [two orderings](../../reviews/padded-minimum.md#controls).

## 5. Aligning the two readings

Take the same path U →* W →* V′ found above, with V′ a display of
depth h. From x take B₀ and this path, giving the short reading.
Also take A₀ and this path inside U, giving the long reading with
one additional outer field. Use the same prescribed path starting
with A₀ and then A₁, A₂, … inside successive old inputs. We need
the first h+1 fields to agree on both readings.

Use fresh additive weights, initially zero on x. Pass the variable
weight to an inserted root by addition and add the application and
operator binder weights plus one to the result root. The same
residual tiles commute with these rules by substitution and addition
of prefixes. The long reading already extends A₀. Compare each
remaining reading to its next prescribed split. A reading with
l ≤ h remaining fields acquires at most one extra old start in
eight rounds. Complete to exactly one further level in the original
bottom if needed, leaving its old child unopened. This is possible
by the eight successive supplies of §3. In the body after j arrives,
erase each inserted guard I t to t, tracking s s as an atom. A guard
step erases to equality, any other step to the corresponding reduction
by substitution. The old operand persists under this erasure. Finish
the remaining guards and any pending t,u around the selected child.

More precisely, let Dⱼ be the weighted result of the first j
prescribed splits from x. In each comparison maintain a continuation
from Dⱼ to the current corner. Inside the deepest prescribed old
operand this is a path from uⱼ to a reading of remaining depth l ≤ h.
Start the short comparison at D₀ with B₀ and the reading of U.
Start the long one at D₁ with the same reading inside its first
field. The two copies of U need not carry equal weights.
Project Aⱼ across the restricted path and complete the bottom as
above. This gives a continuation from Dⱼ₊₁.

At the first field the chosen pair child can now read at depth at
most l ≤ h ≤ L−2. If its position were a print on the prescribed
side it would have height at least L−1. It is that side's old
operand. Restrict at the common last application of the pair. The
remaining reading again has length at most h. Repeat down the one
prescribed path until h+1 fields agree. A continuation inside this
operand does not affect the earlier sites. Both continuations now
start at the same weighted prescribed endpoint. Join them, marking
its h+1 old applications there to follow their unique surviving
copies. This gives **one** common weighted endpoint.

At depth h+1 follow the last operands to the right binder of the
terminal B B. This is intrinsic since each proper reduct of P
is H′ P′ with H′ a reduct of the zero B M B D I and P′ a reduct
of P. Reversing an opening on this tail follows the right x of
x x. Reversing the single extra *old* opening of the short reading
instead follows the right s in s s, its bare B supply and the
second x in x M x D I. Each leads back to the original right B.

Give width one to the h+1 right edges into the selected pair second
components along this path and zero to all other right edges. The
widths define consecutive intervals starting at zero. Project the
path backwards. At a step entering a substituted copy put the sum
of the widths through the body to that use on the former operand
edge and keep the suffix inside the copy. A body-only path adds
just left and binder edges. Thus forward steps refine intervals.

We use [noncrossing §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/gate-intervals.md#1-noncrossing-without-a-normal-form).
For two paths from the same weighted term to the same weighted
endpoint, projections agree initially and no two intermediate
intervals cross. Briefly, commuting the first head step past an
earlier internal step preserves the projected source path and
widths. In the operand use the selected copy. In the body the
preliminary grouping to a selected variable is wholly inside the
sum on the operand edge. If the root weight did not increase,
restrict to the chosen child. Otherwise both arms took the first
head step. Move it first on both and induct on endpoint size,
then the increase of weight along the operator spine through its
first binder or variable. A head step strictly increases this sum
and internal steps preserve it. Any lost intermediate interval
was that head redex's operand interval, already present at the
source, so cannot cross a refinement. This proof uses equal
endpoint weights and requires no normal form.

On the short reading the extra unit collects first on the s supply,
then on the terminal B B right edge. On the long reading the extra
unit is outside U and the terminal edge gets zero. Across the
identical W →* V′ the terminal edge stays intact by §4. A whole
copy can collect widths above it only. Thus in W the two lists
above this edge are identical, of sum h, offset by one unit.
A width greater than one would cross its translate. There are at
most r(W)−1 edges before the last one. By (5) and (6),

    h ≤ r(W)−1 ≤ (r(T)−1) (∏ₜ(4nₜ+1)−1)/2 ≤ R(n).                    (7)

This includes h = 0. Combining (7), (3) and (2) contradicts (1).

## 6. What remains

At p > 8 the starting height can still be priced by (3) when
h(p−8) ≤ 8Nᵢ. But one split can now open more than one level.
After many splits a formerly cheap child might have reached
the print floor before the comparison in §5. In particular one
cannot infer (7) for arbitrary p by just increasing the exponent
in (2). The next test must track the actual first change from
the old operand to a printed pair. A growing term in an unrelated
part of the list does not witness such a change.

[Checks and limits](../../reviews/padded-minimum.md) · [Earlier schedule comparison](payments.md#5-fixing-the-enumeration-independently) · [General question](../../research/questions/Q001.md)
