# When one reduction has to use a parameter at the head

24 December 2026. Ordinary argument on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8048751160).
Use the two [walk comparisons](walk-words.md#2-two-comparisons-with-the-same-property).
The earlier-block argument in §3 comes from the parallel
investigation of the geometry of the walk. We use the original
stops throughout, without choosing a minimal set of reads.

## 1. Two requirements at one step or at separate steps

Use the [hypotheses and tests](backwards-paths.md#1-statement).
In brief, H(Ω K₀) and H(Ω K₁) have a common reduct, with the
two binary projections as labels, and no reduct of H(t) covers
the free t by root-active subterms. Consider either the original
comparison or the specified outgoing comparison. At a contraction

    (λz.M) N

consider the following two properties separately.

* **Body.** Some occurrence of this z is in an operand in M.
* **Argument.** Some reference y in N bound above the redex passes
  the stronger test. The path to it in N enters an operand, or
  starting with one pending item it reaches zero and ends positive.
  For this calculation add one down an operator and subtract one
  down a body, with a lower bound of zero.

**Claim. Each path must pass the argument test**, at a step where
z actually occurs. Each also has to pass the body test at a
step with a reference to an older binder in N, as proved in
[backwards paths §2](backwards-paths.md#2-a-reference-in-the-next-saved-argument).

If a path never passes both tests at the same step, the argument
test must occur with **just one** occurrence of z in M, on the
path down operators and bodies. For example, λv.y v can be the
argument passing the test and z w can be the body failing it.
In this remaining case there is also a time bound. Write c for
the number of steps of the path, necessarily positive, and D
for the greatest syntax depth in edges at its stages. Put

    L = (D+1) 4^(c−1).

There are arbitrarily late pairs of blocks moving in opposite
directions. The earlier block contains a push and pop at such
a deletion and the later block contains the sole lookup of
this binding, within L original visits of its push. The same
bound holds for the distance from the end of the earlier
block to the start of the later one. These pairs can be
required to contain arbitrarily long matched rows. The
binding with the short time to its lookup need not be in
one of those long rows. See §4 for the precise quantifiers.

Thus the possible separation of the two tests requires actual
calls close together, even though no uniform bound is imposed
on segment lengths or application waits. We do not exclude
such calls, or deduce a count after a cover.

**Route.** Suppose p is the path never passing both tests
together. Pair the p survivors to the q survivors by h.
The [shift](backwards-paths.md#5-if-one-path-misses-the-stronger-test)
moves all sufficiently late matched births in the family B
to the left in time. We show that a large such block must be
supplied from an earlier block moving right. Mark a pop at
the end of the leftward block and look at the transfers to it
across the end of the rightward one. We have to choose these
cuts carefully to get positive heights and matching of the
marks. The order argument now works on a **finite** list.
An entire suffix can disappear. Its first members give the
one-use parameters.

## 2. Which transfers can go across a cut?

Use the [walk and family B](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences).
Number visits in chronological order. Write p(a), l(a) for
the push and pop times of an allocation a, o(x) for the owner
of a lookup x, and S(x,t) when that actual lookup carries
the occurrence marked at visit t, before the next action.
Use the [reference convention](binding-choices.md#1-keeping-the-positions-of-variables)
also at variables. Function notation p(a) for a push time
is distinct from p for the whole reduction.

A read from a to b uses a lookup of a while b is pending,
strictly between p(b) and l(b). Use the following sets.

* R consists of B and all allocations reaching B by a path
  of reads. Γ consists of the lookups with some member of R
  pending. The owner of a lookup in Γ belongs to R.
* U consists of individual lookups selected at all sufficiently
  late stops of the thinned sequence defining B. Put O = U ∖ Γ.

For a fixed lookup the selection along this sequence stabilizes,
including when its owner belongs to B and the selected lookup
moves to infinity. The matching preserves and reflects B,
R, Γ, U and O on matched events. For R use the transport
of entire forward paths from any matched binding, in both
directions. For U use the matching of selected uses for each
stop. This does not assume invariance of an arbitrary minimal
choice.

**Marks at R pushes and pops.** Every lookup selected for
such a mark belongs to Γ or U. For a push in B this follows
from the [two-target argument](binding-order.md#4-compare-a-birth-with-a-later-stop).
If the selection does not persist at the later stops, a
positive path to B starts at this lookup. For any push in
R use [inheritance along reads](binding-choices.md#2-inheritance-along-reads)
up to a push in B. Either the same selection reaches it
or a path starting with that lookup reaches it. For a pop
use the same inheritance inside its wait.

We give the needed version of the
[interval argument](binding-choices.md#4-which-intervals-can-be-skipped)
since some members of R might have no reads back to R.

1. A lookup y in O selects every later R push. Otherwise
   some argument pending at y has a lookup k selected for
   this push by the backwards transfer rule. Its owner is
   outside R and hence k is outside Γ. By the preceding
   paragraph k is in U. Then y and k would both select the
   same sufficiently late stop although k's owner was
   pending at y.
2. There is no R pop in (p(o(y)), y] for y in O. First
   consider a B pop in this interval. Its owner is different
   from o(y), which has a constant selected use instead. At a
   sufficiently late
   chosen stop the B lookup is after y and both transfers
   are selected. This requires the B pop to precede the
   other push by [nesting](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences),
   a contradiction. For an R pop follow a read path to B.
   Pop times increase. If the last pop is after y, take the
   first edge a to b with l(a) < y < l(b), at lookup z.
   Then p(b) > y since no R frame is pending at y. The
   reference at z was installed at l(a), later than the
   saving of the argument entered at y and earlier than y.
   Thus y cannot select this reference. Some argument pending
   at y has a lookup k selecting z. By inheritance in the
   wait of b, either k selects b or a path starting at k
   reaches b. The former contradicts part 1 by the pending
   argument at y. The latter puts its owner in R, also
   impossible.
3. No Γ lookup can be in this interval. An R argument pending
   there would pop in it or still be pending at y.

In particular for a target t at an R pop, the finite recursion
of [binding choices §1](binding-choices.md#1-keeping-the-positions-of-variables)
restricts at every x in Γ to

    1[x<t] = S(x,t) + Σ S(y,t),

where y runs through lookups in Γ of arguments pending at x.
Only y before t can contribute. Indeed, any other selected y
in the unrestricted sum would be in O, contradicting part 3.
All indicated successor lookups are later than x.

## 3. Opposite directions

For each push and pop in R and each lookup in Γ that moves,
draw the closed time interval to its image by h. A **block**
is a connected component of the union of these intervals.
Each is finite, within one segment, and has one direction of
movement. Indeed two intervals in opposite directions cannot
overlap by strict increase and absence of fixed ordinary visits.

For two matched R pushes their push-to-pop intervals are
disjoint by the [row antichain](binding-order.md#1-dependencies-in-one-comparison).
The interval joining the pushes therefore overlaps the one
joining the pops. Both entire waits are in the same block.
Every matched Γ lookup is in such a wait with its mate.
Thus a block starts with a push and ends with a pop. An end
of a block cannot split a matched pair of Γ lookups.

Let J be a block moving left and t its last visit. It is an
R pop which survives p, since t is the right endpoint of a
leftward move. For x in Γ admitting h we have

    S(x,t) = S(h(x),t).

Indeed x is before t exactly when h(x) is. The pending
arguments and all their lookups match, as does membership in Γ.
Use the recursion of §2 backwards on the finite prefix. In
particular no assumption on transport of arbitrary marks
at intermediate times is needed.

**An earlier supplier.** Fix m ≥ 1 and take k = mc. Give
an allocation the rank equal to the maximum length in edges
of a read path ending there. A lookup has its owner's rank.
Use [the tree with the low ranks restored](binding-suppliers.md#2-change-the-tree-keeping-the-visits).
Its height in edges is bounded by a fixed Dₖ. Apart from
chronological edges its edges go from a push to the visit
just after a lookup z of this push of rank at least k.

On the tree path to any visit all such jumps correspond to
lookups selected for that visit. To see it, advance along
the path. At a jump the new selection includes that lookup
and all selections for the push, by the
[entered-root rule](binding-choices.md#1-keeping-the-positions-of-variables).
Along a chronological edge there is no change in selections
of rank at least k. The only case needing explanation is
a restored lookup of rank below k. In the **unrestricted**
backwards recursion S(x,·) can change at a lookup only if
that lookup is x itself or reached from x by successive
pending-argument edges. This follows by subtracting the
recursions for two adjacent target times, in reverse order
up to those times. The edges strictly increase rank.

Suppose J contains a row of R pushes in time order

    u₀ < … < uₙ,       h(uᵢ₊₁) = uᵢ,

with n+1 > (m+1)(Dₖ+1). The path to t has at most Dₖ+1
visits and at most Dₖ jumps. Hence some jump skips at least
m+1 of these pushes. For its lookup z we have

    p(o(z)) < uᵢ < … < uᵢ₊ₘ ≤ z < t,       S(z,t) = 1.

That lookup is in Γ. Otherwise it belongs to O and its
interval contains an R pop, since the skipped push and
pop are within the block and its push is before z.
More precisely, if the skipped push has not popped by z,
it is pending at z and already proves membership in Γ.

By [path transport](binding-suppliers.md#3-what-the-one-comparison-must-now-do)
the rank k lower bound pays for m forward moves by h.
All the lookup images stay in J and are selected for t.
Using order we have

    p(o(z)) < uᵢ ≤ hᵐ(z) < … < h(z) < z.

Since p(o(z)) < h(z) < z, nesting gives
p(o(z)) < p(o(h(z))). Here the two owners are distinct
because only one use per owner is selected for t. Strict
increase of h on pushes propagates this inequality through
the m moves, so **their births move right**. The m+1
births are in one block I of opposite direction, necessarily
strictly before J. This proves the earlier-supplier assertion.
It alone gives no uniform number of moves preserved when
going back from block to block.

Such J exist arbitrarily late for every fixed m. B is a
union of rows of unbounded sizes. By the assumed failure
of the joint test on p, all sufficiently late B births in
nontrivial rows move left wherever h applies, by
[backwards paths §5](backwards-paths.md#5-if-one-path-misses-the-stronger-test).
They belong to R. This is the only use of the shift in
the existence argument.

To put **both** blocks past any fixed cutoff, first choose m
at least as large as the desired row length and greater than
the total number of pushes in all blocks meeting the prefix.
There are only finitely many of them. Now choose a leftward
B row above the threshold for this m. Its earlier supplier
block has at least m+1 births and so also lies beyond the
cutoff. Moving just J out with m fixed would not suffice.

## 4. A finite list across a pop

Take **any** rightward I and later leftward J such that
a matched pair of R births in I has corresponding selected
Γ uses in J for the last pop t of J. We will prove the
time bound for this pair of blocks. Write u for the final
pop of I and v for the first push of J. List the transfers
selected for t for which

    push < u < selected lookup.

The pushes cannot equal u. Every listed lookup is in Γ,
since an O interval cannot contain u. Thus its owner is
in R. The list is closed under h and the inverse wherever
defined. This uses the two cuts at block endpoints, the
matching of actual selections in §3 and the matching of
the owners. The list is finite. In increasing order of
pushes its selected lookups are strictly decreasing since
all transfers span u.

For each listed use take the **outermost R argument pending**
there. Group by equality of these actual pushes. These
groups are intervals. Indeed the same R argument cannot
leave the stack and return, and an argument below it cannot
change while it is pending. The group matching is well
defined in both directions wherever a representative moves.
It is increasing, with no fixed point, since a fixed group
would fix its outermost R argument. Every group participating
in a match has all its uses in one block, the one containing
the entire wait of this moving R argument. The same holds
for its partner, in that same block.

**How a group can disappear.** Fix a listed birth that
survives p. Consider the first member d of a strictly
later group. If p deletes d, take the preceding member b
still present just before this contraction. Both lookup
events and the target pop t are still present at this stage.
Their original selections restrict exactly, so the two are
immediately nested for t. Indeed any intervening enclosing
transfer would have spanned u in the original list. This
uses only the original cut. The pop u need not survive.

The earlier reference y used at b lies in the saved operand
N of d and is bound above the contracting redex, by the
[single-step rule](backwards-paths.md#2-a-reference-in-the-next-saved-argument).
The path to y passes the stronger test. Here is why the
change from a bottom argument to an outermost R argument
is legitimate. The two uses retain all their pending
arguments at this stage. The first R argument, at the use
of d, must have popped by the use of b. The second R
argument was pushed after that pop. Otherwise either they
would have the same outermost R argument, or the second
could not remain on the stack. Consequently the minimum
height in between is strictly less than **both** endpoint
heights. An operand edge already suffices. For a path on
operators and bodies, subtract that minimum throughout.
The relative height follows the same push and pop rules,
starting positive, hitting zero and ending positive. If
the minimum is positive there are no empty-stack choices
and there is no pop below that minimum. If it is zero
use the original rule for an operator chosen at a stop.
The [unit-height calculation](backwards-paths.md#3-a-change-of-bottom-argument)
therefore applies in either case.

Since p never passes both tests, the parameter z of this
redex has **no occurrence in an operand**. It does have an
occurrence, the selected use at d. There is only one possible
such position, down the spine of M. Every lookup of this
allocation descends from its pop in the lexical visit tree.
The spine can be followed only once from that pop. Thus it
has a single lookup, with only direct descents in between.
In particular no later member of the list can still be
present. Otherwise its immediate successor among surviving
members would place this selected occurrence of z in an
operand by the same nesting rule. Survival of a binding
would preserve its actual uses, so uniqueness of the lookup
holds back on the original walk.

**Where it must happen.** Index groups from zero. Keep a
group on the p side if it has a surviving representative.
Write g for the increasing partial map from kept groups on
this side to their matched groups on the other. The pair
in the hypothesis gives a group i with i < g(i), via a
push in I and a selected use in J. Let r be the last kept
index. Every group s with i < s ≤ r keeps its first member.
Otherwise its deletion would leave a later survivor in r,
in the same group when s = r, contradicting the preceding
calculation. Thus

    g(s) ≥ s + g(i) − i > s      for i ≤ s ≤ r.

All uses of these groups **and of their images** are in J.
In fact the intervals from s to g(s) overlap successively
in group order. At both ends all uses are in the same block,
and the uses in between are there too by time order.

Choose a p survivor in r with birth in I. For r = i take
the starting witness. For r > i every birth in r is later
than that witness and still before u, so is in I. Its
image a has birth in I and use in J. Let d be the **first**
member of group g(r). It might differ from a. It is after
the chosen survivor in birth order and at or before a.
Hence its birth is in I, and so is its pop. For the latter
use nesting if d precedes a, and the matched wait if d = a.
The use of d is in J. Its group index is greater than r,
so d is deleted by p. By the calculation above this is
a contraction with the argument test, one spine occurrence
and a single lookup.

In fact every group after r loses its first member. The
contractions removing these first members occur in strictly
decreasing step order as the group index increases. At the
step removing one, no later member is still present. A
simultaneous removal of two cannot escape this argument,
which uses the list just **before** the step. In particular
there are at most c groups after r. This allows more than
one loss.

**Distance.** At the step removing d its pop is adjacent to
its push and the path from the pop to the lookup has at
most D edges. Through each previous step the distance of
these surviving endpoints expands by a factor at most four
going back. Indeed the [ordinary expansion](walk-words.md#3-forward-words)
puts the origin last and inserts at most the application,
the lambda and one lookup. This is a calculation with
ordinary visits, without signed replay. Write x(b) for the
selected use. There are at most c−1 earlier steps, so

    p(d) ≤ p(a) < u < v ≤ x(a) ≤ x(d),
    v − u ≤ x(a) − p(a) ≤ x(d) − p(d) ≤ L.

In particular even a **matched** binding on the q side has
a use within L visits, whether or not d itself is matched.
This proves the claim of §1 using the pairs supplied by §3.
It does not bound how far apart the two uses of a matched
pair can be, or how often a syntactic step can do this.

## 5. Checks and limits

From the repository root run
`python3.12 -IB experiments/resolution/opposite_blocks.py`.
The [finite checks](../../experiments/resolution/opposite_blocks.py)
use Python 3.12.5 without optimization. For a control on the
boundary take (λd.(λw.w) d) I. The lookup of d reaches the
identity across the intervening pop of w, at height zero.
That arbitrary pop does not have the hypothesis used in §2.

For finite moving examples use nested lambda applications
binding b₀ = λv.f v and bᵢ₊₁ = λv.bᵢ v up to bₙ. Finish
with bₙ w wrapped in 0, 1 or 4 identity calls. The two paths
remove the identity calls, then shorten the chain k times,
one path from the last binding and one from the first,
contracting each exposed call. Follow the run up to the
display f applied to its operand. The last-binding path
has no simultaneous success of the two tests. Its lost
bindings have one head use each. The identities add three
visits each between the moving blocks. Across 1 ≤ k ≤ n ≤ 9
the 135 path pairs gave 495 such removals. The script
compares the two lifts with direct execution, finds the
actual selected transfers at the final pop and checks the
order of deletion. This control uses the two finite blocks
of the comparison. It does not instantiate the infinite B.

The separate height check covers words of one to eight
pushes, direct operator choices or body descents in total,
with starting heights one through five. There were 2,104
paths with the required drop, including 701 with positive
minimum. A finite order check on two to eight births varies
the group and survivor lists under the interior retention
rule. It gave 42,204 forward cases, counting a choice of i.
In 12,791 the image of the last retained birth was not first
in its group. In 27,245 several groups followed r. All
bounded calculations leave the general implication open
apart from the ordinary argument.

[Exploratory Lean checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8048894585)
test exclusion of an intervening R pop under the reference
and switch laws, the terminal order calculation with its
time bound on removals, and expansion of a distance. From
`formal/` at e2ade6f run
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
on each input. Lean 4.33.1 reports at most propext,
Classical.choice and Quot.sound. These checks do not prove
the laws or the machine arguments. In that order the
SHA-256 digests are

    393d6ccf84d628c95a96adc20eb1e0f0ae4fe4370841bad366ef2c119f5965aa
    391b01c6ca1527d1f7b6d721386a9773c6b6dac6609d2020688e51f0d3061656
    57da60819e5a8e0b9b1c189f6636defa4fd32ac0b1de9a8541f19b055f5350af

Two [independent reviews](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8049263064)
at efa36ed checked the selection argument and the one-use
bound. The link gives separate Lean tests for transfer and
restoration in the selection recursion and for a strict
intermediate height drop. A useful finite control from the
second review is to bind these definitions in order

    b₀ = λv₀ e₀. f v₀
    b₁ = λv₁ e₁. b₀ v₁ e₁
    b₂ = λv₂. b₁ v₂
    b₃ = b₂
    body = b₃ W E.

A binding b = N in M abbreviates (λb.M) N. Use fresh free
f, W, E. Contract the binders b₃,b₂,v₂,b₁,v₁,e₁ on p
and b₀,v₀,e₀,b₁,v₁,b₂ on q. Both give the same term up to
bound names. For this control take the read ancestors of
the v frames, including those frames, as R. With t the pop
of v₀, the selected uses of the b bindings in birth order
are 19,14,11,10 from time zero. Their outermost R frames
are v₀,v₁,v₂,v₂. The image of b₀ is b₃ but d is b₂.
Between 11 and 14 the true bottom e₁ stays pending and
the height drops to one. This tests the group distinction
and the choice of d with finite sinks in place of B.

**Next question.** Can the short one-use calls at these
changes of direction coexist with unbounded repeated reads
at the births moving left, on one finite pair of scripts?
