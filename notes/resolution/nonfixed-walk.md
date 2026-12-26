# Two finite reductions cannot move every binding

26 December 2026. Ordinary proof for [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149).
[Review and checks](../../reviews/root-cover.md).

## 1. Statement and idea

Suppose an infinite walk in a finite lambda term compares two ways
of reducing it. At each application the walk may save the argument
and later read it more than once. We distinguish the visits, even to
the same position. If the reductions preserve corresponding walks
in the sense below, **some ordinary binding must match itself**.

The difficulty is that one lookup can lead to many later lookups.
Counting all paths between them allows cancellation. We instead mark
one occurrence at a time. Group the lookups that have to occur together
in its history. A group can be used again with different lookups.
The change of a single bit counts paths through these groups, with
no negative contributions. So two different children can have no
common descendant. We then force two such children to reach the
same vertex by following marks at the groups' first pushes.

The [application to lambda terms](root-cover.md) derives the matching
from a collision and failure of a root-active cover. No repeated grid
of comparisons, regularity of an infinite tree or bound on the number
of lookups of one binding is assumed.

**Walk.** Use the [unshared machine](binding-order.md#2-one-walk-with-no-fixed-bundles).
An ordinary application pushes its operand with the current environment
and proceeds to the operator. A lambda pops the top argument and binds
its parameter to it. A lookup enters the saved argument with its saved
environment and the current stack. There are infinitely many finite
segments starting and ending at empty stack. A stop opens a lambda
with a fresh neutral or inspects an application, entering either child
in the current environment instead of pushing. Each ordinary push
has a pop in its segment.

Write p(b), l(b) for the push and pop of an allocation b. Its bundle
also contains *all* its lookups, even in later segments. At a lookup x
write o(x) for its owner. A cut t is just before visit t, with visits
numbered from zero.

**Matching.** Two fixed finite reductions project the walk to walks
agreeing in visit kinds, stops, stack heights and binding links. Each
projection deletes whole ordinary bundles, retains every stop, and
at each surviving event retains the whole stack of pending arguments
with their identities. The projections are walks on finite terms.
Match the first survivors to the second in chronological order.
The resulting increasing partial bijection h preserves segments,
matches whole bundles with lookups by ordinal and matches pending
arguments slot by slot. See [binding order §1](binding-order.md#1-dependencies-in-one-comparison).
Only these properties of projection are needed. Assume for a
contradiction that no ordinary matched visit is fixed. An event or
binding **moves** if in the domain or image of h. We may orient a
comparison by replacing h with its inverse.

## 2. Selecting one occurrence

Mark the current root at a cut. Keep a unary reference when a pop
substitutes the saved operand for each bound occurrence. A mark on
a reference is on the reference itself. At a lookup x stamp all
nodes of the entered copy with x, retaining any earlier stamps.
Let S(x,t) be 1 if x is among the stamps of the mark at t and
0 otherwise. In particular S(x,t) = 0 for x ≥ t.

We use the following rules from [binding choices §1](binding-choices.md#1-keeping-the-positions-of-variables)
and the [selected forest](first-choice.md#2-two-kinds-of-difference).

* An owner has at most one selected use at a cut. For a selected x
  call [p(o(x)),x] its transfer, with wait [p(o(x)),l(o(x))].
  Selected transfers are disjoint or nested. Inside a transfer the
  next selected push is after the outer pop. Thus selected waits
  are disjoint. Indeed a lookup of b enters its operand with the
  history at p(b), the new stamp and the entries on the lexical
  path from l(b) to that lookup. Those entries have pushes after
  l(b) and uses before this lookup. At a nonlookup the root stamps
  do not change.
* Write x → y for lookups with p(o(y)) < x < l(o(y)). Then

      S(x,t) + sum over x → y of S(y,t) = [x < t].                         (1)

  For x < t the traced occurrence at x is either in the operator
  or in exactly one pending frame whose selected entry is y.
  Only y < t contribute and x < y, so descending substitution on
  a finite prefix suffices.

If x < y are selected together and p(o(y)) < x, then at **every**
cut v,

    S(y,v) ≤ S(x,v).                                              (2)

Indeed the inner selected forest is fixed by the actual use y.
Alternatively solve (1) inside (p(o(y)),y) whenever y is selected.
No successor of an interior lookup with use after y can be selected.
Its owner would be pending in this interval, precluding completion
of its wait before p(o(y)), while its use precludes nesting inside y.
Thus the boundary data are always the same.

Two cuts v,w align if z < v precisely when h(z) < w for every
source lookup z with an image. Then S(z,v) = S(h(z),w), by (1)
and transport of all pending slots and their lookups. Likewise
a cut projects to the position after its retained prefix, and
selection of every surviving lookup agrees there. This includes
a cut at a deleted visit.

A change of S(x,·) between cuts requires x or a successor along
a path in (1) between them. Follow a changed successor while the
right sides agree. Times increase within a finite prefix. Thus if
x has an image, any raw change occurs at a lookup with an image.
A nonzero change across the wait of b requires b to have an
image too, since that lookup is inside its wait. The changes are
equal at corresponding single steps or waits by alignment at both
ends. All these assertions also hold for the inverse.

**Infinitely many moving suppliers.** On any sequence of marks
escaping to later segments, arbitrarily late moving owners each
have unbounded selected lookup times along the sequence.

Project along the first reduction. Its marks still escape since
every stop survives. Fix any segment boundary in this projected
walk. For visits on the suffix form a tree with the first visit
as root. The visit after a lookup of a push on the suffix is a
child of that push. All other visits are children of their
chronological predecessors. The tree has finite height. Ordinary
edges descend the finite syntax. Each chronological edge entering
an operand saved before the boundary jumps to code in an older
environment. Along a tree path successive such jumps have strictly
decreasing old push times. Indeed lexical descent, including a
new operand edge, can only keep old environment entries or discard
them. A jump to an old operand retains only entries older than
that push. There are finitely many old pushes.

Every new operand edge on a path to a mark gives a selected lookup
for it. New operand edges retain the history at their push, and a
jump to an old operand retains all stamps with pushes on the suffix,
since their pushes follow its pop. All other edges preserve stamps.
The union of paths to the infinitely many different projected marks
cannot be finitely branching at this finite height. Only a new push
can have infinitely many children. This gives unbounded selected
uses of that push. Lift back by (1). The owner survives the first
reduction, hence moves, and the boundary was arbitrary.

## 3. Blocks and their endpoints

Draw the closed intervals from ordinary visits to their images,
including empty-stack lookups. A block is a connected component
of their union. It lies in one finite segment. Its sign ε is +1
for movement to the right, −1 for movement to the left. Opposite
directions cannot overlap by strict increase and absence of fixed
visits. Waits of two matched pushes are disjoint by equal stack
height. The intervals joining their pushes and joining their pops
therefore overlap. Each moving wait lies in a single block. A
pending frame at a moving event itself moves, so the stack is empty
at both boundaries of a block. Use the cut **after** the final
event, which can be a lookup.

There are infinitely many blocks by §2 applied at the stops. Write
E(k) for the right cut of block k, starting with k = 1, and E(0) for
the initial cut. At either boundary the cut aligns to itself.
Between blocks the bits of moving lookups are constant by §2.

**Paired changes.** Suppose two finite binary lists f,g have
g ≤ f pointwise and agree at each end. Suppose every drop of g
has a strictly earlier drop of f and every drop of f a strictly
later drop of g. Then

    f(first) ≤ g(i) ≤ f(i) ≤ f(last)                               (3)

at all positions i. Starting at 1, the first drop of g would
require f to have dropped while g still had value 1. Ending at
0, the last drop of f would require g to drop later while f
stayed 0. This proves both inequalities. No monotonicity between
arbitrary interior cuts is claimed.

Take matched lookups x < x′ in a block J, their owners born
in a strictly earlier block. Suppose they are selected together
at some cut. Orient h to send x to x′. By (2) the bits f = S(x,·),
g = S(x′,·) satisfy g ≤ f. On **every** block pointing right
in this orientation, (3) applies to all raw cuts. Changes pair
in order strictly to the right by §2. On a leftward block read
the list backwards, since rises pair as well. In J itself f
is 1 just after x, so both bits are 1 at the end of J.

Call a moving lookup **external** if its birth block precedes
its use block. Call it **visible** if also selected at the end
of its use block. At the ends E(k) all selected external moving
lookups are visible, by pairing and the preceding paragraph.
A visible pair has opposite signs at birth and use by reverse
nesting of the two uses. At most one visible use of an owner
is in a given block.

## 4. A formula for cuts

Let v ≤ w and take the owners

    B(v,w) = {b | p(b) < v ≤ y for a use y of b selected at w}.

Suppose l(b) < v for all listed b. For any x define Δ as follows. The identity below holds for x < v.

    Δₓ(b) = S(x,l(b)) − S(x,p(b)).
    S(x,v) − S(x,w) = Σ_{b in B(v,w)} Δₓ(b).                       (4)

For the proof apply the triangular operator on the left of (1),
restricted to lookups before v, to both sides of (4). On the
left this counts selected successors at or after v for the mark
w, one for each listed b pending at x. On the right each Δₓ(b)
gives [p(b) < x < l(b)] by (1) at the two cuts, since both
are before v. The two images agree. Descending substitution proves
(4). The formula needs completion of the listed waits only.

**Prefixes of one nest.** Fix w = E(k) and an earlier block J.
List the selected transfers crossing E(J) at w in increasing push
order. They nest, with uses decreasing, and have disjoint waits.
For b on the list born in J use v just before p(b) or just after
l(b). Then B(v,w) is exactly the prefix strictly before b or
through b, respectively. An earlier crossing must enclose b,
and no selected wait can start inside b's wait. All listed waits
are complete at v.

For a lookup x born before J and used in J or earlier, (4) still
holds here even if x ≥ v. In that case x is in J and could not
be selected at w. Its transfer would start before p(b) and end
inside the transfer of b. All listed waits are complete before
x, so both sides are zero. This extension will let a cut pass
through a use block.

## 5. Which uses must occur together?

In each use block J take **all** visible uses. They are selected
together at E(J). Their transfers cross the left boundary of J,
so the uses are in reverse push order. The set is closed under
h and its inverse wherever defined. Within it take the connected
components of the intervals between paired uses, retaining just
the listed entries in each component. Call such a set α an
**activation**. Its set P of owners is a **group**.

The paired pushes of one edge are in one birth block. Any visible
use between its ends has its owner between those pushes, hence in
the same birth block. Consequently each group has one birth block
G(P), with sign ε(P) opposite to J. In the list of visible uses
we could equivalently take components in the reverse order of
their pushes. Each group is closed under matching. It is the
actual set of owners, so it may have different activations in
different blocks. Distinct possible groups can share an owner.
There are finitely many groups per birth block, at most one
activation per group per use block and at least one per group.

Here are two grouping facts also used at cuts inside a block K.
At such a cut assume that mates of every lookup **born before K**
agree in selection. Consider only these earlier births. At an
ordinary endpoint we have the same assumption for all births.

1. Every selected external use of a moving owner under consideration
   is visible, by co-selection with a mate and §3. Moreover an
   activation is present in full or absent. In the list of visible
   uses of J, a later selected use forces every earlier one by
   (2). A paired interval therefore cannot be split among the
   uses of an eligible component, whose births are all in the
   same block. Connectivity gives the assertion.
2. Within one birth block I, list the moving owners with a selected
   external use in push order. The transfers cross E(I). Thus any
   entry between two owners of the same present activation has
   its selected use between theirs, in their use block, and
   belongs to that very activation by the component construction.
   The list partitions into whole consecutive groups.

Write S_α(v) for the common selection bit and A_P(v) for the sum
of those bits over the activations of P. These are bits, since
two different activations of P use the same owners differently.
Before the events the contributions are zero, so all sums at
a fixed cut are finite.

## 6. The two cuts of a group

Let Q be born in J. Write q(Q) for the cut before its first push
and r(Q) for the cut after its last pop, both in push order.
Choose w at the end of the use block of any activation of Q.
Apply §4 to the list crossing E(J) at w.

At q(Q) and r(Q) all mates born before J agree in selection.
Indeed the moving members of the prefixes in §4 are closed under
matching. Earlier birth blocks contribute whole pairs since
their selected uses are beyond J. Among births in J the moving
crossings are the list in §5 part 2. At q(Q) take the groups
before Q, and at r(Q) add Q. In (4) at x and its mate the bits
at w agree. Each nonzero jump transports to the corresponding
wait with equal value by §2, in both directions. The extension
in §4 covers a mate still ahead in J. Later blocks are still
absent on both sides. This proves the assertion and makes both
grouping facts applicable at these special cuts.

For x born before J and used in J or earlier, subtraction of
the prefix formulas gives

    S(x,r(Q)) − S(x,q(Q)) = Σ_{b in Q} Δₓ(b)                       (5)

when x moves. Intervening unmatched owners have zero jump. More
precisely the bits at q(Q) and just after each successive pop
of Q have the individual Δₓ(b) as increments. This uses the
prefix formula at each of those pops. It does not require the
intermediate cuts to align.

Take an activation α in J, and x in α. Both bits in (5) are
common to α. Write their difference as d(α,Q). Then

    d(α,Q) ∈ {0,1}.                                                (6)

Indeed choose a pair x < x′ in α, orienting h to send x to x′.
The two lists in (5) satisfy (2) and agree at both ends. Every
nonzero jump for x is carried to the same jump for x′ on the
corresponding member of Q, strictly later in J, and conversely.
Apply (3). This sign assertion concerns an activation **used in**
J. Formula (5) for earlier use blocks need not have this sign.

## 7. A bit counts paths

Draw P → Q with label α if α is an activation of P used in
J = G(Q) and d(α,Q) = 1. This graph on groups is distinct from
the lookup relation in (1). From here on paths refer to groups.
An edge goes strictly forward in birth block, reverses sign and
has a unique label.

For α used in J and a cut t at E(J) or a later endpoint,

    S_α(t) + Σ_{Q : d(α,Q)=1} A_Q(t) = 1.                         (7)

This holds also at either special cut of a strictly later block.
Use (4) from E(J) to t at a member x of α, starting at 1. All
crossing waits are complete by the empty stack. A wait with
nonzero jump moves and ends after x, hence belongs to J.
The moving terms from J are just the selected external uses
of its owners. Group them by §5 and use (5)-(6).

For a block k > G(P) define

    T(P,k) = −ε(P) εₖ (A_P(E(k)) − A_P(E(k−1))).
    g(P,k) = [P has an activation in k].

Then

    T(P,k) = g(P,k) + Σ_{P → Q, G(Q)<k} T(Q,k).                    (8)

An activation in k first contributes 1 there and has sign
opposite to the birth of P. For each earlier activation take
the difference of (7) at the two endpoints, using the reversal
of sign on every edge. Later uses contribute zero. Notice that
an activation in k counts just once even if it supplies several
edges to groups born there.

By backward induction (8) counts paths from P ending at a group
with an activation in k, including the empty path if appropriate.
The sum is at most 1 since A_P is a bit. **Two distinct children
of P have no common descendant**, allowing a vertex to be its
own descendant. Otherwise take k to be any activation block of
the common descendant. The two paths would both count.

**Direct check at the two cuts.** Equivalently for G(P) < G(Z)
put D(P,Z) = A_P(r(Z)) − A_P(q(Z)). This refers only to earlier
births. Subtract (7) for each activation of P used before G(Z).
For the possible activation used in G(Z) apply (6) at Z. Later
uses have both bits zero. Summing gives

    D(P,Z) = [P → Z] − Σ_{P → Q, G(Q)<G(Z)} D(Q,Z).

Put D(Z,Z) = −1 by convention, without testing Z at its own cuts.
Then −ε(P) ε(Z) D(P,Z) counts precisely the paths from P to Z,
by backward induction with that diagonal contributing 1 after
normalization. In this calculation the only group in the target
block counted as a child is Z itself. This gives the same fork
exclusion directly and is the version used in the Lean check.

## 8. Following a lost selection

Say β reaches Q if a positive path to Q starts with an edge
labelled by that particular activation β.

**Detection.** If β has birth block before G(Q) and its bit
differs between q(Q) and r(Q), then β reaches Q. A later use
block is impossible. In the same use block as Q's birth use (6)
and the definition of the edge. For an earlier use block subtract
(7) at the two cuts. Some recipient's bit changes, so some actual
activation of that recipient changes. Repeat, strictly increasing
use block up to G(Q). In particular, by (5), a nonzero sum of
jumps over Q for x in β implies that β reaches Q. A group born
before the use block of x gives only zero jumps.

**Inheritance.** Suppose P → Q by α and β has birth block
strictly before G(P). Then

    S_β(q(P)) = 1   implies   S_β(q(Q)) = 1 or β reaches Q.        (9)

By detection it suffices to treat loss from q(P) to r(Q).
The bit of α is 0 at q(Q) and 1 at r(Q). Use (4) from q(P)
to r(Q) at x in β. Every crossing encloses the first transfer
of P selected by α, so its wait is complete and its use follows
that transfer's use in J = G(Q), still in J. The moving crossings
are whole groups. Among earlier birth blocks take the groups
with uses in J. In G(P) take those with uses in J preceding P
in push order. None can straddle P by §5. Unmatched crossings
make zero change.

By (4) one such group B has nonzero sum of jumps, so β reaches B.
The activation γ of B at r(Q) must be absent at q(Q). A selected
enclosing use of γ would force that enclosed use of α by (2).
Thus d(γ,Q) = 1 since γ uses J, giving B → Q as required.

## 9. Repeated choices of marks

Consider sequences of endpoints or first cuts q(P) with block
numbers tending to infinity. Thin to convergence simultaneously
for every moving owner and group. For each, the selected external
use or activation is eventually absent, eventually one specific
choice, or eventually present with use block tending to infinity.
These alternatives follow by countable diagonal thinning since
each bounded set of blocks has just finitely many choices. At
special cuts always ignore groups born in that block or later,
a finite initial exception for each fixed group.

For a converged sequence s let C(s) be the groups in the third
case, and A(s) all their ancestors, including C(s). By §2 there
are moving owners with unbounded selected uses in arbitrarily
late birth blocks. These uses are eventually external on the
chosen subsequence. There are finitely many possible groups of
one birth block. By convergence and §§5-6 at least one such
group varies. Thus C(s) has unbounded birth blocks. Starting
with endpoints this also supplies arbitrarily late first cuts.

Suppose P ∈ C(s), β is born strictly earlier, and S_β(q(P)) = 1.
Then β either selects every sufficiently late mark of s or
reaches some member of C(s). Indeed, in the alternative of
eventual nonselection, use (4) from q(P) to each late mark.
As in (9) all crossings enclose the first chosen P transfer.
The moving crossings form whole groups by §5. Here their use
blocks may differ, but all their uses follow the chosen P use.
For x in β one group B has nonzero sum of jumps and is reached
by β. There are finitely many possibilities for B before q(P),
so one occurs with unbounded use blocks, placing it in C(s).

Iterate (9) along a path to C(s). We have proved

    P ∈ A(s),  G(owner group of β) < G(P),  S_β(q(P)) = 1
        ⇒  β eventually selects s or β reaches C(s).               (10)

Consequently any converged sequence t of first cuts q(Pᵢ) with
Pᵢ eventually in A(s) satisfies A(t) ⊆ A(s). In fact each H in
C(t) has infinitely many different activations selected at
these cuts. At most one is eventually selected on s. By (10)
the others, after the birth threshold, supply paths to C(s).
Thus H lies in A(s) and has children in A(s) in arbitrarily
late blocks.

## 10. A common descendant is forced

Choose A = A(s) minimal under inclusion among converged sequences
of first cuts. Here are details of existence. For any descending
sequence of such ancestries A(sᵢ), take Pᵢ ∈ A(sᵢ) in strictly
increasing birth blocks. Thin their first cuts to convergence.
By (10) the new ancestry lies in every A(sᵢ). Enumerate the
countably many groups. At each stage shrink the current ancestry
to one omitting the next group if possible. A lower bound just
constructed is minimal, since a further proper subset would have
permitted omission of a missing group at its stage.

For **every** converged sequence of first cuts of groups in A
with birth blocks tending to infinity, the varying groups
therefore have ancestry A. By §9 these varying groups have
children in A in arbitrarily late blocks. Thus each member of
A has a child in A, by taking a path to a varying group or
using such a child directly. Some B in A has distinct children
P,Q in A.

Start an infinite path at P taking children in A. Thin its first
cuts to convergence. By minimality Q reaches a group H varying
on those cuts. Take two sampled vertices in order, both after
the birth of H, with different selected activations of H. The
first activation β is absent at the second vertex. Along the
finite intervening path there is a first edge losing this bit.
By (9) β reaches the target of that edge. Hence Q and P both
reach that very vertex, contradicting (8).

This rules out the proposed matching. The inference is for a
walk on finite terms with the stated projections. It makes no
claim that an arbitrary sequence of finite matching diagrams
comes from one such walk.
