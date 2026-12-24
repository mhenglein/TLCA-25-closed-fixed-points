# Which bindings must each reduction remove?

2026-12-24. Ordinary argument on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8047731962).
Use the two [walk comparisons](walk-words.md#2-two-comparisons-with-the-same-property).
The previous [copy test](copied-arguments.md) is on the union of
two paths. Here we can put a requirement on **each** path, and
on every pair of successive projections in the same direction.

## 1. Statement

Use P = Ω K₀ and Q = Ω K₁, with the two binary projections.
Suppose H(P) →* S ←* H(Q) for a finite term H(t), and no reduct
of H(t) covers the free t by root-active subterms. Ignore
internal stutters of the fillings. A **link** at a contraction

    (λz.M) N

will mean the following literal positions there.

* N contains a variable occurrence y bound by a lambda strictly
  above the redex.
* In M some application has an occurrence of this z in its
  operand, free relative to M.

These are two different occurrences. For the **stronger test**,
the path in N down to that y must either enter an operand, or
meet the following condition. Start at height one, add one on
going to an operator and subtract one down a lambda body,
staying at zero instead of going negative. Reach zero at least
once and finish strictly positive.

For example, the older reference in N = y or λd.y fails the
stronger test. The operator y in y I fails too. It is already
being applied, but no lambda above it first clears the pending
argument. The occurrence in λd.y d passes. Entering an operand
only passes a necessary test and need not give a feasible run.

**Results.** Take either the original comparison into S or the
specified outgoing comparison from S.

1. Each path contains a contraction with a link. In fact each
   removes such a binding in every sufficiently late segment
   in which the family B below has a birth.
2. At least one path has a link passing the stronger test.
   If a particular path has none, there is a specific remaining
   possibility. On the tail, the matching from that path to the
   other moves every group of late uses to the **immediately
   preceding** group. Consecutive birth segments with births
   must overlap in one group. See §5.
3. For any k ≥ 1 take k successive projections in each of the
   two directions, starting at the same level. In every
   sufficiently late segment with a B row of at least k+1
   members, each composite removes at least k−1 different
   bindings passing the stronger test and one composite removes
   at least k. Such segments exist arbitrarily late. In
   particular **both** two-level paths must pass the stronger
   test.

The counts are of actual allocations. A single syntactic step
can remove many allocations. No duplication is required of
these particular steps. They need not be the step found by
the copy test. Applied to the free-label term in
[the power argument](cover-test.md#4-testing-the-free-label),
failure of a necessary test under the inert collision gives
a cover of that term. Passage to an open power also uses
the collision at distinct normal labels in that argument.
Finite total count would give both collisions. We do not exclude
all the indicated configurations, or count after a cover.

**Route.** Follow the occurrence at a late stop back through
its nested substitutions. Consecutive bindings give an actual
variable in the next saved argument. Track exactly how that
link splits in a reverse beta step. Group the late uses which
share the bottom item of the machine stack. A group cannot be
matched to itself. Use the resulting displacement to count
the lost groups.

## 2. A reference in the next saved argument

Recall the [walk with no fixed ordinary visits](binding-order.md#2-one-walk-with-no-fixed-bundles).
An ordinary binding has a push, a pop and the lookups of the
argument saved by that push. Stops have empty stack and a
continuation enters one child directly. A segment ends with
its stop. A single comparison on this walk consists of two
projections p and q. Pair their surviving visits in order.
Write h from the p survivors to the q survivors. A pair keeps
its segment. The pairing preserves whole bindings, lookup
ordinals and the pending stack slot by slot. On stops it is
the identity. On ordinary visits it has no fixed points. A
row of bindings is a whole chain under h, including both ends.

Use [the family B](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences)
for a subsequence of stops tending to infinity. A binding
belongs to B when on this subsequence it eventually carries
the same marked stop as the other earlier members, through
a selected lookup whose time tends to infinity. More precisely
the mark at each chosen stop is its own root occurrence. Every
finite subset of B carries this one mark at all sufficiently
late choices. The stops at different choices can be different.
Order B by birth, meaning the push. Write x(b) for the actual
selected lookup at the current choice for b. In a finite
initial part of B the selected lookups are in reverse order,
after all its pops. Each has positive stack height. Indeed an
empty-stack lookup loses access to its own allocation forever,
as the saved environment predates the push. B is a union of
whole finite rows of unbounded sizes.

All these facts apply after deletion. For a surviving binding
and a surviving target the selected use projects exactly.
The varying bindings in any finite projection are just the
surviving members of B. A time tending to infinity continues
to do so since all stops survive and each segment is finite.
The two projections agree on the family and on the selected
uses in the common target. As usual the terms at corresponding
ends need only agree on visited syntax.

For consecutive b,c in B, the pop of b is a lexical ancestor
of the push of c, and x(b) is **in the operand of c**, free
relative to that operand. This is the
[successive members lemma](binding-suppliers.md#1-two-facts-about-syntax).
It applies at each intermediate term as well. In tracing from
x(b) back to its binder, the jumps from entered operands to
their allocating pushes omit exactly the immediately nested
transfers. The last transfer still waiting for its selected
use between these two births is the one at c. For a fixed
pair, every intervening birth that only uses a constant
selection has made it before the late use of c. Thus there
is a literal operand edge of c on this lexical path.

More precisely the visit **just after** x(c) is a lexical
ancestor of x(b), allowing equality. Trace the b reference
inside the saved argument of c. If it required entering a
further saved reference already present there, that enclosing
reference would have been installed after the b reference
and before c was pushed. Its entry would be selected between
x(c) and x(b), giving the excluded intermediate interval.
A later copying of part of the argument takes the occurrence
back to the same entry when followed to its allocating push.
Thus this is the actual activation of c, even if the argument
is entered many times.

**One-step rule.** Record the pair of addresses

    (address of x(b), address of the push of c).

At a beta step write r for its application and o for the
origin map on surviving addresses, with 0 for an operator or
body and 1 for an operand. Take a link (v,a) between consecutive
bindings *after* this step. It expands to the following list
of old links.

* If o(v) starts with o(a)1, use just (o(v),o(a)).
* Otherwise use (o(v),r) followed by (z,o(a)), where z here
  denotes the address of the occurrence responsible for the
  copy containing v.

To prove this, look at the old members between the two
survivors. They were deleted at r. Two consecutive such
members are impossible. The push of the second would have
address r strictly inside the lambda at r0. With none, the
old operand containment holds by the lemma. With one, call
it d. Then x(b) was in N at r1 and x(d) was in the old
operand of c, in the body at r00. This puts the two old
positions in disjoint subtrees. The selected entry into N
is precisely the lookup x(d) through which x(b) is reached.
So v is in the copy at x(d). This proves both cases, even
if the mark is reached via further stored arguments. The
rule composes by expanding each link in order.

Now take one of the contractions that deletes a member d of
B. Provided there is an earlier survivor, in the term just
before deletion take the then consecutive triple b,d,c.
There is always a later survivor, since arbitrarily long
rows remain after finitely many levels. The preceding
calculation gives a link as in §1, with y at x(b) in N and
z at x(d) in the operand of c in M. For any fixed composite
on each side we can choose an earlier survivor once and for
all, then consider births in later segments. In particular
on each single path, some member of every nonempty birth
segment is lost. Otherwise every B member of that segment
would survive on both paths by equality of the projected
counts. An increasing bijection of this finite ordered set
would fix them all. This proves part 1.

## 3. A change of bottom argument

Thin the chosen stops further so that for each pair of B
members the assertion that their selected lookups have the
same bottom pending push stabilizes. Use successive infinite
subsequences and the diagonal, keeping the previous properties.
Group members by this eventual equality of actual pushes,
not equality of addresses.

Each group is an interval in B order. Indeed between two
lookups on the same bottom frame every intervening lookup
has it too, and the selected lookup order is reversed.
Different members in a single row are in different groups.
To see this, whenever b maps to c by h the selected uses
correspond, so the bottom at the earlier use in time maps
to the bottom at the other use, or conversely according to
the direction of h. The bottom must move. More generally
h gives a partially defined strictly increasing matching on
the groups. Multiple representatives in its domain give the
same image because the bottoms move by the same function.
The converse holds using the inverse. The order follows
from the order on B. There is no fixed group. An increasing
partial matching with no fixed points moves in one strict
direction along each orbit. This proves the assertion for a
whole row. There are infinitely many groups and all are
finite, since the finite rows have unbounded sizes.

For any projection, surviving selected lookups retain their
entire pending stack. In particular the group partition
restricts, with no merger of distinct remaining groups. Look
now at the **first** member d of a group which a path removes,
in a late segment as in §2. Here we require d itself to be
removed. It suffices that the path removes the group entirely.
Just before this step the earlier neighbor b still exists
and its selected lookup has a different bottom. Take the
link with N and y described above.

After x(d), enter N with positive height. By the time the
selected x(b) is reached the former bottom must have been
popped since x(b) has a different one. If the literal path
in N to the occurrence at x(b) has no operand edge, all
intervening visits are literal. Indeed the path from the
chosen operand entry to this occurrence descends just bodies
and operators. These are immediate chronological steps,
including any choices at stops. Every operator descent adds
one and each lambda body descent subtracts one down to zero.
A stop choosing an operator at empty stack would **not**
push. In that case the literal calculation keeping the push
is an upper bound after the first empty stack. At the actual
entry height the calculation is exact up to the first zero.
Started at one, it is at most the actual height until that
zero by monotonicity, agrees there and bounds the actual
height above thereafter. It too reaches zero and finishes
positive. An operand
edge is the separate alternative in the test. This proves
the stronger condition and in particular rules out every
string of lambdas ending in a variable.

## 4. Counting the first members lost

We spell out the orientations. Pair survivors forward from
the p path to the q path. Identify a visit at the next level
with an edge (i,h(i)). The next matching sends this to
(h(i),h²(i)), when defined. Indeed the further p step on
the q copy is the residual of p after q, so it tests whether
h(i) survives p. The further q step tests whether i survives
q. This is the [ordered intersection](walk-words.md#2-two-comparisons-with-the-same-property)
and its [iteration](persistent-cuts.md#3-repeating-the-comparison).
At a shared level we use the same path addresses on either
of the terms agreeing on the walk. Thus the endpoints for
k successive p and k successive q projections are paired
by hᵏ, with all intermediate moves defined. In particular
this applies to the actual original paths followed in the
indicated directions from S. We are not choosing fresh
unrelated joins at successive stages. For example start with
the paths e and g of [the walk construction](walk-words.md#2-two-comparisons-with-the-same-property).
Continue e by the residual e/g on S = G(Q), reaching L(Q).
Continue g by g/e on S = E(P), reaching L(P). The two copies
of S are identical. Here e/g means e after g.

Consider a birth segment with a B row of at least k+1 members.
Number the m groups touching its B births from zero in their
order of birth. On each side keep a group if at least one of
its members **in this segment** survives the composite.
There are equally many kept groups, say t, and t is positive.
Indeed hᵏ pairs the surviving B births in order and identifies
the two restricted group partitions because it matches the
bottom frames at the corresponding late lookups. The long
row supplies at least one such pair.

Each matched pair of groups differs by at least k places.
Follow the actual k moves of one of their members. They stay
in this birth segment. At the group level the first strict
movement continues strictly in the same direction, by §3.
All groups encountered are among the m being counted.

In particular the first kept indices on the two sides differ
by at least k. Each is at most m−t, so **each** list omits
at least k groups. Only group zero can have started before
the segment. Thus at least k−1 omitted groups on each side
have their first member here. If either list keeps group zero
it has at least k such omissions. If both omit group zero,
the larger first kept index is at least k+1, so both sides
have at least k such omissions.

We only need the first member of each of these groups to be
removed. The portion of the group in a later segment can
survive. Apply §3 to these distinct first members using an
earlier surviving birth on the respective side. This proves
part 3 and the first assertion of part 2 with k = 1. The
argument works afresh from every projected level, since rows
of unbounded sizes remain after any fixed number of moves.
It does not require the birth segments to be consecutive.

## 5. If one path misses the stronger test

Call the path missing the stronger link p and the other q.
Orient h from p to q. By §3 every sufficiently late group
retains its first member on this path. Number **all** groups
from zero. There is now a strictly increasing map g on a tail
of the natural numbers, sending a group to the group matched
to it by h. It has no fixed points. In particular g(j)−j is
nondecreasing there.

In any sufficiently late birth segment containing a new group,
take the **last** new group. Its first member is matched within
the segment, so the image cannot be later. Such indices occur
arbitrarily far out. Hence g(j) < j throughout the tail.
For the **first** new group in such a segment the image can
be at most one group earlier. Only the group crossing the
left boundary could serve. Thus g(j) = j−1 there, and by
monotonicity of the difference the same holds thereafter.

In particular every sufficiently late birth segment with a
new group starts with part of the preceding group. If it has
births but no new group they continue the preceding one.
This proves the claimed overlap. Moreover on every finite
part of this tail, at all sufficiently late chosen stops
the selected uses all lie in **one** segment. Neighboring
groups have representatives related by h, hence selected
uses in the same segment. Within a group their bottom is
the same. The resulting segment can depend on the chosen
stop. The bottom frames of these groups, in temporal order,
are consecutive along h, with the opposite order to the
group births.

The first new group in a sufficiently late segment supplies
an additional restriction. Its first member has exactly one
forward h move. It cannot move twice since that would require
two earlier groups in the same birth segment. Its image is
therefore deleted by p. For instance, if p has c steps,
a chain of 2c consecutive reads cannot end at this first
member. The [path transport bound](binding-suppliers.md#3-what-the-one-comparison-must-now-do)
would give two moves. This argument concerns the first new
group only.

## 6. Tests and limits

**Why not just skip the waits?** For the mark at a given cut
one can omit the wait of a supplying push when its lookup
carries the mark. Consider (I I) v with I the identity and
contract its operator I I. The outer push waits through three
visits before the step, none after it. Compare cuts just before
and just after the lookup supplying v. At the second cut
the outer transfer is selected, at the first it is not.
The same adjacent push and pop in the projected prefix
therefore do not decide whether the old wait should be
skipped. This rules out that local reconstruction rule.
The calculation in §2 keeps the chosen transfer instead.

From the repository root run
`python3.12 -IB experiments/resolution/backwards_paths.py`.
The [probe](../../experiments/resolution/backwards_paths.py)
uses the walk machine and two calculations of selection.
One carries the forest of lexical operand entries. The
other uses the pending frames backwards as in
[binding choices §1](binding-choices.md#1-keeping-the-positions-of-variables).
It compares membership and closest enclosing interval at
each cut. It checks splicing by syntax against the actual
changes of nested transfers, the restriction of pending
stacks, and the height test. A chosen operator after a
frame empties gives a case with final test height two and
actual height one.

* For the [finite chains](binding-order.md#5-what-can-already-be-built)
  with n+1 bindings, 1 ≤ n ≤ 9, compare deletion of the
  first k or the last k for 1 ≤ k ≤ n. All 45 pairs gave the
  expected shift by k on the chain of selected uses at the
  fourth display, including the bottom frames. There were
  89,925 projected cuts and 31,020 splits, counting repeated
  comparisons. Other bindings can be fixed in these examples.
* Python 3.12.5, seed 2514927, depth six, at most five steps.
  Of 6,000 random draws, 1,442 had no steps, 1,290 finished
  and 3,268 were incomplete under the
  [walk limits](walk-words.md#7-checks-and-limits). The
  finished scripts gave 20,660 projected cuts, 17 splits
  and 223 tests with different bottom frames. The incomplete
  cases are unknown. Random stops only test the local rules.
* All 20,608 nonempty increasing partial matches without
  fixed points on two through nine positions gave the
  displacement and omission bounds for each nonempty power.
  There were 45,944 such powers. In 72 the bounds k−1 and k
  were both sharp under the allowance at group zero.

For a separate order check, take consecutive segments listing
the groups from a through a+n inclusive, the next segment
starting at a+n. Match each member except the first to its
predecessor within that segment. This realizes the shift of
§5 on the group numbers. The k-th power misses the first
k on one side and the last k on the other. The 1,260 overlap
tests vary n and k. This example only concerns order. It
does not give a single infinite machine walk.

The [external Lean inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8048118756)
test the displacement, counting and translation deductions
from their stated order hypotheses. From `formal/` at 6345bf5
run `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
on each. Lean 4.33.1 reports at most propext, Classical.choice
and Quot.sound. These tests do not formalize the transfer
or power arguments. The SHA-256 digests follow.

    1a91b551779a55895dbd742366c71b3628b95afd553fcc802c1ec3682595063a
    78891675a62c5e7d74a983f9c5fb15f54900021d138e1980e664e9f58c60c847

[Independent tests at 5817256](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8048478166)
checked the two height calculations and the equivalence in
§4 under the residual intersection hypothesis. They also
included 657 splits under a separate substitution calculation
and 150,510 segment powers on two through seven births.
Taking powers of the **groups alone** would be unsound.
For instance number four births from zero in groups 0,1,1,2
and take the arrows 0→2 and 1→3 on births. The group arrows
compose once but no birth has two moves. This is an order
example. The proof uses a row of actual bindings.

**Next question.** Can a single finite comparison realize
the tail in §5 with arbitrarily many births in one segment?
The obstruction to a counting-only argument is precisely
the group shared across a boundary. Excluding that case
would force the stronger test on both original paths.
