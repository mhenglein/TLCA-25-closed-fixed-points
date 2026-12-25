# Two uses of one actual call

25 December 2026. Ordinary argument on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8065408223),
from [the parallel investigation of marked uses](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8064748753).
Use the original pair of finite paths from the two inert fillings
to their common reduct, or the prescribed outgoing pair from that
reduct, as in [binding order §2](binding-order.md#2-one-walk-with-no-fixed-bundles).
As there, assume that H(t) has no reduct covering every free t by
root-active subterms. These are necessary conditions for that failure.
Counting all solutions even given a cover is a separate question.

## 1. Which call must be used twice?

For instance, consider

    (λz.z (z v)) (λw.y w).

The two z positions lie on different sides of one application.
The call of y in the saved argument can lose the old bottom
argument by popping at λw, then supply another one by applying
y to w. We show that both kinds of behaviour have to occur at
a single contraction, with a precise alternative for the argument.
A step satisfying the test alone gives no example of an uncovered
walk.

**Claim.** On the union of the two paths, a contraction

    (λz.M) N

has the following witnesses in the walk immediately before it.

1. The very same push at the redex has two lookups at different
   positions of this z. Both carry marks, one each, as specified
   below. The paths in M to the two lookups diverge at one
   actual application push. One takes its operator and the other
   enters its operand through a lookup. This application carries
   exactly one of the marks.
2. On each reading, the use of z enters N on the lexical path
   to a selected lookup of a variable y bound above the redex.
   The two y positions differ, or at least one of the passages
   from z to y changes the bottom pending argument.
   All four lookups have positive height.
3. In particular **the duplicating contraction itself** passes
   the [stronger argument test](backwards-paths.md#1-statement).
   If the exterior positions differ, one is in an operand in N.
   Only one variable can be reached along operators and bodies
   alone. If a bottom changes, use [the height calculation](backwards-paths.md#3-a-change-of-bottom-argument).
   In M at least one z is in an operand.

Here carrying a mark at a later stage means being retained from
its original list of selected uses. The mark itself may no longer
be present. The conclusion holds for either comparison separately.
It does not specify which path supplies the contraction.

Take the [first pushes in the read ancestry](first-choice.md#4-marks-with-two-positive-readings)
as marks in the eligible segments of §3. **For each n, every
sufficiently late eligible mark has at least n such witnesses**,
with the redex pushes born in different earlier segments.
Each compares this mark with an earlier one.
For any prescribed finite number we can require the same path,
step, two z positions, two y positions and branch orientations
throughout, with these data allowed to depend on the mark.

The previous [separation result](first-choice.md) tracked the first
different label in push order. Its separating step can involve
[different calls](between.md#1-two-actual-calls-to-the-copying-redex).
Here we start with **the earliest use in time
on one mark**, even among pairs which come from unrelated parts
of the two histories. We may choose a new minimum after a deletion.

## 2. A finite comparison at two cuts

Use a push as identifier for a binding, its **owner**. For a mark
take the finite [forest of selected uses](first-choice.md#2-two-kinds-of-difference).
Each node has one push and its actual selected lookup. A root
has depth zero. The children of a node describe the operand
entries on the lexical path from its binding lambda to its selected
variable. Children are strictly inside the parent's transfer
interval, which runs from push to selected lookup. Earlier
siblings have finished before later ones start. Any owner occurs
at most once. The number of roots and of children at each node
is bounded by the syntax depth.

Call an owner a difference at two marks t and u if selected at
both, with **different actual uses**. The labels of those uses,
meaning their raw variable addresses, might agree. At each cut,
projecting one step removes precisely the nodes at the contracted
application and promotes their children, in order. This holds at
a lost mark too, by [the forest update](first-choice.md#3-shortening-a-chain).
We can take the new cut just after the surviving actions before
the mark. Thus the remaining differences are precisely the old
ones whose owners survive.

**Earliest use.** If there are differences, take d with earliest
selected lookup on t. Denote the two selected lookups of d by x
and x′. Follow the actual lexical paths from the one pop of d
to x and x′. Neither ends strictly inside the other, since they
end at variable leaves. If the first different edge took two
entries to the same operand, those entries would use one push
at two different lookups. They would be selected children of d,
a difference earlier on t. A chosen child of an inspection admits
just one continuation. Thus the paths first separate at an
ordinary push g, by taking the operator on one path and the
operand on the other. In particular x and x′ have different labels.

This g is the **first push after d** selected on exactly one
reading. Indeed the operand edge at g gives a child of d.
The operator edge does not. On the common path before the split,
all operand entries, including their whole subtrees, agree.
Every new entry after the split starts with a later push. On
either mark any selected push between the pop of d and the split
must be nested under d. There is no selected push inside d's
wait since d itself is selected. This proves the assertion,
including when the first use of d in chronological order across
the two marks is on the operand side.

In fact at the earlier of x and x′ there is exactly one pending
frame b selected on the other mark, and its push is g or later.
Apply [the pending recursion](binding-choices.md#1-keeping-the-positions-of-variables)
to the other mark. It uses d by the later lookup, hence does
not select the earlier one. The pending witness b cannot carry
the earlier reading as well. Since the push of b is before the
earlier use and its pop afterwards, nesting places its push
after the pop of d and its selected use before the later use
of d. The first push assertion gives the bound by g.

## 3. The first bottom must lose the whole group

Write X for the source and Y for the target of the two projections
p and q, using the common walk addresses of the fillings. A segment
is eligible if it contains a Y birth in the varying family B of
[binding order §3](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences).
There are infinitely many such segments. In each, use the first
R push in X and the first R push in Y, independently. Here R is
the set of owners reaching B by zero or more reads. A lookup
belongs to Γ if an R frame is pending there.

The following properties are the reason for this choice of marks.
They follow from [first choice §4](first-choice.md#4-marks-with-two-positive-readings)
and [opposite blocks §2](opposite-blocks.md#2-which-transfers-can-go-across-a-cut).

* A difference has both selected uses in Γ. Any other possible
  selection at a mark is in O, the constant outside selections.
  Such an owner has only one O use and no Γ use.
* On Γ, selection projects and lifts exactly on **both** paths.
  The original marks need not map to the target marks.
  Consequently differences project by restriction and every
  difference in Y lifts through either path to a difference in X.
  Every retained lookup keeps its stack of actual pushes,
  and no ordinary push is fixed by the matching.
* An O use selects every later R push. Its interval contains no
  Γ lookup.

To see why the selected operand entry at g in §2 belongs to Γ,
measure times in X. Write m for the mark that does not select g,
x for its selected use of d, and y for the operand entry at g
on the other reading. Then g < x < m and x belongs to Γ. If y
were in O and before m it would select m. If y were at or after
m then the interval (g,y] would contain x. Both are impossible.
For b the earlier Γ lookup is already in its wait, again ruling
out O. This works at intermediate cuts too. Both selections
restrict from X, and the original g precedes both original marks
because it precedes the two retained uses.

Now take the earliest difference on the t reading in X. All
differences with the same bottom frame there form the first
group. At least one script erases **every** owner in this group.

Suppose each script kept some member, perhaps different ones.
The bottom push would survive on both paths. Its two images in
Y differ since it is an ordinary push. Take the earlier image
and a difference there supplied by that path. Lift this difference
through the other path. Its bottom on t is earlier than the original
one, by order preservation. Different pushes serving as bottoms start
at height zero, and their waits are disjoint in push order. Thus the
lifted use is earlier than the minimum. This is impossible.

## 4. Protecting both readings

We give a pair of eligible marks t before u in **any** prescribed
infinite subsequence, with an arbitrarily late lower cutoff on
the births we will use. Let k be the larger number of contractions
in the two scripts. Put D = 2^(k+1).

Thin the X marks so that for each owner the selected use is
eventually absent, eventually constant or tends to infinity.
This is the countable diagonal argument of binding order §3.
There are infinitely many owners in the third case. Indeed apply
[the suffix argument](binding-trees.md#2-which-reads-to-retain)
to these push marks after any segment boundary. Inline the finite
environment at that boundary. In the suffix, some push has
infinitely many distinct operand entries leading to the marks,
by finite height of the lexical tree. Its selected uses were
not constant or absent, so they tend to infinity.

Choose D such owners in increasing push order and let a be
the last one. Choose a segment boundary s beyond their births
and beyond the requested cutoff. On a tail all D selected uses
are after s in reverse birth order, hence nested. Stabilize
the labels or absence of the selected use of every owner born
by s. Include the label at **every stage** of both scripts where
the use survives. This is a finite colouring. Require distinct
actual selected uses of a on distinct marks of the subsequence.

There are only boundedly many slots at depths below D in each
forest. For each such slot thin further to constant absence,
a constant owner, or owners escaping every finite set. For the
constant owners, stabilize the selected labels through both
scripts as above. Pick t, then take u far enough out that
every escaping shallow owner at u avoids the entire finite list
at t. In particular any common owner with different labels at
a stage where it survives has depth at least D on u in the
original forest.

On t use as deadline the selected lookup of a, always measured
in **original** time. There is a difference before it. The two
uses of a have the same label, so their two paths separate at
distinct entries of one operand, giving an earlier difference.
For any surviving earliest difference still before the deadline,
§2 gives distinct current labels. Its birth must be after s.
Its original transfer on t therefore lies inside all D chosen
transfers. This gives depth at least D on t as well.

At each contraction adjacent nested entries cannot both disappear.
The child push is below the pop binding the parent and cannot
be at the same application. Thus a chain of n nodes retains at
least ⌊n/2⌋ at one step. The surviving portion of a chain is a
chain, by the projection rule. With original depth at least D
there are at least two nodes left after any of these scripts
in each chain down to a current minimum. In particular that
minimum has an immediate parent on both sides when it is removed.

## 5. Follow the minimum

Use a script erasing the first group, as supplied by §3.
Just before each step keep the earliest surviving difference
on t. It is still in that group and before the deadline until
we find the witness.

If this owner survives the step the minimum stays put. If it
is removed at (λz.M) N, §2 gives two different positions of z
and one actual branching push g in M. The immediate parent
on each reading is a lookup of a variable y in N bound above
the redex. Indeed the operand edge at the removed push is on
the actual lexical path from that parent's pop to its lookup.
The parent survives the step. Its original use is in Γ since
its interval contains the removed Γ use, ruling out O.

Two different exterior addresses or a changed bottom on either
reading give §1. Otherwise both exterior occurrences are at the
**same address** in N. They have the same owner. They use the
same environment saved at the one redex push, and the binder
is above it. See [the scope rule](binding-suppliers.md#1-two-facts-about-syntax). Their visits are distinct since they lie in different
operand entries. After deletion the new labels of these two uses
are different, at the copies substituted for the two z positions.

This common parent is a surviving difference in the original
first group. It has the same bottom on t as the removed one.
It is also before the deadline. Its birth is after s by the
distinct labels after the step. It was an ancestor of the removed
node on t in the original forest. All ancestors outside or equal
to the chosen node a have earlier births, so this parent lies
strictly below a.

Take the new earliest surviving difference, which can be
earlier than this parent. Nothing earlier than the original
first group can have appeared. The uses between the original
minimum and the parent have the same bottom, so the new minimum
is in the group and before the deadline. Section 4 protects
it on both readings. This proves the induction. As no difference
in this group survives the script, the witness must occur.

## 6. Many calls on every late mark

Whether two marks admit such a witness with a given lower bound
on birth depends only on the pair and that bound. The thinning
in §4 finds a pair without changing either of its histories.

Fix a lower segment bound l. Some finite r > l works as follows.
Every eligible mark after r has a witness with an earlier eligible
mark in (l,r], with redex push born after l. Otherwise pick one
eligible mark after l. With r its segment pick a later counterexample,
and repeat using the last segment picked as r. We get an infinite
subsequence with no pair as in §§4-5 after l, a contradiction.

Iterate with the previous r as the next l. On any eligible mark
after the first n windows we have one witness from each window.
Its redex push belongs to that window since it precedes the
earlier mark of the comparison. The pushes thus come from
different segments. There are finitely many path, step and
position choices. This proves the simultaneous assertion of §1.

There is also a version with a fixed step and fixed earlier
calls. Choose an eligible mark in the first window that works
for infinitely many later marks, then thin those later marks
to the same witness on that earlier reading. There are only
finitely many earlier pushes, lookup times before the earlier
mark, steps and addresses. Apply the same window argument to
the remaining infinite subsequence beyond the window. Continue
and thin the resulting earlier marks by the finite choices of
path, step and positions. On this subsequence each chosen
earlier activation witnesses the same test against **every**
subsequent mark. The later use of that activation need not
be a fixed visit.

## 7. Controls and scope

With d = λk.f k, run (λs.s (d v)) d. A binding w = A in T
means (λw.T) A. Choose the operand at each f application.
The common branching push is at (λs.s (d v)) d. The operand
use of d happens first. Its pending witness is the **later**
push at s (d v), not the branching push.

The minimum matters. With the same d bind a = λs u.s (d u) (d u)
and run a K₀ (a K₁ v), with the binary projections. The selected
d lookups have different variable labels. Their paths have already
separated at two operand entries of a, so the two visits to the
application separating their addresses are different pushes.
Taking the earlier difference at a gives one actual push.

Run `python3.12 -IB experiments/resolution/earliest_call.py` from
the repository root with Python 3.12.5. The [control](../../experiments/resolution/earliest_call.py)
finds the minimum by the equation on pending frames. It finds
the branching push independently by lexical parents.

* In twelve pairs from [the finite family](first-choice.md#6-controls-and-limits)
  with one to three groups, one to four forwarders and two calls,
  it checked loss of the first group in 664 ordered comparisons
  of stops. It also checked the actual fork when the minimum
  disappears. These terms grow with the parameters.
* In 18,000 random trials at depth six with seed 251225,
  7,062 completed. The other 10,938 are unknown, including
  the 400-visit cutoff and unsupported displays. Sampling
  pairs of cuts in both orders gave 29,238 comparisons with
  a difference, of which 90 used the operand first and 496
  needed a later pending witness. This test concerns §2 alone.
  Its inspections need not be fixed by a comparison.

Two additional tests reproduce controls from independent review.

* In the family with two groups, one forwarder and two calls,
  marks 24 and 52 select the uses at 9 and 37 of owner 6.
  Both have positive height. Push 8 carries only the latter mark,
  by the use at 34 with **empty** stack. Its interval contains
  the first use at 9. Thus positivity alone does not give the
  outside-interval exclusion needed in §3.
* Take I = λq.q, bind p₀ = λz.f ((λi.z I) I), then pⱼ = pⱼ₋₁
  up to j = 8, and run p₈ p₈. Choose the operand at each f.
  Mark the two pushes at the i redex and contract that redex,
  then the innermost alias. The cuts move from (30,45) to
  (30,43) to (27,39). Using source times the minimum changes
  from owner 16 to 14 after both marks have gone. The branching
  push remains 18.

The [independent reviews and test inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8065465161)
cover the two depth bounds, the saved environment, the actual
branch, the two readings of the first group and the windows.
An interpreter using named substitution checked 42,711 forks
and 71,756 cut restrictions including 2,680 lost cuts. A
separate test of 192 examples included 4,326 lost cuts.
In the test of parents at identical positions the two seeds
777 and 20261225 gave 2,176 and 157 comparisons, respectively,
all with a common owner. There were 333 and 56 capped runs,
respectively, which remain unknown.

Run each of the following inputs from the review link in
`formal/` at b841593 with
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
Lean 4.33.1 reports at most propext, Classical.choice and
Quot.sound. SHA-256 values in the order of the linked inputs,
omitting the separate [demand check](between.md#4-independent-checks-and-limit)

* Earlier two-path comparison, with the advance hypothesis
  `383e3bc496466a6b802fc38ffcd260b58544adf94eb65acab67dca9a801b1784`
* Saved entry and bottom change
  `28bb4f31cfe15dff9e14b37204e8c25b913da3e689f34257396c7b8fabe2c7c2`
* First bottom group and induction on steps
  `8acc1aa19b2c4a0b90c6f4684ae6ee2524e1c9141c8485edc766043abaca2ab2`
* Outside timing, chain lengths and a window
  `91766908d1bc359f8bffd9b19e458698f0db725241dc186f0af4c3b6a65e58b9`
* Two depth bounds and the iteration of windows
  `1f5f416f66004e00cee39b6e67ecf1fc2091429599ea44b7d8aafc7660bf8200`

The first tests an earlier induction with an advance assumption.
The changing minimum here uses the third and fourth checks.
The operational hypotheses and thinning are ordinary arguments.

The argument proves a necessary test for the cover problem.
It gives no bound on the number of times a fixed piece of
syntax may be called on the infinite walk. Can the two paths
together sustain the fixed sequence of repeated choices in §6?
