# Finding a repeated call on a prescribed reduction

25 December 2026. Ordinary argument on [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8066619205).
Use [binding order](binding-order.md) and [the earliest use](earliest-call.md).
We ask whether the necessary copying can be tested on a single
reduction chosen without knowing either of the paths witnessing
a collision. We still have to exclude such copying to obtain a
cover by this method. A cover itself leaves a counting problem.

**Update, 26 December 2026.** A different argument [rules out the walk](nonfixed-walk.md) that would be needed for an uncovered collision. The tests below remain conditional and the [covered control](rounds-test.md) still applies. See [the remaining count](root-cover.md#6-the-remaining-count).

## 1. Statement

Write P and Q for Ω applied to the two binary projections, where
Ω = (λx.x x)(λx.x x). Suppose H(P) →* S ←* H(Q) for a finite
term H(t) with a distinguished free variable and possibly other
free names. Lift to e and g from H(t), dropping internal stutters
of P and Q. Write E(t), G(t) for the endpoints. Assume no reduct
of H(t) covers all its free t by root-active subterms as in
[the third test](cover-test.md#1-three-tests).

Take **any** finite path d from H(t) on which e and g both have
empty residual. Here paths are lists of complete developments
of finite sets of redexes. A single contraction counts. Cross
the paths by the usual rectangles of residuals, developing all
copies of the marked redexes at each edge. Empty residual means
no work at all on the far edge, ignoring empty developments.

**Claim.** On d alone there is a contraction (λz.M) N passing
[the repeated call test](earliest-call.md#1-which-call-must-be-used-twice).
In particular on one walk it has infinitely many actual pushes
in different segments. At each of these the same binding supplies
two marked uses at different positions of z, separated at one
actual application in M. At the two operand entries there are
selected lookups in N of variables bound **above** the redex.
These positions in N differ or one of the two passages from z
to that lookup changes the bottom pending argument. All four
lookups have positive height.

More precisely [the two quantifiers](earliest-call.md#6-many-calls-on-every-late-mark)
are as follows, for each sequentialization of d.

* For any n, every sufficiently late eligible mark has n such
  witnesses against earlier marks, from distinct birth segments.
  The step and position data may be taken the same for those
  n witnesses, depending on the late mark.
* On an infinite subsequence a single step and fixed positions
  work throughout. Each earlier mark has a chosen activation
  that works against **every** later mark in that subsequence.
  The later lookup of that activation can vary.

In particular, take rounds of full development, developing
exactly the redexes present at the start of each round, including
residual copies. Let k be the larger number of nonempty developments
in e and g. Count a contraction even if it gives the same
term. Ignore a development with no redex selected.
**Every block of k consecutive full rounds**,
starting at any round, contains such a contraction. This
holds in every order of contractions within the rounds.
The walks can differ between blocks. Under the hypotheses
k cannot be zero, since with no steps the two fillings
already disagree at any occurrence of t.

For TLCA 25, [the free-label test](cover-test.md#4-testing-the-free-label)
provides the application H(t) = U(t). Finite count gives the two
collisions needed there, including the one at inert fillings
used here. It would suffice for the cover step to find a
sequence of full rounds with arbitrarily long gaps between
the required contractions. Even the test on the raw positions
in M and N from [the earliest use §1](earliest-call.md#1-which-call-must-be-used-twice)
would suffice. We have no such general strategy.

## 2. A comparison with extra contractions

Let T be the endpoint of d. Here d and g denote paths.
When invoking the earliest-use argument below, we refer to
its owner d and branching push g by their roles. The two rectangles, on the **open**
term, give

    H(t) --e--> E(t) --r--> T(t)        r = d/e
    H(t) --g--> G(t) --s--> T(t)        s = d/g
    H(t) ----------d------> T(t).

Indeed e/d and g/d do nothing. On filling, r and s start
at the same S and end at T(P) and T(Q). Use exactly these
outgoing paths in [binding order §2](binding-order.md#2-one-walk-with-no-fixed-bundles).
The construction there allows any join of E and G. It supplies
a walk Y on S and its projections Z on the two fillings of T.
There is no ordinary visit of Y paired with itself between
r and s. The stops correspond.

There is one walk X on H(t) projecting to Y by e and g
at the respective fillings and to Z by d. Moreover, every
visit in Z has the **same origin in X** along d, e followed
by r, and g followed by s.

To see this, work first up to the provisional display on
each segment. Use the [square for marked applications](persistent-cuts.md#2-what-one-reduction-removes)
on the rectangle for e and d. Tile that square over the
rectangle. Write K(p) for the set of indices of original
visits retained by p. Then

    K(e followed by r) = K(e) ∩ K(d) = K(d followed by e/d).

Since e/d is empty this is exactly K(d). Both lists of
origins are strictly increasing with these members. They
agree at every index. Likewise for g and d. Each complete
development deletes exactly the bundles for its marks,
so any complete sequentialization of each edge of d works.
For an inspection before the display the *same* Y visit
projects to the chosen Z visit on both paths. It therefore
lifts to the same X visit, also on d. Truncate there and
choose the same child. Both children of any retained
application correspond separately. The same applies to
the displayed choices and to older environment links.
This gives the assertion by induction on the segments.

As in [the original lifting argument](walk-words.md#2-two-comparisons-with-the-same-property),
the open closure at X has a display since it reduces to
the open projected focus. A variable display at free t
would survive to T and distinguish the two fillings. With
arguments, a permanent application already stops the run.
The same reasoning applies to E and G. No chosen walk
enters a filling. The common origins concern the actual
machine visits, not the equality of two raw addresses.

A common endpoint by itself would be insufficient. For
I (I v) the two single steps to I v leave different
identity calls. Conversely, an ordinary visit in Y **can** have
the same origin in X along e and g. For (λy.I (I y)) v
let e and g remove the two different identity applications.
In the common result (λy.I y) v the root push, its pop
and the lookup of y have common lifts. One full round d
deletes all three. This example tests only the maps.

Thus on X to Y we cannot infer distinct images of each
ordinary binding or bottom push, apply the moving blocks
of [opposite blocks §3](opposite-blocks.md), or conclude
that a common origin survives to Z. We use the absence
of fixed ordinary visits **only on Y to Z**.

## 3. The first group disappears on d

Take the sequence of stops defining the varying owners B on
the walks. One can first thin simultaneously for X, Y, Z,
by the selection and suffix argument in [binding order §3](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences).
Define R by backwards reachability from B along reads,
and Γ by having an R frame pending. Use the segments with
a Z birth in B. There are infinitely many, and in each
there is an R push on all three walks. Mark the first such
push on each walk separately.

On every arrow in §2 the selected uses in Γ project
exactly by restriction. These are [first choice §4](first-choice.md#4-marks-with-two-positive-readings)
and [opposite blocks §2](opposite-blocks.md#2-which-transfers-can-go-across-a-cut).
The facts used here are retention of whole bindings, their
pending frames and the same sequence of stops. In particular
the time cutoff on Γ for a mark is just the boundary of
its segment. The facts do not require absence of fixed
ordinary visits. For any two of the indicated marks, call
an owner a difference if selected on both with different
actual uses. Both uses are in Γ. Thus every target difference
lifts to a source difference through either incoming arrow,
and each surviving difference projects to a difference.

Group differences by the bottom pending push at their use
on the first reading. The bottom pushes of distinct groups
have disjoint waits in time order. Suppose a member survives d. Write b
for its bottom in X, and c for the projected bottom in Z.
Lift c through r and
s to pushes v and w of Y. Each is the bottom of a difference,
by lifting the difference in Z. These pushes are distinct
since c is ordinary and the outgoing comparison has no
fixed ordinary push. Suppose v precedes w, interchanging
the paths if needed.

* Lifting v through e, and w through g, gives b in both
  cases by §2.
* Lift v instead through g. It gives the bottom of a
  difference **earlier** than b. Lifting w through e
  similarly gives one **later** than b.

Consequently **both extreme groups disappear** on d.
In particular d loses the entire first group.

It now suffices to apply [the protection and minimum argument](earliest-call.md#4-protecting-both-readings)
on X with just d. Only the group deletion argument there
needs distinct images of a bottom. We replaced it above.
Fix the sequentialization of d with l single contractions.
In any infinite subsequence of the marks and after any lower
segment bound, protect the two
readings by thinning at depth 2^(l+1), stabilizing the
required labels at each of the l+1 stages. The suffix
argument applies to these X marks. Follow the minimum
until it is deleted. Unless the required call occurs,
the same outside position in N supplies both parents with
the same bottom on the first reading. This gives another
surviving difference in the original group before the deadline.
The minimum can be chosen afresh. Section 3 here supplies
exactly the final deletion contradiction needed in [§5](earliest-call.md#5-follow-the-minimum).
The finite windows and the fixed-step subsequence follow
as in §6 there.

## 4. Prescribing the rounds

Cross a path of k nonempty developments with a full round.
Its first edge marks a subset of the redexes of the round.
No mark of that edge remains after the round. The remaining
edges project to at most k−1 nonempty developments since
each projects to a development of the surviving copies.
Crossing k full rounds leaves nothing. Thus §§2-3 apply to
the initial block of k rounds. The protection in §3 can
use a much larger number of single contractions.

**The bound works at every offset.** Write A* for a full
round and A ⇒ B for one complete development, possibly
empty. If A ⇒ B then B ⇒ A*. Indeed the remaining old
marks give this step. Equivalently, induct on the parallel
reduction, using parallel substitution at a contracted root.
Apply this triangle property again to B ⇒ A*. We obtain

    A ⇒ B   implies   A* ⇒ B*.

Thus applying n full rounds to every vertex of e and g
gives paths from the new H to the new E and G within the
**original** numbers of developments. A full round commutes
with filling the free t by P or Q. Neither input is a
lambda, so no additional root redex is selected at an
application. Each is unchanged by its internal full round.
Induction on the open term, commuting substitutions at a
redex, now proves the assertion. Consequently the new E
and G still give the same S after n rounds, at their
respective fillings. The new H is still uncovered. Apply
the initial-block result there. This proves the uniform
bound without any assumption that the first two collision
paths have the same residuals after n rounds.

**Other schedules.** If after every finite prefix each
finite path from that point has empty residual after
some further finite prefix, then the required contractions
occur arbitrarily late. Choose a fresh collision at the
start of the tail by confluence, then absorb both paths.
No bound on gaps in these other schedules is claimed.
If the open term had no redexes, both inert fillings
could only stutter. Confluence and the collision would force
the two fillings to be identical. Then no free t remains,
giving the empty cover. In particular every full round
has a redex under the hypotheses.
An arbitrary reduction need not have this property. In
(λw.H(t)) Ω with w fresh one can keep firing only Ω,
leaving the outer contraction untouched.

For a condition independent of the walks, count just those
contractions where z occurs twice or more in M, at least
once in an operand, and N passes [the stronger argument
test](backwards-paths.md#1-statement) at a reference bound
above the redex. The repeated call implies this syntactic
test by [earliest use §1](earliest-call.md#1-which-call-must-be-used-twice).
Finitely many such contractions on a schedule absorbing all
finite paths on every tail, or unbounded gaps in full rounds,
would therefore imply a cover.

## 5. More labels need not give independent histories

A tempting way to strengthen the test is to take m distinct
inert inputs with a single common reduct. At finite count this
is possible for every finite m at U, by the closed range
argument and confluence. But distinct old sites on the common
term do not in themselves give distinct lifts of the ordinary
visits. This was the [initial question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8065784748).

For example, one can retain three labels at three different
addresses with the lifts of the first two paths identical,
or make all three lifts differ by constant shifts. Here is
a finite control with a cover. It tests the inference from
separate sites alone.

Take m ≥ 2. Use Pᵢ = Ω (λxₘ₋₁ … x₀.xᵢ) for 0 ≤ i < m. Under one outer
binder a define by decreasing j, with fresh local names,

    Bₘ₋₁(y) = y
    Fⱼ = λf y z. f f (a Pⱼ) (Bⱼ₊₁(y) z)
    Gⱼ = λg. Bⱼ₊₁(a Pⱼ₊₁) (g g)
    Bⱼ(y) = Fⱼ Fⱼ y (Gⱼ Gⱼ).

Start with λa.B₀(a t). At level j < m−1 take one step
at Gⱼ Gⱼ if i ≤ j, or the three front steps at Fⱼ Fⱼ
and its supplies if i > j. Continue in the operator of
the last operand, the new Bⱼ₊₁. With t = Pᵢ, all these
paths give the same result. Indeed the value of y at level j
is `a P_{max(i,j)}`. Both choices leave a Pⱼ at the front
and pass `a P_{max(i,j+1)}` to the next level. The old
label stops at level i. Here the original B₀(a t) itself
is root-active. Its weak head reduction repeats the
three front steps forever. Every intermediate operator
at the outer application can still supply a binder.

Take n ≥ 1 and r ≥ 0. Prefix the whole term by n+r
applications of I. Before the steps above delete dᵢ outer identities and r−dᵢ more
just inside the first n remaining ones. In the common
run to the displayed binder there are 3n ordinary visits.
Their zero-based lifts are j ↦ j+3dᵢ. The display has a
single common origin. For m = 3 and r = 2 compare
(d₀,d₁,d₂) = (0,0,2) and (0,1,2). All three ordinary
lifts in the second case are different, but the third
is twice the second minus the first.

## 6. Finite tests and limits

At the repository root with Python 3.12.5 run

    python3.12 -IB experiments/resolution/prescribed.py
    python3.12 -IB experiments/resolution/common_labels.py

The [rectangle test](../../experiments/resolution/prescribed.py)
moves marks by position, checks full rounds by a separate
structural recursion and lifts the same final machine run
in four ways. It uses both the prescribed and the factored
path, each with two orders inside developments. Controls
check the two identities of §2, deletion and copying of an
inner mark, and the fresh redex in Ω.

* Of 5,000 random trials at depth six with seed 261225,
  1,247 had no step and 1,096 completed, with 5,358 squares,
  4,468 retained visits and 6,304 deletions. There were
  506 extra rounds and 989 runs with multiple stops. For
  853 examples the two orders give different prescribed
  scripts. The remaining 2,657 trials are unknown. Limits
  include 400 nodes, 70 contractions per development, 400
  visits and unsupported runs. The sampled inspections need
  not be loops.
* The [label test](../../experiments/resolution/common_labels.py)
  checks m from three to five and n in 1, 2, 4, 10, 25.
  It uses shifts (0,…,0,1) and (0,1,…,m−1), taking r to
  be the maximum shift. It verifies 30 common targets,
  120 β paths and 3,144 lifted visits. This is a finite
  test of §5, without the no-cover hypothesis.

The [first five Lean inputs and review notes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8067487099)
test the two group bounds and the uniform block argument.
From `formal/` at ccd7ce5, build
`lake build FrontierResearch.Directed.Budget`, then use
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
separately on each input. PASS in Lean 4.33.1 with at most
propext, Classical.choice and Quot.sound. In order, with
SHA-256 values,

* Lifting to earlier and later groups under the visit hypotheses
  `922d759b182d706a3613bd0180a23c81424432861b8c9ec96946ab4364df212a`
* Full rounds on terms, commuting with inert substitution, with
  the independent checks of masks, the open paths and the extrema
  `a2c4421a49caebb90c35bdf874ae5518d50790616140f1b9cb84cb15d1ff448c`
* Four β paths to the same term at m = 3, n = r = 2
  `a270975d66af03aa0607627f536a6742f3e37206a2528a37ffe27c1e8dc2cdc6`
* Selection transfer under the binding and interval hypotheses
  `120bc492057505244a7e020b4f67fa11a9748cb2158d1b3977cce9e3d112952a`
* Root activity of the control body at m ≥ 2
  `a21c6a7b7104170d6b81bbc2d748aeceb88543199ddd32aee7fe5e589fc30617`

A [sixth input and independent review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8067862039)
check §2 on ordered lists of visits, assuming the square
property. This includes the inspection lift, the converse for
surviving common origins, and the finite control with a
deleted common origin. PASS by the same command, with at
most propext and Quot.sound, SHA-256
`10f4918786c51872a6e44b1c5864c1623ab8e3c3fa1a17db990b89c72c5f2d94`.

Independent checks also recovered the label sites on all 120
paths. The existence of the walk, its operational properties
and the thinning remain ordinary arguments.
