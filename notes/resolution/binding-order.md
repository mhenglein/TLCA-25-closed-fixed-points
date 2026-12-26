# Which bindings carry the same later occurrence?

24 December 2026. Starting point 37f2000. Reviewed ordinary arguments
with [scoped checks below](#checks-and-remaining-question). [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8040832814)
and [test at an inert input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8041457220).
Only finite terms and ordinary beta reduction are used. Infinite
walks below are sequences of separate finite observations.

**Update, 26 December 2026.** The [walk theorem](nonfixed-walk.md) rules out the walk in §2 by counting paths on groups of actual uses. See the [collision argument](root-cover.md#2-from-a-collision-to-two-projections) for arbitrary unequal zeros.

## Question and route

Take any expression H(t), possibly with other free names, and put

    K₀ = λa b.a,    K₁ = λa b.b,    P = Ω K₀,    Q = Ω K₁.

Here Ω = (λx.x x)(λx.x x). Assume H(P) =β H(Q). Say H(t)
is covered if in **one reduct** each free t lies inside a
root-active subterm. Absence of t suffices. Root activity means
that no reduct displays a variable, a lambda or an application
whose operator cannot reduce to a lambda. See the [third
test](cover-test.md#1-three-tests).

What must happen if this covering fails? The
[earlier comparison](persistent-cuts.md) used successful Böhm
observations. They can miss every use of a label. Here one can
inspect some applications early, and one infinite walk suffices.
Find a **single sequence of later occurrences** on that walk.
Arbitrarily many bindings created between two stops must carry
the very same later occurrence, in reverse order when read.
They must also move together in one comparison, with all the
dependencies below preserved. A recursive countdown can already
arrange the first property. Its controller prevents the second.

For TLCA 25 use H(t) = U(t) from the cover test. Finite count
implies H(P) =β H(Q) and the additional collision at normal
labels needed there. Excluding the pattern below then gives a
finite root-active covering of some open power by the [transfer
from the free label](cover-test.md#4-testing-the-free-label).
One would still have to count all the solutions of the
[resulting systems](consuming-binders.md). We do not exclude the
pattern in general.

## 1. Dependencies in one comparison

Use the [unshared machine](persistent-cuts.md#1-a-test-on-one-term).
Each visit to an application pushes its operand and environment
and proceeds to the operator. A lambda with a pending argument
pops it and binds the parameter. A lookup of that binding enters
the stored closure with the current stack. A **bundle** is the
push, its matching pop and all the lookups of this allocation,
including those in later segments. Heights count pending arguments
just before a visit. Choices ending a segment are specified in §2.

Given two reductions p and q of one term, suppose the projected
visits agree in kind, segment, height and binding links. Match in
time order the visits surviving p to those surviving q. Write h
for the resulting increasing partial bijection. A loop maps an
event to itself. For the walks used here, the following properties
hold by [bundle deletion](persistent-cuts.md#2-what-one-reduction-removes).

* One contraction removes exactly the bundles at the contracted
  application, with push and pop consecutive before that step.
  Every remaining visit keeps the same stack of actual pushes,
  and every remaining lookup has the same source.
* Consequently h transports whole bundles, in particular matching
  corresponding lookups by ordinal. At corresponding events it
  matches the pending pushes slot by slot. A push is a loop iff
  its pop is a loop. A loop push has only loop lookups and a loop
  lookup requires a loop push.

Write **a → b** for an event of bundle a strictly between the
push and pop of bundle b. This includes a lookup of a binding
created much earlier. The pop of a is strictly earlier than the
pop of b, by the stack discipline for an inner push and by the
prior binding for a lookup. Write a <ₑ b for a nonempty path.

**Transport.** If a → b and h(a) exists then h(b) exists and
h(a) → h(b). The same holds for the inverse. In fact b cannot
disappear in either reduction until a disappeared at an earlier
step. The intervening event would still separate its push and
pop. For surviving bundles the strict interleaving is preserved
and reflected. Thus moving a transports its whole forward graph,
including every path with its length. This holds for any finite
number of moves that a can make. In a reduction of length l the
last vertex on a path of l edges cannot disappear.

Call a whole nonconstant chain of pushes a row, **including both
ends**, and allow a single isolated vertex. Every row is finite
since it lies in one finite segment. For a <ₑ b in rows indexed
0 through l and 0 through r respectively, suppose a has index i
and b index j, in the direction of h. Transport back i times and
forward l−i times to get

    i ≤ j,            l−i ≤ r−j.

The source row therefore enters the other as consecutive members
starting at j−i. In particular **one row is an antichain** for
<ₑ. The inequalities in a common row force i = j, impossible by
strict pop order. A loop can only lead to loops. The [external
Lean test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8040974074)
checks path transport and the inequalities given the one-edge
properties. It does not formalize the machine.

There is also a useful test on sets. Let B be a nonempty finite
set closed under h and its inverse wherever defined. If each
member is reachable, allowing equality, from some bundle surviving
p, then h is defined throughout B. Its restriction is an increasing
permutation and fixes B pointwise. One may use different surviving
sources for different members. The inverse test uses q.

## 2. One walk with no fixed bundles

**Claim.** If H(P) =β H(Q) and H(t) is uncovered, start at
**any** common reduct S of the two fillings. There are two fixed
finite paths from S and an infinite walk as follows. Every stop
is a loop. Every ordinary bundle is nonfixed. At each successive
level of the residual grid the walk still has all its stops, and
each row has lost one member, vanishing when exhausted.

**Stops.** Each segment starts with empty stack in the current
code with its environment. Inlining the latter means substituting
the saved closures recursively, using only older environments.
At empty stack follow a bound lookup. A free or neutral variable,
a lambda or a permanent application is a display. For the last
case, the inlined operator has no abstraction reduct. Otherwise
run the machine. With a nonempty stack, continue normally until
its bottom argument is consumed. The operator that was entered
with this argument can supply a lambda, so this takes finite
time by weak head factorization. Only use segments on which the
first display exists. This condition is semantic.

One may open a displayed lambda with a fresh neutral or select
either child of a displayed permanent application. In addition
one may interrupt at an earlier application at empty stack,
**in place of** making its push, and select either child. This
inspection is allowed below only at a push matched to itself in
the provisional run to the display. Each continuing stop keeps
the child's environment. Each ordinary push before a stop has
a pop.

**The comparison.** Lift the paths from H(P), H(Q) to S to paths
from H(t), with endpoints E(t), G(t). There is no contraction
across a filling since neither filling can supply a binder, and
the only internal steps are literal Ω stutters. Join E and G
at L(t). This supplies p and q from S to L(P) and L(Q). Complete
the ordinary grid of residuals from p and q as in [the repeated
comparison](persistent-cuts.md#3-repeating-the-comparison).
At each level neighboring terms are P and Q fillings of a common
open reduct. The redex addresses agree, including after copying
a filling. Its only internal redex remains a stutter. A
projection binder inside a filling cannot be supplied with an
argument there. Keep stutters in the actual closed schedules.
Even a step with literally the same result consumes the marked
redex. Omit it only when lifting the schedule to the open term
with the free name.

Here are the trace details for the modified stops.

* Projection to the first display deletes the contracted bundles.
  A retained closure, including a stored operand, has a reduct
  of its former inlining. At a retained application the test on
  the operator is beta invariant. A deleted push was at a redex,
  never a permanent display. The first display therefore
  corresponds. Neighboring fillings give identical traces outside
  a deliberate descent into a filling. P and Q themselves have
  the same permanent outer application. Inside the projection
  the only difference after opening two binders is the name of
  a neutral. No binding lookup differs.
* At a retained empty-stack push both child closures still
  correspond separately. For a single contraction the application
  is in the body with substitution carried out, in the particular
  operand copy reached at a lookup, or outside. The same check
  works for a displayed child. Hence the projection continues
  after the same choice, including lookups of earlier bindings.
  Conversely a retained inspection lifts by keeping all earlier
  deleted visits. At a loop the two *source* prefixes end at
  the very same application.
* On a square of developments a visit survives at the bottom
  exactly when it survives both outgoing sides. This is the
  [marked application argument](persistent-cuts.md#2-what-one-reduction-removes)
  applied first to the uncut run. A loop push therefore has one
  common image around the square. Truncate there, make the
  identical choice and continue the argument on the extended
  trace. A match before such a stop cannot cross it. New lookups
  still correspond by source and ordinal.
* Thus at the next level visits are the edges i → h(i) of the
  previous matching. The new matching takes (i → j) to (j → k),
  precisely when both edges exist. Indeed the bottom visit is
  their common survivor j. In particular every loop lifts to a
  loop, and every nonconstant row loses one member. All these
  assertions on infinite walks concern consistent finite prefixes.

**Choosing the walk.** Maintain an inlined source closure C and
an uncovered open focus R(t) at the common projected pointer,
with C →* R(P) and C →* R(Q). Initially these are S and L(t).
In particular R(P) =β R(Q). Uncoveredness persists under
reduction. The focus is not root-active or it would cover itself.
Nor can it reduce to t, since P and Q are distinct with only
stuttering reductions. Thus R has a finite first-display
calculation. It cannot require entering a filling.
At a head t with operands a permanent application already stops
the run. In the zero test, filling t with P or Q cannot create
a lambda that was unavailable before, by lifting away stutters.
The two projected calculations therefore agree with the open
one up to the stop.

Since C reduces to a filling with a display, C also has a
display. First project the entire provisional segment to that
display. Then truncate at the earliest empty-stack loop push if
there is one. Otherwise use the display. A variable display is
impossible by uncoveredness and the preceding exclusion of t.
At a lambda its body is
uncovered. At either sort of application at least one child is
uncovered, since two covering reductions combine without firing
the application. Choose such a child on both sides. At a lambda
work at the new neutral. Its two inlined fillings are beta equal
since both are reducts of the same selected source closure.
This supplies the next R and the next segment. No effective
selector is required.

This procedure continues forever. No earlier push in a segment
is a loop. A loop at positive height would require its bottom
pending push to be a loop already at height zero. No pop or
lookup can be a loop without an earlier loop push. This proves
the claim, including after projection. This construction uses
the early inspection and infinite walk argument from the
independent guard review recorded here.

## 3. Infinitely many transfers of the same occurrences

Mark the root node **at a stop**, including the application itself
at an early inspection. For a bundle a say that it carries the
mark if this occurrence came from its saved operand through the
substitution at the pop. Use the actual lookup u that entered
this copy. These are the [selected transfers](../threaded-arguments.md#2-the-selected-lookup).
A later replacement at a variable does not inherit the marks of
that variable. For example, in (λx.x (f f)) (λd.d) the lookup
of x supplies the identity, but the selected transfer to the
stop at f f uses d alone.

For clarity, one can trace the occurrence backwards through
the computation with environments inlined. Through a pop, an
inserted occurrence returns to the argument with its address
there, recording the variable copy. A body occurrence outside
the insertions stays in the body. Through a push an occurrence
in the new stack entry returns to the operand branch. Through
a choice it returns to the chosen child. Following a reference
in the saved value goes to an older environment. This gives
the following two facts.

1. For a single target, the intervals from a carrying push to
   its selected lookup are disjoint or nested. While an
   occurrence is stored in the argument no other part of the
   computation can use that copy. Any intervening transfer
   enclosing its reference before entry must enter that newer
   value first in order to follow the older reference. In
   particular if the next carrying push precedes the earlier
   selected lookup, the earlier pop precedes that push and
   the later selected lookup comes first.
2. On contracting a redex, the list of carrying bundles and
   their selected lookups for a surviving target restricts
   precisely to the surviving bundles. For a single step,
   inlining the contracted parameter removes its own
   references on the path to the node. Equivalently keep a stack of references
   on that path while running backwards. At a lookup with the
   mark in the operator add its binding and use. At its pop
   follow the matching reference back into its argument and
   jump to its push. Filtering the stack omits a deleted lookup
   and a deleted pop skips only its adjacent push. At a retained
   pop the decision to make that jump and its endpoints therefore
   agree. In an inserted copy
   every surviving older reference goes back into the same
   saved operand at the corresponding lookup. In the body
   the references of the other parameters are unchanged.
   When tracing through a choice, its branch in the retained
   lambda or application is the same. This is the backwards
   transfer argument linked above, with an inspection using
   one literal child of the retained push just as at a
   permanent application. It needs no identification of the
   numerical addresses of variable copies across a reduction.

Here is the stronger necessary condition. On the walk of §2
there is one subsequence of stops tending to infinity and a
set B of bundles with all the following properties.

* For any finite subset of B and sufficiently late stops of
  the subsequence, **all** its members carry that very stop.
  Their selected lookup times tend to infinity. Thus the
  transfers are nested in push order and read in reverse.
* B is a union of whole rows of unbounded sizes. In a row
  the selected lookups for each sufficiently late such stop
  are in one segment at one positive height, with the same
  ordinal in the respective lookup lists. Every slot on
  their pending stacks supplies consecutive members of a
  row of at least the same length.
* All the restrictions of §1 hold at once. For example, in any
  segment with B pushes, at least one of them must be deleted
  by p and at least one by q. Each of these deletions
  requires deletion of every predecessor on the same side.
  These predecessors need not belong to B.

**Proof.** Enumerate the allocations. For each, thin the sequence
of targets to have one of three behaviors. The allocation
eventually does not carry the target, its selected lookup is
eventually a single constant event, or it carries the target
eventually with selected lookup tending to infinity. This is
possible by taking an infinite fibre if one exists, counting
absence as a value, otherwise dropping finite initial ranges.
Take a diagonal subsequence. Use the third case for B.
The first assertion follows from nesting, since for each
finite set the selected lookups eventually follow all its pops.

By fact 2, the same classification applies to every surviving
allocation in every finite projection. A time tending to infinity
still tends to infinity since segments are finite and all stops
persist. The two projections of a target used to define h agree
in their carrying lists. Indeed they are the same calculation at
the same addresses in the two fillings before entering a label.
Consequently h matches the selected lookups and B is a union of
whole rows. The same holds at every level.

To see why rows cannot be bounded, use **one finite term on
any level**. Form the tree of visits, separately from the graph
in §1. After an operator descent, a binder, or a child choice,
attach the next visit to the visit just made. After a lookup,
attach the next visit to the allocating push as an operand
child. Every edge goes to an immediate syntactic subterm and
every noninitial visit has just one earlier parent. Hence this
tree has bounded height. Keep the ancestry of the selected
targets. There are infinitely many distinct targets. Some
vertex has infinitely many children leading to them, so it
is a push with infinitely many different operand entries.
Each of these entries carries a corresponding target through
that very lookup. In fact along a lexical child path the
descendant syntax was present in the entered operand. A
subsequent substitution that supplied different syntax
would have jumped to its supplying push in this tree.

This gives an allocation in the third case on this level.
At level k it comes from a row in B of size at least k+1,
by §2. As k was arbitrary this proves unboundedness. The tree implication
is one way. For example in (λa.(λb.b) a) (f f) both a and b
transfer the permanent application. Its lexical path through
the saved operand of the first push alone already reaches it.

Finally a binding used infinitely often cannot be looked up at
height zero. Its saved environment predates the push. Without
another saved argument on the stack, access to the binding
would be lost forever. At corresponding positive-height lookups
each stack slot is transported by h, with no loop allowed.
Hence its pushes are distinct and consecutive in match order.
At that height their push-to-pop intervals are disjoint, so
in particular the stack empties between successive selected
lookups in the row. The deletion test now follows from §1.

## 4. Compare a birth with a later stop

There is another constraint. Mark the **push node** of any f in
B just before that push. For a sufficiently late chosen stop z,
compare the two markings on the prefix strictly before f. If
a lookup x of g is selected for just one mark, then some d in B
satisfies

    g <ₑ d,        x < pop(d) < push(f).

In particular, between the preceding B pop and this next B push,
the selected lookups for the two marks agree exactly. For the
first B push use the entire earlier prefix. This compares actual
lookup visits, even when the same binding is used many times.
The statement holds at each finite projection.

Here is the alternating argument from the guard review, in both
directions. Take z late enough for all allocations before f to
have settled in the three cases, with every varying selection
after f. Take the selected lookup of f later also than every
eventually constant selection of these earlier allocations.

At x the mark using that lookup is in the operator. The other
mark must be in a pending argument d₁, since a lookup with the
mark in the operator is selected. Thus g → d₁. Its pop precedes
f. At f neither mark can still be in a pending argument, since
one is the push itself and the other is in its operand.

If the selected use of d₁ precedes f, then at that use the
opposite mark must in turn be in a pending d₂. Otherwise d₁
would carry both marks, impossible since the first one was in
the operator at x **during** its wait. Hence d₁ → d₂. Repeat,
interchanging roles. The selected uses increase strictly. They
cannot equal the push f. The f mark's selected uses must all
precede f, so this process ends with a d carrying z whose
selected use is after f. Its pop is before f. The two transfers
of d and f to z are then nested, so that d's use is later than
f's use. Our choice of z puts d in B. This proves the assertion.

For instance if a single g carries arbitrarily late B births
through arbitrarily late lookups, it reaches arbitrarily late
members of B by positive paths. For each such birth take a
different, sufficiently late stop as necessary. If g is itself
in B, the intermediate member must be in a different row from g
by §1.

## 5. What can already be built

The following controls separate the conditions. Use the ordinary
display f with one operand and keep selecting it. In §§1-4 this
uses the permanent application as stop. Here the letter f is a
free variable, unrelated to the push f in §4. One can close all
examples by abstracting over it. Number segments from zero.

### Actual comparisons of any prescribed finite size

Start with n+1 nested bindings. Write a binding of b to M before
N as (λb.N) M.

    b₀ = λk.f k,            bᵢ₊₁ = λy.bᵢ y,
    T = λd.bₙ (d d),        body = T T.

For n positive, remove the first binding and reduce the application
in the value for b₁. Alternatively remove the last binding and
reduce the resulting application in each copy of T. Both give
the same term for n−1 up to bound names. These are beta steps,
with no eta rule. The row b₀,…,bₙ shifts by one. Every display
uses all these bindings in reverse order to supply that literal f.
The first deletion removes the k bundle at each display while
the second removes the first y bundle there. Increasing n here
changes the program. The self-argument of T is untouched.

### Independent bindings used forever

Take

    D = λd s a.s (d d a),      L = D D,
    Z = λz x.f (x (L (z z))), V = Z Z (Z Z).

L X Y →* X (L Y). At segment t ≥ 2 there are t−1 fresh d
allocations at height two. Each is read once at height three
in **every** later segment. The order alternates. For a variant
with new calls at both ends take Z = λz x.f (L x (L (z z))).
There are 2t−1 such allocations at t ≥ 1.

Indeed, with A = Z Z, evaluating (Lᵐ A) (Lʳ A) first transfers
the m outer calls to the argument in reverse order. A exposes
f and the next operand has the m+r calls on the left and one
new call on the right, with one additional new call on the
left in the variant. Each transferred call uses d d in place
of D D. In the next segment the operator d consults the entire
earlier sequence for **this call alone**, and saves the other
d for the following segment. So each group has the stated
read pattern. Between a d push and its pop there is
either no event, for a literal D D, or only lookups of earlier
incarnations of d. Every immediate predecessor therefore has its
pop in a strictly earlier segment. Since pop times increase along
paths, no other d of this segment can reach it.

**Repair.** The [first version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a06f0feab43aee150fc3150b8f9140412536dc61/notes/resolution/binding-order.md#L430-L432)
appealed just to disjoint waits and no reads of the two bindings
in their birth segment. An indirect path can survive both tests.
For example, with I = λw.w, use

    (λa c d.c (f f) a d) I (λb u v.f (u b)) I.

The waits for a and b are disjoint at height two. Their only
reads follow the first stop. But a → c → b since c is pending
at the push of a and the lookup of c occurs during b's wait.
The argument in §1 and the two earlier applications in §§3-4
use the full path relation throughout.

None of these d values supplies the actual f. The f occurrences
come from Z. The z bindings form two alternating sequences
in which each supplies the next through z z. Each z is read
infinitely often and is the only such binding at height one in
its segment, since s is read only once. Hence all sufficiently
late z bindings must survive both finite paths and be fixed on
this walk. It cannot be the walk of §2.

### Even one nested family carrying all later displays

Use Scott numbers 0 = λv w.v and S = λc v w.w c. Put

    R = λr n m a.
          m (a (r r (S n) (S n) a))
            (λl.r r n l (λy.a y)),
    X = R R 0 0 (λk.f k).

Stage n starts with m = n. Each positive step replaces m by its
predecessor and stores a fresh function λy.a y. At zero, a is
called on the continuation for stage n+1, passing on the whole
accumulated value. Each call of λy.a y puts the supplied operand
through to the preceding a. The original function displays f.
Its operand reaches the next stage on following the saved
references. This proves the description by induction.

The n+1 new a bindings in segment n have height zero. They are
read exactly once each at height one, newest first, in this and
every later segment. They all carry the displayed occurrence of
f, including in combination with the bindings of earlier stages.
Within a stage they use distinct pending arguments. A function
λy.a y first pops its incoming argument, then pushes the variable
y for the next call. The a bindings of this stage form an
antichain. Their pushes are at height zero, so neither a push
nor its pop can be inside another wait. No lookup of one occurs
before the last of them has popped.

But the pushes at height three are precisely the self-arguments
in r r. The countdown and the Scott number constructors require
at most height two for a push, as do the other calls. Each
self-argument supplies the next via the operator r. Thus at
sufficiently late stages **all** pushes at height three survive
both finite reductions and match in order. Their entire pending
stacks, including these a pushes, are fixed. Even this persistent
nested family therefore fails the moving comparison.

### Checks and remaining question

Run `python3.12 -I experiments/resolution/binding_order.py`.
The [script](../../experiments/resolution/binding_order.py)
compares the unshared environment machine with literal
substitution marking the nodes of the whole value on each read.
It checks the three runs through segment 9 and both projections
in 48 finite comparisons, including the carrying lists. It records
the free f after a final push. Its incoming marks here are those
of the literal application at the permanent stop.

All 1,431 unequal earlier selections in the stage run against
stop 9 were selected only for the birth. Here is a control for
the other direction identified during review. Use

    W = λk.f k,   J = λi.a (i i),   T = λb.(λa.J J) b,
    (λg.g T) (λv.v W)

with J written inside the binder for a. The first read of g
carries the stop but not the push binding a. The latter is
carried by a read of v. The path from g to the binding of b
passes through v. There is no direct edge. The self-application
again uses a and b at every later stop. The script checks the
different selections,
the indirect path and the earlier counterexample.

Two [independent Lean tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8042314384)
check the lifting and first display, and the argument of §4
under its machine hypotheses. Independent finite replays checked
9,848 development squares, 72 repeated grids and 37,050 pairs of
marked targets. These are checks on parts of the argument.

Only the arguments above extend these particular examples to all
sizes. The program cannot decide unboundedness or check arbitrary
infinite residual grids.

The open issue is whether one finite program with **one** pair
of reductions can maintain the infinite nested family with no
fixed controller. In §4 a change of carriers requires another B
pop on a dependency path. A component that shares its earlier
selections with the late stops, or a fresh controller outside B,
is not ruled out.
