# Which saved arguments must be read after a common cut?

24 December 2026. [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8039029117).
Starting revision b851be7. Ordinary β on finite terms. This is
a proposed necessary condition for finite count.

## Question and route

In the [cover test](cover-test.md) two reductions can end with
different labels in exactly the same places. A label that never
appears in the tree may still be passed from one recursive call to
the next. Can this happen if we must actually open those calls to
see the tree?

The first test is a stored argument used at unboundedly late times.
A count of such uses is insufficient. We compare *which allocations*
are consulted. Projecting the two reductions repeatedly removes
one vertex at a time from a finite chain of matching events. If no
long chain can cross a common cut, the reductions must eventually
avoid **every** successful observation at once. That gives one
power whose input is invisible in its Böhm tree. This stops short
of a finite covering by unsolvable subterms. A further argument is
also needed to count the solutions of covered systems.

## 1. A test on one term

Use ordinary finite observations of a Böhm tree. Display the head
normal form, choose an operand of the head variable, then repeat
there. Stop after any finite number of successful displays.
An infinite search for the next head contributes no new display.
Include the runs stopping earlier. Keep the following unshared
[closure machine](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/pointed-tests.md#1-the-cost-of-an-observation)
trace, distinguishing all visits even to the same syntax node.

* At an application push its operand with the current environment
  and enter the operator. Every push has a distinct identity.
* At a lambda with an argument, pop the argument and bind the
  parameter to that closure with its push identity. Without one,
  bind a fresh neutral. Continue in the body.
* At a variable bound to a closure, record the allocating push and
  enter the closure, restoring its saved environment. A free name
  or a neutral displays the head with its remaining stack. For a
  chosen child enter that operand with its saved environment and
  an empty stack. A stopped display has no further visits.

The initial environment and stack are empty. Inlining closures
gives head reduction and the descent into the specified operand.
Record at each event its kind, the number of displays already made
and the stack height just before it. A **bundle** is a matched
push, the pop which binds it and the chronological list of *all*
lookups of that binding up to the end of the run. The list can be
empty. The signature of a bundle is the list of the recorded
triples at these events, omitting names and identities.

Choose a cut consisting of a single event c. Choose distinct
bundles such that

1. their signatures agree,
2. each pop is before c, each bundle has a lookup strictly after c,
   c itself is outside these bundles, and all have the same number
   of lookups before c,
3. in push order, the times of their first lookups after c are
   strictly increasing **or** strictly decreasing.

Write w(X) for the supremum of the sizes of these lists over cuts
and finite observations of X, with zero permitted. In particular
all the pushes of a list occur between the same two displays
(allow the initial interval), at one stack height. All the indicated
lookups are in a single possibly later interval, at one height.
An arbitrarily late use of one closure does not make w infinite.

Take the [labelled call](cover-test.md#1-three-tests)

    I = λx.x,   D = λd q a v w b.q I,   P(t) = λx.x D Q t (x x),
    U(t) = P(t) P(t),                    Q I →* F

for closed F and closed normal code Q. Use different closed normal
labels a,b, for example the two binary projections.

**Claim.** Suppose U(a) =β U(b) =β V. If w(X) is finite for even
one representative X =β V then, at some m ≥ 1, the Böhm tree of
Fᵐ z does not contain its free input z. The same holds for all
later powers. One can also test w directly on U(t) with t free.

Thus if **every** open power displays its input, finite count
forces w(X) infinite on every such representative. In this case
a single bound at U(t) proves countably many closed fixed classes
by [the closed range argument](nested-guards.md#2-a-source-of-changes-in-each-late-image).
This test is on the one term with no observer around it. Compare
[repeated uses of one binding](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/matched-calls.md),
a different constraint on paths to a free variable in iterates.

**Relation to the stronger tests under finite count.** The point
of the claim is the *single collision* of this bare family and
the chains from one fixed comparison. The conclusion about w
under finite count alone substantially overlaps [Threaded
arguments §1](../threaded-arguments.md#1-precise-test), which uses
further collisions and obtains large nested sets of single-use
bindings. Here is the transfer, using that ordinary theorem.

Take a common reduct of X and U(a), marking remaining calls with
ages j as in §5. Let d bound their ages. Unfold them all n more
times as F applied to the next call. If no successful observation
enters any remaining call, replacing these by F^(d−j) Ω gives
BT(V) = BT(F^(d+n) Ω) by §5. Visibility at every power excludes
this. Take an observation entering one, and keep unfolding
remaining calls until this observation enters none. A round which
encounters a call strictly shortens this finite trace, by §2.
Unfolding at the entered site preserves entry into its replacement
with the exterior unchanged. Thus we can use the earlier theorem
on an activation at level n in the ordinary unrolling, with the
original marked sites as holes. The administrative unrolling visits
just expose F with its next argument. The desired push, pop and
lookup events are those of the corresponding finite realization.

Use the last selected pop in that theorem as cut and discard its
bundle. The other pops have equal heights and their single lookups
have equal heights in reverse order, all within the same interval.
After the lookup of the oldest selected binding, the entered
closure and the stack underneath predate the selected bindings.
No further use is possible. Thus the remaining signatures here
agree. Lift the events to X by §2. This explains the overlap,
without using the earlier theorem to prove the single-collision
claim.

## 2. What one reduction removes

For any finite successful observation a β step removes exactly
the bundles whose pushes visit the contracted application. At each
such visit its immediate pop binds the supplied operand. Every
lookup of that binding now enters the inserted copy directly.
Freshness gives the same bindings on its free names. All other
pushes, pops and lookups correspond in order with the same links,
including a saved argument entered much later. Fresh neutral
introductions, displays and their operand choices also correspond.
This proves the assertion by following the machine on the body and
on each operand entry. Conversely insert the missing push, pop
and lookup visits. For one step the deleted operations cannot
loop on their own. An inserted operand has no free occurrence of
the contracted parameter, and reaching another instance through
the surrounding environment requires a surviving transition.

Heights at surviving events agree, since the deleted pushes
immediately pop. More precisely, the pending stack at a retained
event has the very same push identities. This last assertion and
the deletion rule compose along any finite path. In particular
w cannot increase by reduction. The cut and all events of each
selected bundle lift, with no additional lookups of those bindings.

In a common-source rectangle of β residuals the bottom run retains
exactly the intersection of the retained events on the two arms.
For one step against another, coincident contractions cancel. For
different roots, a visit to either contracted application survives
the other contraction at the corresponding residual copy. For a
root inside a substituted argument this is the copy entered at its
particular lookup. No visit can come from an erased copy. In the
body, substitution preserves the root and the corresponding visit.
Outside the other root there is no change to its visit. Developing
all these residuals therefore removes just the union of the two
deletions.

For a square of finite developments, distinguish selected roots
by marks on their application nodes. A mark records one side or
both. Carry it on each copy under substitution and delete it on
contracting its root. The preceding one-step check preserves, at
each surviving visit, exactly the marks on that visited application.
This includes nested marks inside an operand copied by a different
marked contraction. Under a complete development of one color,
precisely its initially marked visits disappear with their bundles.
After both colors, in either order, precisely the union disappears.
This proves the claim on a square even when some copies are entered
many times or never. Tiling such squares along the paths restricts
each deletion to the events retained by the crossing path, giving
the asserted intersection.

## 3. Repeating the comparison

Choose a common reduct S of X, U(a), U(b). The reductions from
the two calls lift to reductions at the free label t.
Before an opening the normal halves cannot reduce internally.
The initial spine goes through

    P(t) D Q t U(t) → D D Q t (D D) Q t U(t).

The next recursive call stays intact until its own opening. The
other two labels are arguments to be discarded. The first P(t)
above always has D waiting, and even reducing Q I under remaining
unused binders leaves the pending discards intact. The D D in the
unused argument cannot affect them. Exterior steps can copy or
erase protected expressions. Thus labels never act as operators,
and normal labels allow the very same redex addresses to be
replayed with t free. See also the [protection calculation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/changing-arguments.md#L103-L109).
Take a common reduct T(t) of the two lifted endpoints. This gives
two paths from S

    p : S →* T(a),                 q : S →* T(b).

At the free label, no successful observation can enter a label.
It cannot occur as operator, and display of t without arguments
would distinguish the two normal fillings. For this last point
one can simply choose the two projections, or use distinct
Böhm trees of different normal forms. The same applies in every
reduct. The two traces at T are therefore identical outside
untouched labels. In particular w(U(t)) = w(U(a)).

Form a grid starting at S, with p going right and q down.
Complete squares with the ordinary residuals p/q going right
and q/p down. At level n (total distance n) the n+1 terms may
differ, but the outgoing right paths have the same redex addresses,
and likewise the down paths. Neighboring terms are the fillings a
and b in a single reduct of U(t), in a consistent order.

Here are details of that induction. The first pair is T(a), T(b).
Computing a residual at equal addresses gives equal addresses on
all the terms of a level, since the differences are inside inert
normal fillings. The residual calculations on neighboring terms
lift to the common open version. Thus one can use the prescribed
right and down residuals throughout the next level. Each interior
term is determined consistently by its square. Every new adjacent
pair after the first level is obtained by applying the same right
path or the same down path to an earlier adjacent pair. This
proves the induction and identifies all runs on a level in time
order. It does not assert that the two paths out of a single
vertex give the same labelled term.

Fix one observation of S. Match its events surviving p to those
surviving q in chronological order. This is a partial strictly
increasing bijection h between subsets of one finite ordered set.
It preserves event kinds, heights, display counts and complete
bundle links. Displays, fresh introductions and pushes left on
a displayed stack are fixed. In fact at a fixed event the whole
pending stack is fixed position by position. If a matched push
is fixed, its pop and every one of its lookups are fixed, by their
order and the bundle rule. The converse follows from their links.

On the next level the trace can be named by the edges i → h(i).
Its own matching is precisely

    (i → j)   ↦   (j → k).

In fact the first edge survives p/q exactly when j survives p too.
The second survives q/p exactly when j survives q too. The
intersection rule pairs them by j. Thus the fixed events on
successive levels are exactly the original loops. Each nonconstant
component is a finite increasing or decreasing chain, shortened by
one vertex per level. A common deletion at the start is an isolated
vertex, gone at the first projection.

## 4. A single level for all observations

Let w(S) ≤ r. At level r+1, **no nonfixed bundle can straddle
a fixed event**, in any finite successful observation.

First, a push cannot still be pending at a fixed event unless
it is fixed. Otherwise take a pop before the fixed event and a
lookup afterwards. A nonfixed push at this level comes from a
chain of at least r+2 distinct pushes at level zero, even if it is
now an isolated vertex. All those pushes have identical bundle
signatures. The fixed event lifts to a loop. The order of each
corresponding bundle event relative to that loop is preserved by
h, so all these bundles cross the same cut with equal numbers of
earlier lookups. The first lookups after the cut also form a
chain of h. They are distinct because their bindings differ. A
strictly increasing partial bijection carries each of its chains
monotonically, so both orders in §1 are allowed and we have a
list of length at least r+2. This contradicts the bound.

Now take one finite term on level r+1. In a gap between consecutive
fixed events (or before the first), all nonfixed visits are from
whole bundles internal to that gap. The stack at its start consists
of fixed pushes only, since a fixed pop, push, lookup or display
preserves this property across the event. In the gap no such
argument is popped, no old environment binding is consulted, and
no fresh introduction or display occurs. Consequently the gap is
a prefix of weak head evaluation of one syntactic subterm with
empty stack and outer names left free. Start at the current code
pointer, including when a fixed lookup has just entered a closure.

This open weak head run must terminate. Otherwise the same
divergent prefix persists with the actual environment and stack.
It would preclude the successful observation. There are finitely
many syntactic subterms. Let d be the largest visit count to weak
head form among those with a terminating run, using zero if
needed. The gaps thus have length at most d, uniformly in the
selected observation. Every remaining nonconstant chain lies
within one such gap, because an increasing partial bijection
cannot jump across a loop. After d more projections the matching
has only loops and every visit is retained. The final display
itself is fixed, so no trailing gap was omitted.

This is why unboundedly late reads alone do not defeat the proof.
It is also why a separate projection count for each observation
would not suffice.

## 5. From unused calls to a power

At the uniform level take two adjacent terms W(a), W(b) and the
paths which take them to the same next vertex. Neither path removes
any visit in any successful observation. Thus both act entirely
outside the visited positions. To see the last statement, the
first contraction at a visited position would delete that visit.
An unvisited position has no visited descendant, since reaching
a subterm by a saved closure also requires the push which saved it.
Induct over the preceding contractions in unvisited subterms.

Follow the designated successors of U(t) to W(t). None of these
remaining calls can be entered in a successful observation. Entry
into a literal P(t) P(t) immediately visits the initial application,
the operator lambda and the spine in its body, including the push
with bare operand t. At this push the two closed versions have
different normal operands. No contraction off the visited positions
can change either operand or move the push. They could not arrive
at one literal term.

Replace just the remaining designated calls in W(a) by Ω. This
preserves every displayed Böhm node of V, since no such computation
enters them. It cannot create a new display, since entry into Ω
diverges. Choose k at least all successor ages in this finite
history. By the [successor calculation](nested-guards.md#2-a-source-of-changes-in-each-late-image)
putting F^(k−j) Ω at each such call of age j instead gives a term
β-equal to Fᵏ Ω. All the previous displays still persist. Conversely
every display of Fᵏ Ω persists upon replacing Ω by V, and
Fᵏ V =β V. Hence

    BT(Fᵏ Ω) = BT(V).                                                 (1)

Here equality of Böhm trees is used only as a congruence, the
[ordinary theory B](https://www.cs.cornell.edu/Conferences/MFPS30/MFPS30-prelim.pdf#page=255).
It is not used to conclude β equality.

The [two open equations](cover-test.md#3-from-slots-at-v-to-a-uniform-depth)
give M(z,V) =β M(V,z) =β Fᵖ z for p ≥ 1 and fresh z. Put
R(v,w) = M(Fᵏ v,Fᵏ w). By (1) the two trees of R(z,Ω) and
R(Ω,z) are both BT(F^(p+k) z). There can be no v or w at a head
of the open tree of R(v,w). At a first such head one filling gives
a head z while the other diverges on Ω. Up to that position the
computations agree. Without any such head, substituting for v,w
cannot change the tree, since an infinite head search before
reaching either name persists. Thus BT(F^(p+k) z) omits z. The
same substitution argument applies to later powers. This proves
the claim.

## 6. Controls and limits

My first order test was false. In (λx.(λy.f y) x) A either
contraction gives the same term up to renaming. The binding
created first is read last. The two directions of monotonicity
in §4 are independent. The [Lean test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8039996110)
checks the corrected finite chain implication, with the partial
matching and bundle transport as hypotheses. It checks neither
the machine nor β residuals.

Run `python3.12 -I experiments/resolution/persistent_cuts.py`
without optimization. The [control](../../experiments/resolution/persistent_cuts.py)
uses literal lambda terms and allocation identities. It checks
300 pairs of alias deletions, 24 forward comparisons and the two
following examples at n = 1, 2, 4, 8, 16, 32.

* In D D t, D = λd s.f (d d s), the same original binding of d
  is read at every later display depth. The sampled maximum is
  one in each direction. Pushing one more alias between displays
  cannot produce many allocations in a single interval.
* In one finite tree generator take n descents to a successor and
  then choose its side computation. That computation counts down
  the Scott numeral n, passing an alias of its last parameter
  each time before displaying f. The f operand reads the aliases
  newest first. The sampled decreasing widths are 2, 3, 5, 9,
  17, 33. More generally the n+1 bindings of a in the countdown
  are allocated at empty stack before f and each read once at
  empty stack after f. So even this finite program has unbounded
  width. This is not a collision example.

**Even infinite width on every representative is insufficient.**
In the countdown write

    Q₀ = λq n a.n (f a) (λm.q q m a).

In the selected computation denote the n+1 alias pushes by Aᵢ
and the self-argument pushes by Sᵢ, starting at i = 0. Each Aᵢ
is pending across Sᵢ and its pop. Between Sᵢ₊₁ and its pop there
is a lookup of the binding from Sᵢ, at the head q in q q. A
single β step removes only bundles whose pushes and pops are
already consecutive before the step. Thus while Sᵢ is present
with its lookup the step cannot remove Sᵢ₊₁. In L steps every
Sᵢ for i ≥ L survives by induction, with its Aᵢ. The display of
f is fixed. At least n+1−L of the crossing bundles therefore
persist in the projected observation.

Close the example under λg f z, obtaining X₀, and use the constant
operator λu.X₀. It has exactly one fixed class. Every reduct of
X₀ has infinite width by the preceding calculation at arbitrarily
large n, and every representative does by confluence and §2.

The test does not handle an input invisible at all sufficiently
late powers. Even with visibility, a large list is only a
necessary pattern. Can arbitrarily long lists in a single
program really be carried by one pair of finite reductions, with
all their lookup links preserved through the projections?
