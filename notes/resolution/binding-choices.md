# Which infinite trees can one comparison move?

24 December 2026. Base 8d11851fa1b7464c8cce91eb78044d22ea0679d8.
[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8044904647) and
[external tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8045127749).
Ordinary argument. The pruning argument and the test with the first push
of a segment grew out of the parallel research on walks.

## The question and the result

In [the read tree](binding-trees.md), an infinite walk gives a minimal
set G of lookups. The choice need not be unique. The original
question was whether moving the tree could also change the entire
choice G and leave different copies with unrelated targets.

**Update, 26 December.** [The original matching fixes every
minimal choice](fixed-choices.md). Thus §6 applies with exponent one
to every G. The second alternative below and the corresponding tests
in §§7 and 8 are retained to show what the earlier argument allowed.

Use the walk of [binding order §2](binding-order.md#2-one-walk-with-no-fixed-bundles)
under collision at the inert inputs and failure of a root-active cover.
The matching h acts bijectively on the minimal choices. For **each** G
we have the following tests.

* If a positive power of h preserves G, use that power. We can
  require all the branching vertices in all the translated trees
  together to carry the **same** late target, in the sense of finite
  subsets. The single target varies with the stage.
* If h changes G, there must be alternating reads between two
  families of transfers outside the respective read trees. At **every**
  sufficiently late stop of the walk a transfer of G spans that stop.
  Its read depth can be required to exceed any fixed bound. For a
  finite orbit of length greater than one the two tests both apply.
  Then for every m ≥ 1, each stop beyond a cutoff depending on m
  must have at least 2m+1 such transfers of G nested over it.

The transfers spanning a stop need not supply that stop. They save an
argument before it and use that argument afterwards. The restriction
is on one fixed pair of reductions. After the update only the first
case remains. Excluding that configuration for every minimal choice
would give the [power cover](cover-test.md#4-testing-the-free-label)
in this setting. The count after that cover is a separate question.

## 1. Keeping the positions of variables

Write p(a) and l(a) for the push and pop of a binding a, and o(x)
for the binding used at a lookup x. Write S(x,t) when x is the
selected transfer for the occurrence at visit t, as in
[the two-target test](binding-trees.md#1-one-walk-and-two-targets).
For a binding as a target we mean its push. All times are visit
times, before the indicated action.

In the literal substitution calculation keep a unary reference at
each occurrence replaced when a pops. Its child is the saved argument.
At a lookup enter the child. These annotations record the raw machine
steps. They are never contracted as terms. A target on a reference
marks the reference itself, hence traces back to the variable position
at installation. A target just after a lookup marks the entered root,
possibly another reference. Forgetting the annotations gives the usual
inlining, with exactly the old selections for push and stop targets.

Here are two useful facts. At x before t, the mark for t is in the
operator exactly if S(x,t). Otherwise it is in exactly one pending
frame, with a selected lookup y for t. Write x → y at lookup level
when p(o(y)) < x < l(o(y)). This gives the finite recursion

    1[x<t] = S(x,t) + sum over x → y of S(y,t).                  (1)

Only y < t contribute. Every y in the sum is later than x, so one
can solve in decreasing order. The frame read last need not have
been on top at x.

The other fact is a forward rule. Write L(t) for the set of selected
lookups at t. A step other than a lookup leaves the set unchanged.
At a lookup y of a,

    L(y+1) = L(p(a)) ∪ {y} ∪ {x in L(y) with p(o(x)) > l(a)}.     (2)

To see this, give each node its own history. Initially histories are
empty. At installation the reference root keeps the history of the
body variable. The argument keeps its old histories. At entry stamp
the entire entered copy with the lookup, including nodes underneath
references. Immediate children of nonreference nodes have the same
history as their parent up to and including a reference root. Hence
the saved operand root started with L(p(a)). Stamps acquired by the
reference since installation came from copying a containing operand
saved after l(a), and they reached the child as well. Earlier stamps
on the variable are all before l(a). This proves (2). In particular
a lookup x with p(o(x)) < l(a) < x cannot select the reference y.
No value saved that early could already contain that reference.
Formula (2) concerns the **entered root**. It does not assert that
every occurrence inside the operand inherited L(p(a)).

## 2. Inheritance along reads

As before a read a → b at y means o(y) = a with b pending at y.
Write x ↝ b for a positive path of reads to b starting with lookup x.

Suppose S(x,v) with p(b) < v ≤ l(b). Then S(x,b) or x ↝ b.
For x inside the wait the latter holds directly. Otherwise x is
before p(b). If x does not select b, alternate the two marks for v
and p(b) as in the [switch](binding-trees.md#1-one-walk-and-two-targets).
At each selected lookup the other mark must be in a pending argument.
At that argument's selected use the previously separate mark cannot be
in its saved copy. Each step is a read edge, with the first at x.
Times increase. Until reaching p(b) both targets still lie ahead.
Selections for p(b) must be earlier than p(b) and a lookup cannot
equal the push. Thus a selected use for v falls strictly inside b's
wait and gives the last edge.

For a read a → b at y take v immediately after y. By (2) every x
selecting a selects v. Thus S(x,a) implies S(x,b) or x ↝ b.
Iterate along **any** path from a, keeping that first x when a
path has been obtained.

## 3. What is intrinsic to a choice?

Recall the notation of [the minimum argument](binding-trees.md#3-a-minimal-choice).
For an escaping sequence s of pushes, M(s) consists of owners with
unbounded selected uses, U(s) of individual uses selected arbitrarily
late along s, and G(s) is U(s) together with the lookups starting paths
to M(s). Restricting to subsequences preserves minimality when G(s)
is minimal.

Fix a minimal G. As there take a sequence v with G(v) = G,
C = M(v) contained in the owners E of infinitely many lookups in G,
and arbitrarily late paths from each member of C back to C. Put

    R = all read ancestors of C, including C,
    Γ = all x with x ↝ c for some c in C,
    O = G minus Γ.

A lookup belongs to Γ exactly when some R frame is pending.
Its owner then belongs to R. Every member of R starts paths within
R of arbitrarily great length. In particular R can also be recovered
as the owners of Γ. Every lookup selected for an R push belongs to
G, by §2 along a path to C followed by the inheritance argument at
its endpoint in [read trees §2](binding-trees.md#2-which-reads-to-retain).

For **any** escaping sequence w of R pushes we have

    G(w) = G,    M(w) ⊆ E,    {x | x ↝ M(w)} = Γ.               (3)

Indeed U(w) ⊆ G, and an owner in M(w) has infinitely many lookups
in G. A path into E can be finished to C with the same first lookup,
by the finishing argument at v. So G(w) ⊆ G and minimality supplies
equality. Conversely a path to C reaches E and can be finished to
M(w), now using w. Also E ⊆ R since each owner in E has all but at
most one of its lookups in G starting paths to C. Thus the full read
ancestry of M(w) equals R.

These sets are independent of the particular v. For two such choices
giving the same G, both varying sets lie in the same E, so each
first-lookup path to one can be finished to the other.

## 4. Which intervals can be skipped?

Call y in O an outside selection. There is no R frame pending
at y. Every sufficiently late R push f has S(y,f), or else an
escaping sequence of exceptions would contradict (3). In fact
**every** R push f after y has S(y,f). Otherwise by (1) a frame
pending at y has a selected lookup k for f. This k is in G and
its owner is outside R, so k is in O too. Then y and k would
both select the same sufficiently late R pushes, contradicting (1).

For y in O, with a = o(y), **no R pop lies between p(a) and y**.
Suppose one does. From that binding follow a path in R to a binding
popping after y. Take the first edge r → b at z crossing y in pop
order. Then p(a) < l(r) < y. Also p(b) > y since no R frame is
pending at y. Consider the target at the reference z. Its installation
was at l(r). Hence y cannot select it by §1. Some frame pending at y
has selected use k for z. By §2 either k selects b or k ↝ b.
Selection is impossible since y selects b. A path would make the
pending frame an R frame. This proves the assertion.

In particular a is outside R. No R frame can be pending anywhere
from p(a) through y. It would have to pop there or still be pending
at y. There is no R push or Γ lookup there either.

Delete the visits in (p(o(y)), y] for every outside selection y.
Call the retained times K. These intervals are disjoint or nested.
For any finite set of them take one sufficiently late R push and
use [the interval property](binding-order.md#3-infinitely-many-transfers-of-the-same-occurrences)
for its selected transfers. Each owner has at most one outside
selection. Each interval lies in an outermost one since enclosing
pushes are strictly earlier.

* Every R push and pop and every Γ lookup is retained. The immediate
  successor of a Γ lookup is retained too, since that lookup cannot
  be the push launching a deletion.
* A lookup outside Γ is either in O or strictly inside one of the
  deleted intervals. Apply (1) to a later R push. If the lookup is
  selected it belongs to G. Otherwise a pending frame has a selected
  use in G, necessarily in O since the frame is outside R.

Thus the retained walk passes directly from the start of an
outermost interval to its saved operand as a lexical child.
Its only remaining lookups are in Γ, and read R bindings. Keep the
actual order of the other visits. For example, non-R arguments still
on the stack can be retained as unused slots. This deletion describes
a trace. It does not license contracting the indicated applications
in the term.

**All selections for a retained visit belong to G.** Suppose not
and take the latest offending lookup x for that visit t. Apply
(1) at x for a later R push. Since x is outside G, the second
bullet above gives a y in O with p(o(y)) < x < l(o(y)) < y.
Also y < t since x < t and t is retained. The frame for y was
**still pending** at x, so (1) at x for t and S(x,t) exclude S(y,t).
At y some pending frame therefore has a later selected use k for t.
It cannot be in Γ, since its owner is outside R. And k cannot be in O,
since its owner was pending at y and the two outside selections would
conflict on late R pushes. This contradicts the choice of x.

**Correction to [the first draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a0cd8902261cb8ae11fbb0c4167474663cc89a48/notes/resolution/binding-choices.md#4-which-intervals-can-be-skipped).**
That argument used only p(o(y)) < x < y at the crucial step.
Consider (λa.(λb.b) a) T with T the rotation in §9. The b lookup x
stamps the installed reference to a and its child. The subsequent
a lookup y and x both select the first push of T. Here l(o(y))
is before x. The stronger witness above is needed.

Two different minimal choices have only finitely many common R pushes
by (3). They also have **only finitely many common retained visits**.
Otherwise take a sequence of such visits. After every segment cut,
the finite-height suffix argument of [read trees §2](binding-trees.md#2-which-reads-to-retain)
gives a later owner with unbounded selected lookups for the visits.
For raw variable targets retain the unary references when inlining the
cut. Earlier links are finite syntax and entering one descends to its
child. The later lexical tree still has finite height. Infinitely many
selected uses thus put the owner in both E sets and hence both R sets,
a contradiction after a sufficiently late cut.

## 5. The action of the matching

For an escaping sequence s use R(s) and Γ(s) for the read ancestry
and the first-lookup paths of M(s), even before proving minimality.
To move G choose a sequence v of R pushes at the ends of arbitrarily
long read paths, with the length at index i at least i, taking a
further tail as needed. For any fixed integer j all sufficiently
late terms then admit hʲ. Thin so each binding's selections along
each translate eventually disappear, become constant or tend to
infinity. This uses the same diagonal thinning as for the original
tree, now with countably many pairs of an integer and a binding.

Write v′ = h(v), discarding any undefined initial terms. On
corresponding events, membership in U, M, G, Γ and R for v and v′
agrees. Indeed [selection at surviving pushes](binding-trees.md#5-all-translations-at-once)
restricts to surviving bundles. Unbounded selected times of a matched
binding remain unbounded in both directions. Each read path from a
matched source moves in full, with the same first-lookup correspondence.
These arguments also apply to any other sequence of matched pushes.

Put G′ = G(v′), R′ = R(v′) and Γ′ = Γ(v′). The terms of v′ are
in R′ by (3) and matching. Selection for any R′ push gives membership
in G′ by §2 and inheritance at the final M(v′) vertex. Consequently
every member of M(v′) has infinitely many uses in G′. At most one
use per owner can lie in U(v′) by convergence. So every member of
M(v′) starts paths to M(v′) at arbitrarily late times, and every
R′ member has arbitrarily long paths within R′.

**Minimality of G′.** Choose a minimal G* inside G′ and form R*, Γ*
as in §3. Every member of E* has infinitely many uses in G′, hence
starts a path to M(v′). This gives R* ⊆ R′. Choose a sequence w of R*
pushes of increasing read depth admitting the inverse move. Its inverse
sequence lies in R. By (3) for these two sequences, R* and R′ agree
on every inverse-movable binding. Since each member of R′ reaches
such a binding in R′, we have R* = R′ and Γ* = Γ′.

Finally, every x in G′ outside Γ′ selects all sufficiently late terms
of v′ by convergence. It selects **every** later R′ push by the
pending-frame argument of §4. That argument only needs eventual
selection on the common sequence v′ for the two conflicting lookups.
In particular x selects all sufficiently late terms of w, so x is in
G*. This proves G* = G′.

The image is independent of the chosen high-depth sequence. Two
images agree on R at all inverse-movable bindings, which include
arbitrarily late pushes in either R. Apply (3). The proof works
for any fixed hʲ. Composition and the inverse law follow by the
same uniqueness on arbitrarily deep pushes, where all the finitely
many required moves exist. We can therefore write hG for this choice.
On matched visits, membership in R, Γ and O is transported both ways.
No claim of transport of *all* retained visits is needed.

## 6. A power preserving G

Suppose j = hⁿ with n positive preserves G. In each segment
containing an R push take its **first** such push f. For x in Γ,
(1) at f may be restricted to successors y in Γ. Indeed every
selected y belongs to G. A selected outside y with x → y would
delete x, impossible.

For x in Γ admitting j, the restricted successor graph moves in
both directions from x to j(x). All these moves exist by transport
of the pending frames and all their actual uses. A Γ lookup is before
f exactly when it is in an earlier segment. This test is preserved
by j, even if f itself does not move. Solving (1) backwards on
the finite prefixes therefore gives

    S(x,f) = S(j(x),f).

Thin the sequence of first pushes for simultaneous selections as
in §3 of the read tree. By (3) the varying set C lies in E and has
arbitrarily late paths back to C. Selected uses of R owners at these
pushes are in Γ. Thus C is closed under j and its inverse wherever
defined. In [the translated tree construction](binding-trees.md#5-all-translations-at-once)
choose the root at depth at least m n c, where c bounds the lengths
of the two scripts and is at least one. Use the 2m+1 moves jⁱ for
−m ≤ i ≤ m. All branching vertices in **all** the copies are
members of C. Every finite subset of their union therefore carries
one and the same sufficiently late f, with uses tending to infinity.
The targets are pushes. We do not require them to be stops.
Only the branching vertices and their connecting paths are used
here. The extra leaves in B in [the earlier construction](binding-trees.md#4-return-to-the-original-marks)
are justified for G ⊆ G₀, where G₀ comes from the original stops.
One can start with such a minimal G by that construction. We do
not assume this inclusion for an arbitrary translated choice.

## 7. A read between every two different choices

Take distinct minimal choices A and B. Use subscripts on their
sets from §§3–4. Take a < b with a in K_A and b in K_B, sufficiently
late that the retained sets no longer intersect. We show that
**inside this interval** there is a read at y from a B outside
carrier to a pending A outside carrier with selected use z, with

    p(o(y)) < a ≤ p(o(z)) < y < b,       y < l(o(z)) < z.

Take an outside B interval covering a with largest end y. Its end
is before b. Its immediate successor is retained for B. Indeed if
another B interval covers y+1, its start precedes y since it is a
push and y is a lookup. By nesting that interval also covers a,
contradicting maximality.

Now y cannot be in O_A since its interval covers a. Nor can y be in
Γ_A since then y+1 would also be retained for A. At y there must
therefore be a pending frame with an outside A use z by §4 and (1).
Its push is at least a, since a is retained and z > y. This proves
all the inequalities. In particular a < y. The chosen enclosing
interval matters since an inner B use need not have a retained
successor.

More generally if y is in O_B outside both O_A and Γ_A, the same
pending-frame argument gives z in O_A. Then z is outside O_B by
conflict on late B pushes, and outside Γ_B since its owner was pending
at y. This is the starting condition with names exchanged. The
pending frame is unique by (1) on sufficiently late targets.
Continue indefinitely, writing yᵢ for the successive outside uses
and pᵢ, lᵢ for their owners' pushes and pops. Then

    pᵢ₊₁ < yᵢ < lᵢ₊₁ < yᵢ₊₁,           yᵢ < pᵢ₊₂ < yᵢ₊₁.

For the second inequality, a start before yᵢ would mean that
the frame used at yᵢ₊₂ was pending at yᵢ. These two outside
selections of the same choice cannot conflict on a common target.
Equality is impossible for a lookup and a push. From the second
vertex onwards these owners lie outside **both** R sets.

This is an infinite path of actual reads. Its successive intervals
(pᵢ,yᵢ] overlap, covering every later visit. For any fixed m a
sufficiently late tail of it moves by every hʲ for −m ≤ j ≤ m,
by growing path depth. The translates use distinct bindings even
across different path indices, since a row is an antichain for reads
and no ordinary binding is fixed. Each translated tail again covers
all sufficiently late times. It alternates between the corresponding
translated choices.

## 8. Consequences at stops and at moving pushes

If hA = B differs from A, fix m and use the ray from §7. At each
sufficiently late stop some ray interval spans that stop. If it is
a B interval, move it back once to get an A interval. This is
possible for every such stop, since any fixed finite beginning of
the ray spans only finitely many stops. The order about a stop is
preserved in both directions. By choosing the beginning sufficiently
late the A interval has read depth at least m, since moving a path
loses at most c initial edges. Its further translates through any
fixed number of moves span the **same** stop. Thus no moving choice
can retain arbitrarily late stops.

There is also a test inside a segment. Take a sufficiently late R_A
push r admitting h. Its image is an R_B push. The two pushes
are retained for their respective choices, so §7 applies in their
time order. In the open gap there is an outside lookup starting
an infinite alternating path, with its receiving frame pushed
strictly between the two pushes. The receiving push cannot equal
the earlier push since it is an outside carrier of the earlier
choice, whereas that push is in its R.

If hⁿA = A for n positive, still with hA ≠ A, then hⁿB = B too.
Put j = hⁿ and fix m ≥ 1. Beyond a cutoff depending on m, **each**
stop has an A interval as above deep enough to move by jⁱ for
−m ≤ i ≤ m.
These 2m+1 A intervals are distinct by nonfixedness. They all span
that stop, so by §4 they nest.

For the same m, every visit beyond a possibly larger cutoff is
spanned by at least 2m+1 intervals in A and B combined. Indeed move
a sufficiently late tail of the same ray by these powers. Each
copy covers all visits after its own start. Take the latest of
these finitely many starts. The copies are pairwise disjoint as
sets of bindings. At a retained visit of A
all these intervals must be B intervals and hence nested, and
conversely. This latter argument works for any two different choices
preserved by one positive power.

## 9. There can be arbitrarily many choices without the matching

For k ≥ 2 set

    D = λd e₁ … eₖ₋₁. f (e₁ e₂ … eₖ₋₁ (d d)),       A = D D.

Run A with k−1 further arguments, each A. At each permanent application
headed by the free f, select its operand. Number the segments from 0.
The inputs rotate. In segment i the leftmost remaining input runs
and puts its own recursive call last. In the raw execution the
following description follows by induction.

1. Save the k−1 further arguments in reverse order. To get to
   the active input, read e₁ from the preceding segment, e₂ from
   the segment before that and so on through eₘ with
   m = min(i,k−1). Indeed the first k−2 passed arguments are
   references to the next positions, and the last is d d.
   Initially the corresponding arguments are literal A.
2. Push the argument of the active self-application. Call this
   push dᵢ. Its operator is initially D for i < k. Otherwise
   the operator and operand are the d of segment i−k. Follow the
   references dᵢ₋ₖ, dᵢ₋₂ₖ, … to the original D while dᵢ is
   pending. Then pop dᵢ followed by the remaining parameters
   and reach the display.

For each residue r modulo k, take targets dᵢ with i of residue r.
The varying bindings are precisely the d pushes of residue r.
The individual uses selected arbitrarily late are precisely the
e lookups **performed** in segments of residue r. In detail the
history at dᵢ consists of all e lookups in those segments through
i and the d lookups of segment i−k, if present. The history at
the display replaces those d lookups by the ones in i. This follows
by tracing the chain of e transfers to the previous d d, and
the chain of d references to D, or by (2). The further-argument
pushes in segment i+1 have the display's history from segment i.

The only reads with a d binding pending are the d lookups of
that same residue. Thus G comprises exactly the e and d lookups
performed in the indicated residue. These k choices are nonempty
and disjoint. They exhaust the minimal choices, since any escaping
sequence of ordinary pushes has a subsequence of one residue and
one kind, d or further-argument push, with G equal to one of the
listed sets. By monotonicity no smaller one can occur.
This example has only one d push per segment. Any matching
preserving these d positions fixes them. The example is a control
on the choice argument alone. It supplies no uncovered collision.

## 10. Tests and boundary

Run `python3.12 -IB experiments/resolution/binding_choices.py`
from the repository root with assertions enabled. The
[script](../../experiments/resolution/binding_choices.py) checks (1)
against (2) at 7,597 visits and against literal substitution at
2,510 application nodes, including applications leading to displays.
The earlier replay routine also emits a separate show on f after
each of 259 display applications. We check all 7,856 replay events
but omit these duplicate observations from the direct visit count.
On the inheritance test 235,784 selections persist, and 805,794
require a read path, including a direct control. For k from 2 to 8
it tests all 168 ordered pairs of distinct choices in the rotating
examples. It checks 5,082 starts and 15,666 alternating edges with
direct stops, or 5,530 starts and 17,094 edges counting the extra
shows. Counts include repetitions across starts. A separate control
checks both selected lookups in the §4 correction. An independent
review replayed the 7,597 direct visits by tracing addresses and
tested the rotation through 6k segments for k from 2 to 9, 11 and 13.
These are bounded checks.

The [two external Lean inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8045127749)
run separately from formal/ at the stated base with
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`,
Lean 4.33.1. Both report PASS with propext, Classical.choice
and Quot.sound.

* SHA-256 `e6c09a801bcb0fd77c4573da237c86845f0f33908051ece7fbdea32287ea4564`
  checks inheritance with the specified first lookup and exclusion
  of R pops. It assumes local reference rules, extension and
  backward closure of R, eventual selection for the indicated uses
  and unboundedness.
* SHA-256 `6cf3b0471e839179f6533e1c4e8ae810aaff2585eb390733ccd1f043339b7d60`
  checks the between-visits assertion and the infinite continuation
  covering all later cuts. It assumes the interval and local read
  properties in §4 and separation of the retained sets on the
  interval. Its colour structure supplies the local pending-frame
  implication.

The [review extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8045438770)
appended to the first input checks the corrected selection argument
in §4 under the local hypotheses. The combined input has SHA-256
`a55b56b324ec56d558e3ba529fca3109036c4063a2c63a919c60fc4d545e7e14`.
The same command at a0cd890 gives PASS with the same axiom list.

A [second independent review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8045953051)
obtained the same 5,082 starts and 15,666 edges by literal
substitution on the same window. It also checked the corrected
§4 argument and the §6 recurrence at the first push, assuming the
local selection, interval and transport properties. Its external
Lean input has SHA-256
`cded371b0afaa2f4b25425af9abc46998364813cf012f5c127fa220ef3d6eb75`.
The same command at dafecaa gives PASS. The §6 test uses propext
and Quot.sound, the §4 test also uses Classical.choice.

The derivation of the machine rules, the minimal choices, the
action of h, the consequences of that action and the unbounded
rotation calculation use ordinary arguments. The remaining
question is whether a single pair of finite reductions can meet
the §6 test with exponent one for every minimal choice.
