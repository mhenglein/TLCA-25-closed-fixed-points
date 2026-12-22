# Where an endlessly advancing counter cannot get its work

22 December 2026. #150. Base 1b5585162bedd8c4adb156266b7997f5691c64f5.
Use the [inspecting counter](checked-index.md) and pure finite beta
reduction throughout. A single pulse can come from an open redex which
admits every index, even at the second pulse. See [pulse origins](pulse-origins.md).
The question here is whether all the remaining work, through arbitrarily
many pulses, can continue to come from reductions confined to bounded
pieces of the current term. Such a restriction would allow those pieces
to compute forever, be copied into arbitrarily many different positions,
and be specialized to arbitrarily large arguments. In particular test
a fixed register that reduces to a context on itself. This is how
[the unrestricted words](history-test.md) were obtained.

For an unrestricted separation one would have to handle general
repeated comparisons and changes of comparison, then provide an actual
filter covering every unwanted fixed class. The following test concerns
the first obstacle. Try to falsify it by inserting a repeated term at
many positions and by feeding a long Scott numeral to an open program.
Test a marking calculation in Lean on temporary input.

## Question and answer

Let C be any finite context with disjoint holes, all filled with copies
of terms from a given finite set E of **closed** terms. There can be any
number of holes and any surrounding binders. Let X denote the result.
Consider a path a from X of at most A parallel rounds to a literal
counter state M(n,w), with arbitrary payload w. Let q vary over arbitrary
finite paths from X working only in the given holes. One can project
q over a by ordinary beta residuals.

**Claim.** If the numbers of head steps in these projections are
unbounded, then

    3n + 1 ≤ max({0} ∪ { height(V★^A) | V ∈ E }).                       (1)

Here a variable has height one, and each other constructor adds one
to the maximum child height. A star is the complete parallel
development, contracting all present redexes inside first. No upper
bound on the size of C or the length of q occurs in (1). The terms
in E need not normalize, and q may use any redexes under binders.
It suffices that a reaches any stop in the indicated block, and
the very same bound holds. In particular one can use a very late
stop, without recharging all the steps of the next inspection.

## Marking after preparation

Start with rank zero. A contraction of rank r, the rank of the binder,
takes the maximum with r+1 on the result root and on every inserted
root. Include the old application rank on the result root, and the old
occurrence rank on each insertion. Keep the others. In particular the
rank of an uncontracted redex is preserved on every residual. A new
redex has strictly higher rank than its creator. Its binder came from
the result root or from an insertion at an operator variable. After
A complete developments the remaining redexes have rank at least A,
and subsequent work never creates one of lower rank. On the other hand
in any path of A parallel rounds the steps have rank below A. For the
last assertion use inside-first order. All initial binder ranks in
round j starting at zero are at most j, and at its end all ranks are
at most j+1.

First do A complete developments **within the original holes only**.
Write p for this path, Y for its endpoint. Commute a over p. In the
resulting rectangle the path out of Y uses only ranks below A. Its
endpoint Z is a reduct of M(n,w). Give every node outside the prepared
holes in Y a mark and leave all the prepared interiors, including their
roots, unmarked. In all subsequent work use this rule.

* A step is marked if its binder is marked or its rank is below A.
* A marked step marks the result root and every inserted root.
  Whether marked or not, retain any old application mark on the result
  root and any old occurrence mark on the corresponding insertion.
  Other marks travel as usual with their nodes.

The **step** mark of a residual is unchanged. For example, a mark
newly acquired at a whole application does not mark its operator.
For disjoint steps the marked square commutes. For a strict overlap,
a body step or an operand step keeps its binder mark and rank in every
surviving copy. For a substitution through another substitution, each
retained root gets the union of the same contributions in either
order. Prefixing a root before a replacement and carrying it to the
replacement root has the same effect as prefixing it there. This is
the usual labelled substitution calculation with the function on the
binder label now taking (r,t) to (r+1, t or r<A). In particular one
may project an unmarked path over an arbitrary other one while
retaining unmarked steps.

Every step from Y to Z is marked. Such a step cannot increase the
maximum number of consecutive unmarked nodes on a downward syntax
path. Indeed, the result root cuts the boundary with the old exterior,
and every inserted root cuts its boundary with the old body.
Each remaining unmarked run is inside a single earlier piece.
Thus the maximum at Z is at most the right side of (1). This is the
reason to prepare first. Merely marking the exterior on X and then
performing a could let unmarked interior substitutions join long
pieces.

## The other arm

Project any q over p. This path starting at Y is still confined to
the prepared holes, so it has only high ranks and no marks. Project
it over the path from Y to Z. It remains unmarked. Its possible head
advances from Z are unbounded under the hypothesis of (1).

For precision, compare p and q over a, as well as a and q over p.
The residual cube gives the same final term up to renaming and
permutation of independent developments. One may use the ordinary
finite development construction here. Starting with two parallel
selections of old redexes their union developed inside first is
obtained by either selection followed by the residuals of the other.
Those residuals are again one parallel selection. For three such
sets both orders also give the same residuals of the third because a
step erases itself, a body step persists, and any operand step follows
exactly its surviving copies by substitution. Equivalently mark every
old redex by its subset of the three colors, develop the union of
any first two colors and read the unused color at that very endpoint.
The identical statement with residuals of all later selections follows
by placing these squares on the faces of the finite grid of rounds.
This suffices even for paths specified one step at a time.

The arm from the original clock to Z has some fixed finite number h
of head steps. If q over a made k head steps, the cofinal arm out of
Z therefore makes at least k-h. Indeed every continuation on either
side has the same total number of head steps to the common term,
by the unique pulse schedule. No count of steps inside the payload
is needed.

## Inspecting a clean path

At every stop in block j, starting with M(j,u), a literal archived
Scott numeral j is present, and an unbounded continuation through the
pulses must inspect that copy or a descendant retaining all its nodes.
Before the second supply to D take the initial numeral, and after
that take the copy set aside while the first one is being scanned.
In the last supplies to B it is placed under a new successor, to be
copied for inspection in the very next block. All work allowed inside
the payload leaves that copy alone. In particular the statement holds
at Z for some j ≥ n.

On the copy inspected, any mark on the path through the successive
outer binders, second binders and body applications of the j successors
forces a marked step. Both binders are consumed. A mark on the body
application survives on S t after supply of S, then on the binder
exposed by contracting S t, which is consumed against L. The tail t
travels as a whole into the next inspection via the two supplies to
L. A mark on the outer binder of zero also forces a marked step.
These are 3j+1 consecutive syntax nodes down one path, with no
condition on the variable head at the left of each body application.
Choose one unmarked continuation long enough to finish the inspection.
All 3j+1 nodes must therefore have been unmarked at Z. This proves (1).

## Intended application

In a repeated comparison, at a cut through the incoming path let
the current term be X, and use the residual exposure a of the
outer clock there. Its parallel length is still bounded by the
original A. Suppose that, no matter how long one waits after this
cut, all subsequent work on X is always performed inside a set of
disjoint closed subterms of size at most s. They can depend on the
cut. The bound from (1) is uniform by finiteness of the possible
terms up to renaming. So if such cuts occur arbitrarily late, and
the work on the exterior clock keeps advancing on repetition, there
is a contradiction. This uses the residual cube for the factorization
at each cut.

In particular suppose the work is iteration of any one
d →* H[d,…,d], d closed, H an arbitrary context, with the next
iteration in the indicated copies only. All future work at each
iteration boundary is inside copies of d. The same holds for finitely
many such registers with arbitrary branching among finitely many
states. Thus **even at unbounded arities and arbitrary substitutions**
this scheme cannot keep advancing the inspecting counter. Positions
of the registers need not be observable. Nothing here prevents a
finite precomputation of arbitrary prescribed length when the sources
are also chosen afresh for it.

The needed stronger statement would give a bound for unrestricted
residuals of the old comparison. In general the work can meet steps
of the exposure itself or move to positions outside any fixed
collection of registers. The argument above does not assume that
these are impossible. It provides no count for the unrestricted
operator.

## Lean check and finite version

Lean 4.33.1 in formal/ at the base named above, lake env lean --stdin
with external Dirty.lean SHA-256
1a8fbfb459e6f18a7904e9b22da23e6aba20073bc725458b86b6541792f85d4f.
Marks.main checks nonincrease of both the longest clean prefix and
the longest clean run under one arbitrary contextual contraction
marking the result and all copies. It uses typed scopes with Option
at every binder and permits marks on variables. It reports propext,
Classical.choice and Quot.sound. It forgets ranks and allows this
marking at any contraction. The labelled commutations, identification
of the inspected path and application to an infinite sequence are
ordinary arguments.

In the contrapositive of (1) there is also a finite bound. The arm
p over a costs at most A parallel rounds, so h ≤ A and the block
j of Z satisfies j ≤ n+A. Completing block j and the next from
Z takes at most 2(8+6(n+A+1)) head steps. Thus if (1) fails the
number of head steps in q over a is less than

    A + 2(8+6(n+A+1)).

This intentionally loose estimate also applies when a ends partway
through block n. The lack of a bound on the register size for a
general current term remains a real restriction.
