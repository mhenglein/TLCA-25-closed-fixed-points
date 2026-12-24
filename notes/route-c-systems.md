# One packed operator and unrelated tests of its rows

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7896205029) · [Problem](../research/problem.md) · [Tests](../experiments/route-c/systems.py)
· Ordinary proof relative to [the normal application embedding](route-c-algebra.md).

Fix any one of those embeddings E of a numbered binary algebra with
enumerable equality and computable product. Write A for its image.
Consider any finite nonempty system of closed λ-programs

    xᵢ = Gᵢ(x₁,…,xₙ).

**Test.** For each i there exists some tuple in Aⁿ on which Gᵢ
returns a member of A. Inputs can differ between tests. There need
not be a solution in Aⁿ.

**Conclusion.** Either there is exactly one solution in all closed
β-classes, or a closed program sends arbitrary closed inputs injectively
into solutions outside Aⁿ. Given successful tests with their names,
one can decide which case holds and produce the indicated solution
or program. Even if no witnesses are given, search in parallel
over names and finite β proofs terminates on the promise.

The assertion is about a **single** operator on Church
tuples. On an arbitrary argument take its n projections and return
the tuple of all rows. Every fixed point is a tuple up to β and
projection distinguishes tuples. There is no use of tuple η.

In particular a finite nontrivial example given by any such system
must have **one row missing A on every internal input**, for each E.
This includes simultaneous systems used to describe a putative
example by application inside [the restricted sets](route-c-redirects.md).
The result uses no fixed-count hypothesis, list of all answers or
uniform solution assignment on an input parameter.

## Recover the finite syntax at the separate tests

We recall the parts of [open recovery](route-c-algebra.md#recovering-an-open-expression)
used here. A state p is a finished list forest under its binder.
Its payloads are numeral tags A(m) or product tags C(p′,U), containing
a first state p′ and a second field U. These tags are rigid pairs
of different kinds. The T operation and singleton label J satisfy

    E(i) = T(d(i)),    d(i) = J(A(i)),
    T(p) →* λa.T(J(C(p,a))).

Use the same **literal** normal generators throughout. A clean display
is a variable, an abstraction over a clean display or T(p) with clean
displays in all its second fields, recursively. Extend the grammar
by calls vⱼ U₁…Uₖ with extended displays as operands, including k = 0.
The names vⱼ are free and reserved for input coordinates. Other
variables appear only bare. In particular the grammar does not permit
an application of an arbitrary display to an operand.

At the test for row i, put distinct marks on its n inputs, even if
their values coincide. Join the answer to its internal representative
and continue to a clean display. Then Gᵢ(v) reduces to an extended
display. To see that the one-input proof applies, each surviving mark
carries its own coordinate j and a list of saved operands with all
input names restored. A copy has the same j. An exterior contraction
acts by substitution on every saved operand. When a marked operator
supplies a binder it absorbs the application and appends the operand.
Its contents remain a reduct of the corresponding E applied to the
filled saved operands. The [argument-reading lemma](route-c-algebra.md#reading-every-supplied-argument)
puts every such mark at a subdisplay and every supplied operand at
a proper subdisplay. Recurse on their target sizes, restoring their
own marks. An erased copy imposes no condition. This is independent
of the other rows. Equivalently search for an open reduction to this
grammar, which terminates by recovery.

Strip the initial lambdas. A bare ordinary variable head is impossible
since it would leave a bound head at the test, whereas E exposes
arbitrarily many leading binders. Thus each row ends at T of a state
or a call. All substitution below uses fresh binders.

**Weaker output requirement.** The same proof works if each test
output merely equals some closed clean display λa⃗.T(p) for the same
generators. The [cofinal display argument](route-c-algebra.md#reading-every-supplied-argument)
applies under the initial lambdas as well. Infinite order still
excludes a bound head. For example λa.E(i) qualifies although it
ignores a. It is outside A since applying any E(j) to I leaves A,
as proved next. This example is allowed as an output only.

## Remove the head calls first

If the body starts with vⱼ, draw the single arrow i → j. For a cycle
of these arrows assign every coordinate on it the same

    Z(t) = N N t,        N = λu b x.u u b.

We have Z(t) = λx.Z(t), so every row on that cycle holds whatever
the other operands are. Solve the rest with simultaneous fixed points
using t as a parameter. Different input classes give different Z's.
At a least join for distinct inputs, an application still compares
the final operands, and an abstraction gives a smaller join in its
body by head factorization. Also Z(t) is never E(j). Otherwise
Z(t) I = Z(t) would be internal, while E(j) I cannot be internal.
Indeed T(p) I = T(J(C(p,I))). Against d(k) the product tag must
match a printed product by [the score test](route-c-redirects.md#what-a-closed-program-can-return-in-this-embedding),
requiring I internal, impossible by binder depth.

Otherwise process the rows from targets to sources of these arrows.
In a head call replace **only its head** by its already processed
right side. The result has the same solutions. One implication
substitutes the old equations. For the other use the target equation
first, by induction along the acyclic arrows. This does not require
acyclicity of occurrences inside the operands.

Each processed row can be written openly as λa⃗.T(p). Before
supplying k operands, expand T as many times as necessary to give
at least k initial binders. Consume those binders. Substitution for
ordinary variables preserves the extended grammar, since each use is
bare and it inserts a whole display. Newly bound names in the
expansion are chosen away from all operands. No cancellation of the
supplied arguments or preservation of their original number is assumed.

## Find the remaining recursion

Whenever a processed row contains no coordinate call, its value
is forced. Remove the row and install its closed display everywhere,
treating nested calls from the inside out. As before expand and
consume binders at each installed call. This restores the grammar,
including in operand positions. Recheck the remaining dependencies
after substitution, even if an operand was lost. Reinsert the
forced coordinate to go back from any solution of the smaller
system. This takes at most n rounds of elimination.

If no rows remain the answer is unique even among all closed
solutions. Otherwise every remaining row has at least one call to
a remaining coordinate. Number them from 1 through m. Let K be the
maximum operand count at any call, **including nested calls**.
Expand the final T in every remaining row to ensure its number of
leading binders exceeds K. This changes no call. Write these
expressions as Lᵢ(v) = λa₁…aᵣ.T(pᵢ) with r depending on i.

## One family for this very operator

Use the Church selectors sᵢ of m arguments and Ω = (λx.x x)(λx.x x).
Define

    Bᵢ(r) = λb.Lᵢ(v)[r r sⱼ b / vⱼ for all j],
    R = λr i.i (B₁(r)) … (Bₘ(r)),
    Yᵢ(t) = R R sᵢ (Ω t).

First consume the selector, **then** the tag operand. In 3+m head
steps Yᵢ(t) reaches Lᵢ(Y(t)), with no work on any of the inserted
calls. Reattaching the forced coordinates gives actual solutions of
the original packed operator.

We check separation, since a solution family can be constant on
β-classes. Use [the three comparison facts](route-c-algebra.md#a-normal-implementation)
for the same normal generators. For distinct closed t,u make a left
grammar from clean displays by adjoining calls Yᵢ(t) D₁…Dₖ with
k ≤ K and left operands. On the right use u. A left state or
display with at least one designated call is red. Allow free ordinary
variables and the clean literal print descriptions on both sides.
All terms receiving a designation use their stated grammar, with
no marking inside the arbitrary parameter t or u.

Suppose a red display meets any right display at a common reduct,
or likewise two states with the left red. Minimize the number of
syntax nodes of such a join, over all rows and all such comparisons.

* In states give red C payloads on the left weight one, all right
  payloads and prints weight zero. A left payload without a call
  can be read on the right too. A red product matching a right
  product at a smaller join gives a smaller conflict in a field
  by stripping the rigid pairs. Different tags do not meet.
  Thus the [forest score comparison](route-c-algebra.md#a-normal-implementation)
  applies with all inserted pairs of weight zero, contradicting
  positive total on the left.
* At an abstraction join of displays, compare the bodies with the
  binder opened at the same fresh variable. For T open one block,
  retaining the old state in the new product. For a call take its
  3+m+k head steps first by [head factorization](../research/claims/C019.md).
  These steps expose a literal binder since r > K. Every reached
  left row contains a call even after substituting the k operands.
  The old calls are explicit parts of the row and cannot be removed
  by substituting for ordinary variables in the grammar. The inserted
  operands are displays and introduce no larger arity. Thus in every
  case we have a smaller conflict. A bare ordinary variable cannot
  meet a red display.
* At an application join two T expressions give a smaller state join
  by strict cancellation. A call of arity zero must retain a reduct
  of Ω t or Ω u as last argument. Indeed taking that argument would
  immediately expose a binder. These two operands cannot meet by
  cancellation at Ω. Neither can meet a state or an operand display,
  which is a variable or reaches a binder. Two calls of positive
  arity retain their last operands for the same reason. Their
  operators give a smaller conflict.
* For a positive-arity call against T(p) the pending operators
  would equate a call with one fewer operand to the generator prefix
  w* D*. This is impossible. The former unfolds to λa⃗.T(q) with at
  least one binder and q a state. Supply as many fresh variables as
  these binders. At the prefix the first variable z becomes the
  argument of T and each later one wraps it by p ↦ J(C(p,x)).
  Cancel T. No state equals z. At a wrapping, a score of one on
  the class of that C and zero elsewhere forces a matching C in
  the state, since the fresh x excludes prints. Its first field
  would be a state equal to the previous argument, impossible
  inductively. This part of the prefix test requires no claim that
  an earlier installed function kept every supplied operand.

This exhausts possible joins. Taking the right display clean also
excludes internal values of each Yᵢ(t), by choosing any different u.
Taking the two corresponding calls proves injectivity on closed
β-classes. All constructions use finite syntax and ordinary β.

## Checks and limits

The [finite controls](../experiments/route-c/systems.py) test the
selector before the tag with two reducers and check heads separately
from guarded dependencies. Their graph control has no erasing
operations. In the proof, checking the graph again after installation
avoids relying on this restriction. A draft control captured the
tag under the forest binder. Fresh names repair it. Taking the tag
before dispatch really can leave a tag-free application at arity zero.

Merely exposing arbitrarily many binders at the test inputs does
not justify recovery of all operands. For example λx.E(i) loses
its entire first argument. This refutes that proof step only.
The earlier [necessary list condition](route-c-branches.md) already
restricts actual fixed points. Here the tests can be unrelated
nonfixed tuples, and the construction gives an injection or uniqueness.
I do not know how to supply these tests for a presentation of an
arbitrary finite candidate while preserving its full count.

Run `python3.12 -B -W error experiments/route-c/systems.py`.
