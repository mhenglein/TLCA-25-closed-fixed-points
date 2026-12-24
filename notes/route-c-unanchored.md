# A closed injection outside all productive choices

[Correction and scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7927495825) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/unanchored.py)

The [rotating targets](route-c-wheels.md) cannot give a finite example
with the advertised separation. I missed [A139](fixed-traces.md).
Every literal end equals S, while B₁ is Curry's choice. If B₁ differs
from S then [Result.ofOpen](../formal/FrontierResearch/FixedTraces/Result.lean)
already implies infinitely many fixed classes.

Here is a stronger ordinary argument. It gives **one closed injection
of all closed β-classes** outside every productive choice at the
original operator, and a computable bound for the challenge against
any proposed admission rule. It adds no links and works even with
infinitely many grants. The price test itself survives.

## The general claim

Use a literal [C021](../research/claims/C021.md) classifier C = λx.L(x).
Call a class listed if it contains a literal end. Suppose for one
specified end M we have

    Z(v) = R R v,    R = λr t.C(r r t),    Z(v) =β M for every closed v.   (1)

Let Y be any closed fixed point combinator, requiring Y g = g(Y g)
only for closed g. Let B = Y C. Choose any computably enumerable
set T of closed terms including all ends, understood up to β.
Uniformly in these data there is a closed H with C(H q) = H q
for every closed q. There are exactly two alternatives.

* If B belongs to T, every H q equals B.
* Otherwise H q = H r iff q = r. All H q miss T and all p[C/f]
  for productive p(f), including every fixed point combinator at C.

Here and below equality means β. Productive means exposing arbitrarily
many successive unary f heads, continuing inside the argument each
time. The tail may change. The two inert tests in
[A139 §6](fixed-traces.md#6-from-closed-choices-to-the-theorem)
give productivity of Y f.

## Put an open tag in the extra position

Use the [shell K](fixed-traces.md#2-two-positions-inside-one-output)
at the chosen index and side. L(x) reduces to K(x,M).
For a closed U and closed label q set

    D_q = λx.K(x,Z(U q x)),             H q = Y D_q.

Every D_q agrees with C on closed inputs by (1). Hence H q is fixed
by C for every U. Let U search in parallel for a proof B = t or
Y D_q = t with q closed and t in T. On either hit return λq x.I.
At a proposed index e build Uₑ as a head loop. At step n compute a
bounded test of the first n enumeration steps, texts and proofs,
taking the next step on failure. The test uses program e to name
the text of U. Take e printing exactly the text of Uₑ by numerical
program recursion. Printing syntax never executes the loop. Each
test now finishes, and divergence gives no binder reduct by head
standardization.

If U returns then D_q = C even under its binder, since Z(I) = M.
Thus every H q equals B and either hit implies B belongs to T.
Conversely B in T guarantees the first search succeeds unless the
other wins earlier. In the rest of the proof B is outside T. Hence
U has no binder reduct and every H q misses T.

## Two different labels separate even different programs

Call an open term grounded if it is β-equal to some closed term,
equivalently if it has a closed reduct. For open a put v = U q a.
Every reduct retains the two arguments up to reduction, since U can
never supply a binder. Thus v is grounded exactly when a is.
[Tag.zPayload](../formal/FrontierResearch/FixedTraces/Tag.lean)
and [Positions.keep](../formal/FrontierResearch/FixedTraces/Positions.lean)
give the same equivalence for Z(v).

Suppose Z(v) = Z(w), with w = U r b and Z(v) ungrounded.
Then **q = r**. Indeed take a smallest common reduct. By exact weak
head factorization, before the first binder the last operand on each
side reduces from v or Z(v), respectively w or Z(w). The latter
possibility comes from C(Z(v)) or C(Z(w)). A mixed comparison fails
since the tag has no binder reduct and the Z call has one. Matching
the recursive calls gives a smaller join. Matching the tags gives
q = r by splitting the two applications. At a binder the paths start
from L(Z(v)) and L(Z(w)). Selecting Z(v) gives a smaller join with
Z(w) or a closed end, both impossible. Here and below the size is the
number of nodes of the endpoint **before** any closing substitution.

Fix any unlisted C-fixed X. It has a binder reduct. The kernel implies
C y = X only for y = X, so each D_q has the same property on closed
inputs. For q ≠ r I claim no two productive p,p′ can satisfy

    p[D_q/f] = X = p′[D_r/f].                                       (2)

Use [Descent.separate](../formal/FrontierResearch/FixedTraces/Descent.lean#L151).
Its remaining hypothesis Split concerns open a,b admitting possibly
different closing substitutions to X. Suppose we have a join of

    K(a,Z(U q a))       and       K(b,Z(U r b)).

Each selected left slot has a smaller join with b, Z(U r b) or a
literal end. This is [Select.look](../formal/FrontierResearch/FixedTraces/Select.lean)
with the predicate consisting of those alternatives. On the left
use Positions.mark. On the right each slot satisfies the predicate,
so the innermost stage and its one child satisfy All by Tail.cons
and Tail.nil, and Select.join adds each enclosing level.

* Select a. Closing it to X rules out an end and the second slot
  by (1), since the same substitution closes b to some term.
  Thus a,b have a strictly smaller join.
* Select Z(U q a). It cannot meet b by closing b to X.
  If a is ungrounded it cannot meet an end either. Meeting the
  other Z call would give q = r by the tag argument.

Thus a is grounded and so is b by their join. Both equal X by specializing their
closed reducts. They therefore have binder reducts while still open.
This gives Split with the **original** smaller join, proving (2).
For D_q against C the same argument just omits the second right slot,
using [Positions.toL](../formal/FrontierResearch/FixedTraces/Positions.lean).
It excludes any productive program at C sharing an unlisted fixed
value with a productive program at D_q.

Now each H q is unlisted and Y f is productive. Apply (2) to two
equal H values, then the comparison against C to each value separately.
Congruence gives the reverse direction of injectivity. This proves
both claims without a finiteness assumption.

## The original controller always has infinite count

Apply this with T just the literal ends in the
[rotating](route-c-wheels.md), [two-family](route-c-kits.md) or
[price](route-c-prices.md) construction. Here C is their F. The
first mandatory family supplies (1) at the zero index. Indeed
contracting under the two binders of R gives the literal half V,
so Z(v) = W(v) = S for all closed v. Ordinary realization and the
fixedness certificates make every end equal to S independently of
any time bound. No price bound was used.

Take Y to be Curry's fixed point combinator. Then B = B₁ by contracting
under the binders. Every Bₙ is an open choice specialized at C,
using λx₁ … xₙ.f(x₁ … xₙ x₁) applied to itself with n arguments.
Thus if B₁ differs from S the entire image of H misses **every**
rotating target. If B₁ = S it is constant S.

For any effective exhaustive order of finite written certificates,
compute an index n for the fixedness of H I. Search terminates by
the unconditional closed agreement above. For prices, include the
finite comparison on the installed interpreter spelling, padding as
required. Computing the text uses only the installed syntax. Even if
the certificate search is run inside the controller, each physical
address uses bounded simulation. In particular (1) follows from
mandatory addresses independently of the search.

* If the targets stay distinct, processing cannot finish through n.
  Every completed classification puts its term among the targets,
  including grants by realization. Fairness leaves a permanent wait
  at or before n, so the first outstanding term misses every target.
* If targets collide, the stop rule leaves finitely many grants.
  At least one was made by the no-grant separation proof. At the
  last grant the disputed term equals S and there is no later grant.

In the first case H gives the injection. In the second the finite
grant result of the corresponding construction gives it. In particular
the full price controller has bounded prices for **every** admission
rule. For the [promise](route-c-promise.md#information-given-to-the-recognizer)
install the proposed recognizer by program recursion and cap processing
at n as in [the order argument](route-c-priority.md#a-finite-bound-on-the-erroneous-run).
This still has the two cases above. The first is a false silence in A
and the second a false acceptance in B. Thus n bounds the erroneous
query for this capped controller, even with full earlier evidence.
It need not bound the time of a grant or the last query in an uncapped
collision run.

## Scope

[The script](../experiments/route-c/unanchored.py) checks literal
expansions at five depths on both sides, the inert and erasing
arguments, the pending cases and finite proof orders. The new
injection is an ordinary proof using existing Lean statements.

Freeze this admission route for rotating targets. A single listed
class plus a distinct **choice** cannot work here. An arbitrary fixed
point need not come with a productive presentation. Nor does the proof
separate two listed classes. These are genuine remaining restrictions
for [TLCA 25](../research/problem.md).
