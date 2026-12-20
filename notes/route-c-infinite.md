# Two histories and arbitrary path lengths

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7892801422) · [Problem](../research/problem.md) · 20 December 2026

**One computable array suffices at every length if one endpoint is
a tagged fixed point.** Choose the direction of each column freely.
Use that column any finite number of times in that direction, at any
levels. In a finite fixed set we can isolate the tagged point from
every other member. This strengthens [Independent inputs](route-c-arrays.md)
on lengths and reuse, at the cost of the endpoint hypothesis.

**Attribution update.** [Universal §20](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/21a3509302577dc1b384559b953d516376cfcd5f/notes/universal-dec20.md#20-two-histories-suffice-to-protect-the-whole-theory)
already gives the two ordered tests and disjoint groups of histories
for a pair. The minimal-theory step below keeps one source pair
while varying the target over the finite list.
For two columns the argument reduces [Joint seeds §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/joint-seeds.md#3-both-directions-and-three-tests)
from three tests to two. **Each test may itself use an arbitrary
finite path.** The two paths need only agree on their endpoints.
One test cannot suffice. This is an ordinary proof in pure λβ,
conditional on the cited clean wait and directed separation results.

## Two ordered tests

Work on closed β-classes. Fix a ≠ b. Write Kₜ for the steps

    C(a,b) → C(t,t)                  (any closed binary program C).

These are exactly the reflexive application-compatible closure of
a → t and b → t. Use projections and constants, then apply programs
pointwise. Stars denote finite paths including length zero. Put

    P(p,q) = (Kₚ ∪ converse(K_q))*.

It is a compatible preorder. One can change two arguments in sequence.
Assume there exists w with **no a K_w* b**. We show there are p,q
with **no a P(p,q) b**, even allowing arbitrary intermediate terms.

* If some c has c K_w* a and c K_w* b, take p = w and q = c.
  A backward step C(c,c) → C(a,b) belongs to K_w* by compatibility.
  Hence P(w,c) is just K_w*.
* Otherwise use two fresh waits p,q. Search for an x with
  x K_q* a and x Kₚ* b at the original texts. On success reply
  w at both. Race against a β proof of p = q with different normal
  numeral replies on that event. Use a fixed first-event rule.
  Neither event can win. The first would exhibit the excluded common
  predecessor, and the second would equate distinct normal forms.
  Hence these are distinct permanent clean waits.

  If a P(p,q) b, exchange a forward step followed by a backward step
  at their join C(p,p) = D(q,q). The [disjoint lift, Joint seeds (3)](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/joint-seeds.md#1-two-kinds-of-marked-terms)
  gives L(X,Y,q,q) = C(X,Y) and L(p,p,U,V) = D(U,V).
  The new middle L(a,b,a,b) has a K_q step to the left end and a Kₚ
  step to the right. This removes one inversion. The same two waits
  work at every exchange since their occurrences in program constants
  need no marks. Sorting gives the very x sought by the search.

The case split is a single mathematical choice, independent of
path length. It never asks a wait to decide nonexistence. In contrast
P(p,p) always connects a to b by a → p ← b, and Kₚ* already has
both arrows into p. Thus a theory containing a single test always
identifies a,b.

## A finite set and one array

Let F be closed and S a finite list of at least two different fixed
classes. Include in S the point b of [Joint seeds §§1–2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7e7aa3f536dc89cdd675aa71f4b598682ece16d1/notes/joint-seeds.md#2-a-pin-excluding-every-directed-path).
It is the self-application seed there with normal code for F. This
inclusion is automatic for an exhaustive list. For each other a in S
that result supplies the required w. No exchange hypothesis is needed.

Choose a making Θ(a,b) minimal by inclusion among these choices,
where Θ is the least application-compatible equivalence identifying
its two arguments. For this a put

    T = intersection of P(p,q) over all closed p,q.

This is a theory. It is symmetric since reversing interchanges p,q.
It lies in Θ(a,b) by taking p = q = a, and is proper by the two tests.
Thus b is alone among S in its T-class. Otherwise Θ(s,b) = Θ(b,s)
would lie in T, contradicting minimality at b. The direction matters.
An exclusion from a to b at p,q excludes b to a at q,p.
For each s ≠ b
in S fix **one ordered pair** pₛ,qₛ with no b P(pₛ,qₛ) s. Only this
finite table is needed. The K input pair is always a,b even when
the path target is s. There is no claim that T is enumerable.

Construct closed h(i,j) computably in the column i and level j, with

    h(i,j) = F h(i,j+1).

For any disjoint sets I,J of columns let R_I be the preorder generated
by K at all entries of I, and similarly R_J. Then

    b (R_I ∪ converse(R_J))* s,   s in S     implies    s = b.        (1)

Use the [history search](route-c-schedules.md#simultaneous-fixed-set-test)
with the finite table. At stage n check bounded certificates for a
violation with levels and column numbers at most n, increasing all
bounds without limit. Each certificate gives a finite annotated walk
from b to a listed s ≠ b. Check that no column occurs with both signs.
No enumeration of infinite subsets is involved. Use numerical
self-reference for the texts. On a miss each column returns F of its
next text without evaluating it. At the first hit at stage n return
pₛ in the forward columns, qₛ in the backward columns and a elsewhere.
The computation at level j can simulate stages through j, using the
first hit if one occurred and its prescribed value thereafter.

An entry used at j ≤ n is now F to power n−j on its prescribed value.
As F fixes a,b, precomposing both arguments of its program by that
power gives the same step at the prescribed value, in either direction.
The certificate therefore gives b P(pₛ,qₛ) s, impossible. Hence there
is no hit and the array has the stated history law. This proves (1).
No lifting at a history entry is required.

## Consequence for the full count

Take just two columns. Generate a theory from all equations x = y
for which x reaches y along the first column and also along the second.
The programs, intermediate terms, levels and lengths can all differ.
This theory lies in the preorder in (1) with the first column forward
and second backward. Indeed each generating edge and its reverse lie
there, as do their images under contexts and all concatenations.
So b remains separate from **every** other listed fixed point.
For infinitely many columns one may instead use any family of
equations each passing on infinitely many individual columns. A
finite proof can assign a fresh passing column to each occurrence.

For finite exhaustive S, even a walk as in (1) whose ends eventually
reach b and another fixed answer is impossible. Postcompose by the
larger hitting power, changing the step outputs only. The same fixed
inputs a,b remain in every step. A positive period alone does not suffice.
To rule out finite exhaustion it would suffice to force such a walk
for every permitted a and array. We have no such construction, and
do not claim separation between two other members of S.

### Disjoint sets containing complete histories

For each set I of columns take the common upper bounds

    U_I = {x | a R_I x and b R_I x}.

Every entry in those columns belongs to U_I. For c.e. I this set
is c.e. uniformly by enumerating finite proofs. **U_I and U_J meet
exactly when I and J meet.** A shared column suffices. For disjoint
sets a shared x gives b R_I x and a R_J x, violating (1).
No U_I meets S. For an answer other than b use (1) with the other
set empty. For b itself use the reverse of the path from a.

Each U_I is closed under every finite-arity program C taking both
values a,b somewhere on the cube of a,b inputs. Indeed use the two
witnessing corners and move each coordinate to the requested member
of U_I by compatibility. In particular F preserves each U_I. Hence
even after closing each column under all these operations, different
columns have disjoint forward orbits. For finite exhaustive S this
gives infinitely many disjoint c.e. sets containing complete histories,
each missing even eventual arrival at a fixed point. Producing an
actual fixed point in any one of them would suffice.
The [pure β control](route-c-orbits.md) shows why this needs an
argument using more than the two chosen endpoints and separation.

[Finite controls](../experiments/route-c/infinite.py) test the
exchange implication on all 4,096 pairs of reflexive relations on
three points. Of these 2,995 pass exchange. In 381 pairs the sorted
description fails without it. Five four-point preorders test the
common predecessor case using every monotone unary map. Four disjoint
two-cycles above a,b show why the order and history laws alone cannot
force a fixed point there. These checks do not verify the λβ inputs.
