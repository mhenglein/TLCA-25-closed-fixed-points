# Two families acting on tuples

23 December 2026. [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149)
and [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).
Base c4a6e0a. Use beta alone including on divergent terms.

## Target and first test

Can [the comparison of right factors](common-factors.md) handle
more than one field, and can it handle an ordinary product without
requiring open associativity in all its arguments? On a tuple one
field might always be available unchanged from both readings.
A comparison using only that field gives no restriction on the
other ones. Try separating two test states, tracking precisely
which fields can distinguish them. Check the first difficult case
where no distinguishing fields intersect but every variable is
still marked on each side.

A positive test should exclude two idempotents in a commutative
image under composition on finite tuples, and different units and
absorbers for products with the association law open only at the
middle slot. Check the comparison of the two covers in Lean and
try to falsify the conclusion on lambda-valued outputs and on
products with only a closed law. These latter hypotheses matter
to the [full problem](../../research/problem.md).

## 1. Statement

Use a finite tuple of fresh variables X, and two finite lists of
expressions Pᵢ(X), Qⱼ(X) given by closed programs with one closed
parameter i or j. The list lengths may differ. All quantification
over the parameters includes divergent inputs. Use two substitutions
α,β for X into terms over some finite list of names. Say an
expression separates them if the resulting terms are beta-inequivalent,
and a list separates them if some coordinate does.

Suppose

* every coordinate of Pᵢ and Qⱼ is a zero at free X for at least
  one value of its own parameter, possibly different for each
  coordinate,
* some i makes Pᵢ fail to separate α,β and some j makes Qⱼ fail
  to separate them.

Then there are two closed zeros i,j such that **no common
observation of Pᵢ and Qⱼ separates α,β**. By a common observation
we mean one expression E(X) with

    E(X) = L(Pᵢ(X)) = M(Qⱼ(X))                                          (1)

for some closed contexts L,M, acting on the lists. These are beta
equations at free X. More strongly the two zeros can exclude **any
specified finite set of pairs** α,β at once, as long as each
individual pair satisfies the second bullet. The collapsing
parameters can differ between pairs. In particular there need be
no constant program among the actions.

The result includes fields common to every output, fields
independent of the state and fields that never separate either
endpoint of interest. It uses no width, depth or reduction budget.
Here zero always means unable to reduce to a binder.

## 2. Two covers

Start with two fixed lists P,Q of zeros on X. A term is covered
by P if it is built from disjoint marked reducts of coordinates
of P, applications, abstractions and locally bound variables.
In particular, no X occurs outside marks. When entering a binder
lift the coordinates without capturing their free names. A mark
need not contain X. Any reduct of a covered term is covered, as in
[Common factors §2](common-factors.md#2-right-factors-of-an-open-expression).
A context applied to the list is covered, using substitution for
the slots.

Suppose (1) holds. For any one pair α,β at least one of the
following is true.

1. E does not separate the pair.
2. Some coordinate of P separating the pair has a reduct covered
   by Q.
3. Some coordinate of Q separating the pair has a reduct covered
   by P.

Indeed take a common reduct with both coverings. Start at its
root. Whenever either reading marks the whole current subtree,
use that coordinate. It has a reduct covered by the opposite
list. In detaching it no surrounding bound variables occur free
in the marked subtree. One may substitute I for all of them,
which leaves that subtree and the opposite marks unaffected.
If neither of the last two alternatives holds, the chosen
coordinate takes equal values at α,β and we stop in that subtree.
If neither reading marks the root, descend over its constructors.
A lone variable outside both sets of marks is locally bound.
Consequently the whole common reduct takes equal values at the
two substitutions. The choice at one subtree makes no demand on
the order of nesting in the other subtrees.

If a coordinate has a reduct covered by Q then it agrees under
**every** pair of substitutions on which the entire Q list agrees.
This follows by rebuilding the covered term. Moreover the condition
that such a reduct exists is computably enumerable by the finite
paths, positions and coordinate indices. It is not necessary to
test whether any coordinate is a zero in this search. For use as
a beta-invariant predicate on arbitrary inputs one may instead
search for a context L with the coordinate beta-equal at X to
L(Q). A cover gives that witness by abstracting the marked slots.
The same consequence for substitutions follows by congruence.

## 3. Choosing the two parameters

For each of the finitely many test pairs fix in advance the
indices of the P coordinates that separate the pair at **some**
closed parameter, and do the same for Q. This is a choice of
finite sets, with no assertion of an algorithm to determine them.

Use two simultaneous waiting programs as in
[Common factors §3](common-factors.md#3-from-arbitrary-right-factors-to-an-image).
At their own texts i,j search for any of the following.

* For one pair and one of its specified P indices, a context
  expressing that Pᵢ coordinate through Qⱼ at X.
* The converse with a specified Q index.

On a hit send the parameter on the single-coordinate side to
a value making that coordinate separate the pair. Send the other
one to the parameter collapsing the whole list for that pair.
These are finitely many preselected closed terms. This contradicts
the certificate, so no search succeeds. The waits are zeros.
Extra safeguards can ensure they are distinct, or avoid any
specified finite list of closed classes, by making an equality
report cause incompatible replies. For avoidance of a finite
list choose in advance a different normal numeral for each reply.

At these waits all the coordinates are zeros. Indeed a binder at
the open parameter would persist after filling in the test value
from the first bullet of §1, and filling an inert parameter cannot
produce a binder across the boundary. The last two alternatives
of §2 are now impossible for any common observation and any pair
on the list. This proves §1. The proof also gives countably many
distinct simultaneous waits, excluding the two kinds of
factorizations at all pairs of distinct indices in a common list.
Use the joint search with the two relevant indices replying as
above, and enumerate equality tests for all pairs.

There is an important extra freedom in this proof. For any
computably listed tests of the form

    E(i,j)[α] = E(i,j)[β]                                                (2)

one may also forbid all of them at the chosen pair of waits, if
each comes with two prescribed parameter values where its
equality is false. Here E is an expression in the parameters and
X. Search for proofs of (2) along with the other forbidden events
and on a hit use the prescribed answers. This uses the same
self-reference and the proofs are again preserved by conversion.
In particular, suppose one such E is a common observation at all
closed i,j. At the two waits §1 forces the very equality which
the extra search excludes. Therefore a uniformly given common
observation for all closed parameters cannot separate the tested
pair **even once**.

## 4. Two-sided actions

**A product with just one open operand.** Let p be a closed
binary program with a two-sided identity e and an absorber z on
a subset D of closed classes containing them. Assume there is a
closed surjection r onto D, for example a retraction. Suppose
one product of members of D has no abstraction reduct. If e and
z are distinct, then even the following law is impossible:

    p(x,p(b,y)) = p(p(x,b),y)          for x,y in D, b free.             (3)

Take the two actions

    Pᵢ(b) = p(r i,b),                   Qⱼ(b) = p(b,r j).

Each has a zero instance at a free input by testing its other
operand at the specified product. Use e,z as the two substitutions.
Either action collapses them at the absorber. By (3) the
left side at x = r i and y = r j is a uniform common observation.
It separates e,z when both parameters map to e. This contradicts
§3. No associativity is needed outside the indicated instances,
nor any equation for r at a free input.

More explicitly, even with no (3) we can choose countably many
parameters tₖ such that for every k ≠ l, (3) fails at
x = r tₖ, y = r tₗ. Both sides still separate e and z there.
Include the extra test for each side, prescribing a preimage of
e at both indices. We may also insist that the r tₖ are distinct
by reacting to equality with preimages of e and z. When p is
associative on closed D, the two open expressions agree at every
closed b in D. If p has already retracted all inputs and is
associative on all closed inputs, they agree at every closed b.
The extra conclusion in §1 is about **all** common observations
at free b, which cannot even separate these two closed values.

**Commuting actions on tuples.** The proof for a product applies
verbatim if D consists of finite tuples, with a closed program
per coordinate and product composition by substitution of tuples.
Test the pair of substitutions e,z and choose an output at which
they differ. The first hypothesis of §1 is met if, for every
coordinate, some product has that coordinate a zero. The test
products for distinct coordinates need not agree. In particular
one element with all coordinates zeros suffices, using the
identity.

More generally let a family of actions on n variables be specified
by n closed programs with one closed parameter i. Suppose its
image is a commutative monoid under substitution, with identity e
and a distinct idempotent h. Suppose also that for each output
coordinate some action gives a zero on the n free variables. Use
this same family on both sides of §1 and take as substitutions
**the open tuples e(X),h(X)**. The action h collapses them.
The composite at i,j is a common observation by commutativity.
Choose any coordinate at which e(X),h(X) differ. Taking e at both
parameters makes that composite separate the chosen substitutions,
again impossible. This excludes every second idempotent, with
no finiteness hypothesis, no retraction and no absorber. The
substitutions here really use free variables. Openly different
programs need not differ at a closed input.

For example, one can represent transformation of a tuple by a
single function on Church tuples. This argument applies on
reading the fields when the composition law on the actual fields
holds before filling in the state variables, the identity and h
remain distinct there, and the zero hypotheses hold on those
fields. A binder at the output of the Church constructor causes
no problem in that situation. An arbitrary operation carrying a
tuple at closed inputs need not meet these requirements.

## 5. Limits and checks

Here is a control for the binder hypothesis in §§1 and 3. Use
ordinary composition of unary terms, Pᵢ(x) = λv.i (x v) and
Qⱼ(x) = λv.x (j v). The two actions commute at free x. Use
I = λa.a and K I = λa.I as the two substitutions. P at K I
collapses the pair. So does Q at K I because both terms give I
at I. Taking both parameters I, the actual composite distinguishes
the two substitutions. Both lists have a single field that
always starts with a binder.

The argument using (3) does not establish an association law at
free b from the corresponding closed law. For only a closed law,
the proof of §2 on a closed waiting input can encounter a copy
of that input made inside a program. Such a copy need not be
marked by the other history. Hence the opposite cover need no
longer account for all occurrences of the intended variable.
The earlier conclusions for the
[closed law with a finite width bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/dce106aa6728b43870783176c4d4f3ebb250bf59/notes/closed-associativity.md)
used a different comparison. For a finite count it remains to
treat the case where two closed expression families agree at
every closed input yet lack any common observation at a free
input separating two specific states, and operators with no
product representation.

For the comparison at base c4a6e0a, Lean 4.33.1 from formal/,
lake env lean --stdin with external input Crossing.lean,
SHA-256 427f83f67299effe4511ea223de7316cff36670fa549093a9b4096ec1f071afc.
Crossing.compare checks §2 by contrapositive. Settled P Q says
every P coordinate having a reduct covered by Q agrees on the
given substitutions. Settled in both orders forces the equality
of the observed values at those substitutions. Crossing.loss
checks transmission of equality through one cover. Both report
propext and Quot.sound. The theorem permits arbitrary index types
and arbitrary sets of variables. Finiteness of the list of
coordinates is used in §3. The wait construction and applications
are ordinary arguments, without independent review.
