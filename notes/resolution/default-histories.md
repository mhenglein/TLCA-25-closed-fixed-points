# What a waiting program can supply

23 December 2026. #149. Starting draft bd0303e. Pure beta.
This checks the consultation on producing a further solution from
two given solutions. Its divergence-tolerant test asks for a unary
term fixed at all divergent arguments, with two distinct fixed
answers on Booleans. Is that weaker than a nonconstant family
taking *all* closed inputs to fixed points? Can the many independent
defaults from a conditional program be forced into true fixed
points by imposing all the equations of a computable action?

## Route and first tests

Test every c.e. coverage condition on a waiting zero. Then separate
terms on codes from programs accepting arbitrary closed terms.
Try to realize all consistent shifts and identifications of
backward histories at once, leaving the unsupplied periodic values
to the end. First try to break that extension by a late cycle,
two prematurely linked cycles, an offset crossing the time when a
link is printed and a false collision earlier than a true merge.
The target is to identify exactly what part of a proposed encoding
into a specified F still needs genuine fixed or periodic solutions.
An embedding only on names cannot by itself constrain the total
number of solutions. Compare A113 and A115.

## Zeros do not weaken the qualifying test

A zero is a closed term with no abstraction reduct. For closed
terms this is the absence of a weak head normal form. Fix any
closed F and a closed W. If W D is fixed by F for every zero D,
then W D is fixed for **every** closed D. The same holds for any
computably enumerable (c.e.) predicate of D saturated under beta,
including eventual membership in the fixed set.

For if M were missed, prepare a [waiting term](../../research/approaches/A019.md)
D, by totalization and program self-reference. Search on its own
syntax for the predicate or an abstraction reduct. At the first
success, breaking ties deterministically, give M for the former
and Ω for the latter. Either success contradicts its certificate
by saturation or confluence. Hence D is a missed zero. This uses
the [A083 argument](../zero-return.md#2-all-zero-arguments).
Thus the proposed switch separating two Booleans with the
zero-only promise is already an everywhere defined nonconstant
family of fixed points. The converse with two specified Boolean
inputs follows from any two distinct values by passing a selector
applied to their witnesses.

## A simultaneous test even for switches on codes

Let A,B be distinct fixed classes of F. Say terms meet if some
nonnegative forward iterates agree, with independent exponents.
Take a uniformly computable array W(i,e) of closed syntax. Use an
acceptable program numbering. Require for all i

    φ_e(0) = 0  implies  W(i,e) =β A
    φ_e(0) = 1  implies  W(i,e) =β B.

There is no other condition, even on beta invariance as a function
of the written program. Allow any uniformly c.e. family of tests
on outputs saturated under beta, each supplied with a bit
specifying one of A,B it misses. This can include the two basins,
or finitely many basins of other known fixed classes with the
appropriate sides chosen.

**Conclusion.** One can compute an infinite sequence of different
indices e_j diverging on zero such that

* every W(i,e_j) misses every test,
* for j distinct from k, W(i,e_j) and W(l,e_k) never meet, for
  **any** i,l, including choices made after the sequence.

Proof. Use simultaneous program self-reference with padding, or
make the programs return j on input one to keep them distinct.
On input zero all watch the same deterministic search. Look for an
output passing a test, or a meeting at different columns. On the
first test hit instruct its column to return the bit naming the
missed alternative. On the first meeting instruct one column to
return zero and the other one, hence force A and B. Tie-break all
events in one computable order. No first instruction can be
consistent with the finite evidence producing it, so no search
succeeds. The construction also works for a single switch. No
inequivalence test is used.

In particular, given even **one** switch that always settles at a
fixed point, the nonhalting indices alone would give a computable
sequence of pairwise distinct fixed classes, by searching for the
first successful iterate at the above indices. Infinite output is
needed even if settling may fail on a union of the specified tests.
For this last assertion take all those tests in the common search.
This strengthens the finite-cover obstruction in the consultation
to simultaneous disjoint components. It does not construct a switch
that settles. Confluence alone rules out an unconditional reduct
overridden by a different answer. It does not exclude arbitrary
self-referential constructions.

## Comparison with previous work and stop

On checking the proposed time-shift extension I found that
[A111 §3](../orbit-equivalences.md#3-prescribing-the-phase-of-every-meeting)
already handles the late merges. In its notation one has a c.e.
shift invariant equivalence on pairs (vertex,integer). A single
nonrepeating input suffices to realize the exact equations and
inequations by computable complete F-orbits **provided one already
has** a computable exact realization at the periodic vertices.
Necessity follows just by restriction. The key distinction from
the switch test is that a current false collision between two
already periodic components must be left alone. Their eventual
comparison is supplied by the periodic realization. The stage
construction handles a free coordinate by changing its future,
not a coordinate already bound to a cycle.

In particular an imposed loop of displacement one requires a
genuine fixed class. Prescribing many separate such loops as a way
to obtain many fixed classes would assume the desired result.
[A111 §1](../orbit-equivalences.md#1-meeting-with-no-specified-displacements)
also makes many disjoint components with no loop requirement, using
only A,B. [A113](../equivariant-numberings.md) concerns conjugacy
on precomplete spaces. A115 gives a closed realization with
[extra fixed classes outside](../represented-actions.md) the
specified domain.

The revised first test is ordinary computability reasoning, with
no new lambda calculus infrastructure or formalization. Compared
with the consultation on escaping a finite list, report SHA-256
8e03193143abcd7299396dfea29e2c9dfdd81c520498c7f24cee61cf7dadff51,
§§1.3–1.5 and 3.2. The switch and history route stops here after
the failed default, eventual-settling, zero-only, proof-search and
unprescribed-loop variants. A remaining question is what could
force actual periodicity of even one of the free histories using
the syntax of its operator. The unrestricted count is open.
