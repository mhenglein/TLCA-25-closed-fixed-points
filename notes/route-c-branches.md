# Every differing subtree must carry the entire list

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7893520695) · [Problem](../research/problem.md) · Ordinary proof sketch

Assume a closed F has finitely many closed fixed classes modulo β.
Let A,B start complete histories, so A₀ = A and F Aᵢ₊₁ = Aᵢ,
and likewise for B. This includes every fixed or periodic point.
Take any observer H, allowing extra free names. **After a single
finite reduction of H A, every subtree still differing from H B
must permanently contain any prescribed finite list of closed terms
up to reduction.** The reduction depends on A,H and the list, and
works simultaneously for all B, all addresses and all later reducts.

Here are the precise addresses. In any reduct of H A start at its
root. Descend through a lambda to the body with the binder opened
at a fresh name, or through an application to either child **only
if its operator has no lambda reduct**. Call the latter a stable
split. Stop anywhere, even before an available descent. These
[Berarducci tree](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/1a587026281e2a3f1621f5f2bf5bfb11d1d99406/notes/hidden-demand.md#5-one-depth-for-a-tree-with-applications)
steps persist. Confluence gives a unique β-class at each displayed
address. Compare the whole subterm there, with local names free.

**Conclusion at every stop.** Either H B can display this address
with the same β-class there, or the actual subterm contains disjoint
reducts of all requested terms, including repeats. In fact in the
first alternative obtained by omission, H(Fⁿ z) for some n already
displays that class independently of fresh z, with the displayed
splits stable at every history filling. The exponent may depend on
the stop. There is no uniform time requirement on displaying addresses.

The [earlier visible test](route-c-visible.md) can lose the entire
difference at one ignored operand. Here both sides can agree at
**every finite tree depth** and the conclusion still follows down
an infinite branch of unequal β-classes. It also applies inside
one divergent leaf. The price here is the history hypothesis.

## Two substitutions at a displayed address

Suppose T(a,y) and T(x,b) reduce to displays of the same address
with the same terminal up to β, free of x,y. Assume every split
in those displays stays stable on filling the remaining variable
by b or a respectively. Then T(x,y) reduces to such a display
whose splits stay stable at (a,b).

Induct on address length, allowing arbitrary additional free names.
At the empty address use [perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217).
Abstract the extra names first if necessary. Equivalently lift the
two reductions through substitution. In one open reduct each
**surviving** y lies in an x-headed spine, in the other each surviving
x in a y-headed spine. Erased occurrences need no cover. Join
them. Each covering persists, so an outermost such name is impossible.
Specializing recovers the terminal class.

For a nonempty address, run each axis by deterministic weak head
steps to its first required root. This is possible by
[head factorization](../formal/FrontierResearch/WeakHead.lean#L284).
At a split the remaining internal steps preserve the outer application.
The earlier operator has no lambda reduct since it reduces to one
with none. Any two stable displays at this axis have convertible
corresponding children by confluence. Hence they agree on stability
after the second filling too, by substitution. This applies recursively
to the prescribed further address.

For this one root induct on the smaller remaining head length.
Keep an open term whose two instances are precisely the current
head states. If both lengths are positive, the open term cannot be
a lambda. Nor can it have a variable head: at least one instance
leaves that variable free and so has no head step. Hence the open
term has a head redex. Contract it. Substitution commutes with
that contraction after fresh renaming. Each instance makes exactly
its next head step, irrespective of other internal redexes enabled
by filling. Decrease both lengths.

At length zero on either side:

* For a binder, the open term cannot be an application, since one
  instance is literally a lambda. A bare variable stays bare on
  at least one axis and cannot reach a lambda there. Hence the open
  term is a lambda. Open all three bodies at one fresh name.
  This root argument alone proves the lambda test used below.
* For a split, a binder is impossible and a bare variable cannot
  split on the axis leaving it free. The open term is an application.
  Its operator has no lambda reduct even at (a,b) by the stability
  of the stopped axis. A lambda on the open or remaining axis would
  specialize to one there. Thus both instances already split.
  Take the designated child of all three applications.

The selected open child again has exactly the two selected instances.
Their remaining paths satisfy the hypotheses by the confluence
argument above. Apply the induction on address length. Child reductions
replay in the parent, since a stable split remains stable also under
reductions in its operator after filling.

**Failure without checking the second filling.** With I the identity,
take T(x,y) = x y I and a = b = I. Both axes have a stable right
child I. The double filling reduces to I and has no such split.

## Proof of the list requirement

Use the [normal decoder, tags and cutting rule](route-c-visible.md#using-finiteness-twice).
At finite count every tag gives the same fixed class V. There are
a binary program W and d ≥ 1 with

    W(x,V) = Fᵈ x = W(V,x)       openly.

For a tag t = λh.h M₁ … Mᵣ carrying the chosen list, use
V = Zₜ t R Q, with Zₜ the redex of two normal-code halves
whose only internal work is in the tags. At a cut, a whole
surviving mark of generation j is replaced by

    λp f.f (F^(k−1−j) z),       k above all generations used.

Before replacement the mark equals λp f.f V, even with independent
tag reductions in the halves. The cut changes the original V input
to Fᵏ z up to β, without changing any other part of the endpoint.

First every two history entries agree on the ability to reach a
lambda in **every** context C, including with free parameters.
If C A reaches a lambda, so do C(W(A_d,V)) and C(W(V,A_d)).
Cut the V inputs at one sufficiently large k on the two paths.
A mark is an application so the outer lambda stays. Hence

    C(W(Fᵏ x,Fᵏ y))

reaches a lambda on each axis at A_{d+k}. By the lambda argument
above it does so openly. Fill with B_{d+k},V to get C B. Reverse
the roles for the converse. Thus replacing finitely many V's by
history entries in any operator preserves the absence of a lambda
reduct, even with local names free.

Now join H A with H(W(A_d,V)) and H(W(V,A_d)), marking the V
input on each respective path. Take the common endpoint as the
single promised reduct. Continue both paths to any further reduct
and select any displayed address. If the list is absent at that
stop then neither path has a mark there or below it. Each mark
still carries the entire list internally. Nor can a mark be a
strict ancestor of the stop since its root is a redex.

Cut both paths at a common sufficiently large k. The terminal
subterm stays literal. All ancestor splits stay stable when the
fresh name is filled by A_{d+k}. Indeed each replacement now
has the form λp f.f A_{d+1+j} up to β. Apply the contextual
lambda test just proved to each changed mark. The same splits
are therefore stable with the name still free. Apply the address
lemma to T(x,y) = H(W(Fᵏ x,Fᵏ y)) with a = b = A_{d+k}.
Passing from conversions to reductions uses confluence and
persistence of the chosen display. We obtain the open display.
The splits stay stable at every pair of history entries by the
contextual test. Set y = V and then x = B_{d+k} to obtain the
promised comparison. The one-variable open conclusion follows
by confluence from T(x,V) = H(F^(d+k) x).

## One branch through a whole theory

Generate an application-compatible equivalence on closed β-classes
by identifying starts of complete histories of the same operator.
One may use any collection of operators, **each with finite fixed
count**, even varying the operator between steps.

Fix a finite or infinite string of descents. Suppose from every
reduct of P we can reduce further and stop at some prefix of that
string with a subterm missing the prescribed list. Then for every
equivalent Q there is a prefix at which P and Q have **β-equal
subterms**. The prefix may depend on Q. For a nontrivial conclusion
one tests a string on which every common displayed prefix, including
the root, still gives different classes.

Indeed equivalence is a finite chain of contextual changes in either
direction. Work along that chain, starting with the empty prefix
of P. Suppose the current term and P agree in β at a prefix p.
For the next step take the promised reduction of the current term
for this observer and operator. By confluence continue it to display
p. Join its subterm there to the corresponding one of P, reducing
inside the stable displays. Advance P to another omission, at q.

* If q extends p, replay the further reductions inside the common
  subterm on the current side. Its actual subterm at q now misses
  the list. The single-step theorem gives agreement with the next
  term at q.
* If q is shorter, the subterm at p in this same reduct of P also
  lacks the list, since it is inside the one at q. Replay to p on
  the current side and retain p for the next term.

This induction only lengthens the agreement prefix. It uses
comparability of prefixes, which fails for arbitrary moving addresses
on different branches. It makes no claim of a simultaneous cutoff
over the generated theory.

## A test hidden in every first Ω operand

Take the [universal stack tree](route-c-payloads.md) U, with Q I →* U
for normal Q. Use δ = λd.d d, Ω = δ δ and normal closed tags t.

    F x = Ω U (Ω x U)
    Dₜ = λd y v p.y y (v I) (y y (d d y v t) (v I))
    Xₜ = Dₜ Dₜ δ Q t

Each Xₜ opens to F Xₜ with the body displayed. The two U's can
supply arbitrary menus. Ignoring the first Ω operand hides the
recursive input in the inner application. Ignoring the second
instead hides the entire inner application. Neither test separates
these fixed points.

Follow right, left, right to Xₜ and repeat. Every split is stable.
These openings, developing older fields too, are cofinal since
each round extends full development. Distinct tags give unequal
solutions. Indeed at a join advance to a cofinal display of one
seed. On the other path the head stops before the first Ω have
4,3,2,1 operands, with internal reductions allowed as in the
[terminal comparison](route-c-payloads.md#two-kinds-of-terminals).
At three the operator still has three lambdas and cannot be δ.
At four the original normal data are intact. Thus to match each
exposed layer the other path must also consume all four operands.
The two Ω heads then keep all children separately. Descend to
the next seed and finally compare the four-operand stops.

Hence at arbitrarily late displays the selected literal seed still
differs at its address and omits a sufficiently long normal binder
chain. Intermediate prefixes of the repeating right, left, right
path differ too: equality there would persist to the next full
block. Hence **no chain of the preceding kind identifies different
seeds**, even allowing all finite-count operators together. The
example itself already has infinitely many fixed points.

[Finite checks](../experiments/route-c/branches.py) stress the two
axes and replay the control. They do not prove the general result.
What remains is a difference carried by subterms that themselves
permanently print every requested list, including the case with no
stable descent at all. No general exclusion of that case is known here.
