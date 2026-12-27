> **Historical first draft.** Read the [corrections and follow-up](report.md) before using any conclusions. The original upper-bound target omitted finiteness of the terminating case. Controls 2 and 6 duplicated the same idea.

# Halting-gated diagonalization of a finite upper bound

Date / author / session: 27 December 2026 / W27 coding lane

Approach ID (`Axxx`): New W27 exploratory lane, linked to Q001 and issue
#149.  No registry record is created on the worker branch.

Base commit: `2d6fe3160a8816a06a16f183d0a870122a509a89`

Status: **INCONCLUSIVE with a decisive obstruction for the simple switch
family**

## Exact question

Assume a closed operator Q has a finite nonsingleton fixed set.  Suppose a
partial computable procedure `b` is sound whenever it halts on a finite-count
operator, so `b(A)` is defined and `N(A) <= b(A)` on every finite row.  Can the
recursion theorem construct one closed operator A such that

1. if `b(A)` halts with k, A has more than k fixed classes, and
2. if `b(A)` diverges, A is a known finite operator, such as Q or a constant?

The existing finite-powers argument already diagonalizes any `b` on the
family `L_(r_m)` by making a zero term T.  It does not show that `b` fails on
every finite row.  The missing step is a switch whose nonhalting branch stays
finite.

## Assumptions and definitions

All terms are closed finite λ-terms and equality is pure β, including under
binders.  A `zero` is a closed term with no abstraction reduct.  The test uses
`Ω = (λu.u u)(λu.u u)` as an unsolvable gate and `K = λa b.a` as a terminating
gate.  A context is a one-hole λ-term, and “erased” means that a reduction
contracts the hole only as an argument to a redex whose body does not use it.

The soundness premise on `b` is semantic and does not provide a decision
procedure for β-equality or for the finite-count property.

## Method

The first candidate is a conditional operator of the schematic form

```text
A x = C[G_e, x]
```

where `G_e` reduces to K when program e halts and is unsolvable otherwise.
Five switching contexts and one retained-constant negative control were tested
in [the first script](../../../experiments/wave27/coding/gate_original.py).

* An erased gate has the same reduct on both branches.  Confluence and
  substitution make the erasure reusable with any payload.
* A retained gate leaves an unsolvable result on the nonhalting branch.  It
  does not produce a known finite fallback.
* A direct observed gate exposes x only when the gate terminates.  Its
  nonhalting branch stays head-opaque.
* Adding a constant fallback after the search erases the gate on both
  branches, so it cannot change the operator on termination.
* Duplicating the observed gate retains the same opaque obstruction twice.
* A retained gate can still be a constant operator.  The negative control
  `x ↦ Ω` versus `x ↦ K` has one fixed β-class on each branch, so retention by
  itself does not imply infinitely many solutions.

The controls use the repository reducer from `experiments/route-c/beta.py`,
including β-steps under binders, bounded head inspection and bounded cones.
Run from the repository root with

```sh
python3.12 -IB experiments/wave27/coding/gate_original.py
```

## Result and evidence

**UNKNOWN globally.** The five simple switch forms do not yield a finite
nonhalting branch and a richer halting branch simultaneously.

There is a useful local lemma behind the first and fourth tests.  If a finite
reduction of `C[E]` reaches a target while every occurrence of E is erased by
redexes whose bodies omit E, then substituting any closed V for E reproduces
the same reduction to the same target.  This is a direct induction on the
reduction path.  Therefore an erasure-based fallback cannot detect that E has
later become a lambda.  A switch must retain the gate somewhere on the route
to the default.  When the retained gate is a zero, the default remains
head-opaque and no finite fallback has been obtained.  The retained-constant
negative control is important here.  It shows that this obstruction is about
switching between a finite default and a richer branch, not a claim that every
retained zero has infinitely many fixed classes.

The bounded script output is archived as [gate_original.txt](../../../results/wave27/coding/gate_original.txt).
It records the two branch head observations, cone limits and comparisons for
all six controls.  The reducer and checks are deterministic and have no random
seed.

## Comparison with previous work

`notes/resolution/finite-bounds.md` already proves a stronger diagonal fact
for any sound partial bound.  Under the finite-nonsingleton hypothesis it
constructs a zero T on which the bound diverges for every spelling of the
family `W(t,-)`.  That proof is valid without assuming the bound's behavior
when a search waits.  It leaves open whether a bound can nevertheless halt on
every finite-count operator.

`notes/choice-orbits.md` explains why finite fixed-set equality would become
computable, but its route from computable equality to a new fixed class needs
the unproved `Return(F)` property.  `notes/route-c-transfer.md` obtains a
halting lower bound for transferable extras in a two-coordinate family, but
does not cover all fixed points of one arbitrary operator.

The present test isolates the common circularity.  A recursion-theorem term
can wait for `b(A)` and then expose a larger finite menu, but when the wait
does not terminate, pure β offers no negative branch that later becomes
observable.  If the wait is erased, confluence makes it irrelevant.  If it is
retained, the result is an opaque zero-like branch and the finite fallback is
unproved.

## Limits

The local erasure lemma covers only reduction paths that actually erase the
gate.  It does not classify contexts retaining an unsolvable gate under
binders or inside duplicated arguments.  The five switching controls are
bounded and do
not establish β-inequivalence or fixed-point cardinalities.  They do not prove
that no more sophisticated switch exists.  No new Lean theorem is claimed.

This does not settle Q001, construct a counterexample, or prove that a sound
partial upper-bound procedure exists.

## Next question

Can one prove a general “unsolvable gate” theorem for contexts that retain the
gate, showing that every such context either has an infinite fixed family or
cannot expose a richer halting branch?  A positive theorem would close the
partial-bound route.  A counterexample context with a finite retained branch
would be a concrete new attack on Q001.
