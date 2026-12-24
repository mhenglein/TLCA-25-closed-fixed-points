# One disputed grant and the first extra fixed point

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/151#issuecomment-7925694845) · [Problem](../research/problem.md) · [Controls](../experiments/route-c/promise.py)

**Correction.** [The recognizer is impossible](route-c-priority.md)
for these targets in every effective exhaustive proof order.
All targets lie in a single program of fixed points. Two different
outputs already force infinitely many. Retain the implication below
as a failed test of this choice of targets.

**Original sufficient condition for each k ≥ 2.** A partial algorithm that
recognizes case A below and never accepts case B gives a closed
operator with exactly k fixed classes. Both promises concern **injective** operators
with **infinitely many** fixed classes. The observed list is complete
up to a single possible extra grant. All earlier fixed-point proofs
are classified, with evidence. No behavior is required elsewhere.

This replaces the [total horizon](route-c-horizon.md) question by a
promise problem on a different construction. The proof uses the
original C021 classifier, without a display test or assumptions about
unauthorized reductions. We do not have the recognizing algorithm.

## The family

Use [C021](../research/claims/C021.md) with its literal operator
F = λx.H(x), where H(x) is an abstraction. Use the first k
[C019](../research/claims/C019.md) terms

    V = λr t.H(r r t),     Pᵢ = V V eᵢ,     S = P₀

with distinct closed normal tags eᵢ and fresh letters. These are fixed
by two head contractions. Write = for β.

At physical stage j a total program emits either nothing or one
grant of a closed x with a finite proof F x = x. The pair of list
entries for j is (Ω,Ω) for nothing and (x,S) for a grant. Here Ω is
the usual divergent self-application. Use numeral indices 2j,2j+1
and let the partner map take even to next odd and fix odd. Decode
closed text by a forward interpreter, as in
[Stopping printers §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/stopping-printers.md#3-a-prescribed-set-of-parameters-with-one-solution).
For program index e the syntax of F, H and all the Pᵢ is computable
without executing e.

* Each grant forces x = F x = F S = S by
  [realization](../formal/FrontierResearch/Links.lean#L226). After
  emission we can find a proof by enumeration. Thus **every** listed
  link has β-equal ends, including the default and reflexive pairs.
  By the [exact kernel](../formal/FrontierResearch/Links.lean#L239),
  F is injective on all closed β-classes, even with infinitely many
  grants. This deduction uses realization before invoking injectivity.
* Without any grants the k targets are distinct. All listed entries
  represent Ω, which cannot be fixed since an output is an abstraction.
  For two different tags a common reduct must come from both literal
  H openings by [C019](../research/claims/C019.md). Take one of
  minimum size and use [C020](../research/claims/C020.md) to get
  a smaller one, a contradiction.

## Information given to the recognizer

Fix an effective numbering of candidate finite proofs F x = x on
closed terms. Invalid codes are skipped. Give the recognizer e, a valid
proof code i for x, the complete past grant log with physical stages
through the start of this query, and proofs assigning **every** valid
code below i to a target. The log may include the whole finite
execution prefix. Each grant comes from an earlier proof code. The
program is total and has finitely many grants. Only two cases matter.

* **A.** The k targets are distinct, x equals none of them and there
  will be no further grant. Thus i is the first proof of an extra class.
* **B.** Some two targets coincide, x = S and the only further grant
  is of x from code i, at some unspecified later stage.

Thus the prefix of answers including x and the targets has
size k+1 in A and at most k−1 in B. For k=2 the comparison is three
versus one. The final time or even just the parity of the final
grant count would give away the answer and is **not** supplied.
The complement on this promise is already recognizable by searching
for a target collision.

## Proof of sufficiency

Given the recognizer, use program recursion to install this process
with its own index e. On input j simulate a fixed machine from its
start for j steps and report only the emission at step j. Replay
uses bounded machine steps, including inside any calls of the
recognizer. Thus every physical address is total even if one
logical query runs forever. A query receives only data from before
its start. The log is maintained inside the process.

Dovetail a search for any target collision throughout, stopping
emissions permanently on a proof. In parallel visit the valid
proof codes in increasing order. At i race the recognizer against
a search for x equal to a target.

* On equality, record the proof and move on.
* On acceptance, grant x once. Then obtain its proof of equality
  to S and move on. Use a fixed priority for ties.

The post-grant search terminates whenever needed, since this
emission is already fixed by a finite prefix. In particular it
does not wait for the next query to complete.

If targets collide, the background search eventually stops the
process. There was at least one grant by the empty-list argument.
Look back at the query making the **last** grant. Its earlier proof
assignments are valid. This is B, but it accepted.

Hence the targets are distinct. If a valid code stalls at the race,
only finitely many grants were made. Its x is outside the targets,
since otherwise equality would answer. This is A, so the race must
finish. Every valid code is therefore reached and classified. This
covers all closed solutions, including unsolvable terms. The infinite
run need never satisfy the finite-grant promise at any query.

## Why both promises have infinite count

Apply the delay argument of
[Stopping printers §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5b75f38c06c412d4b309ae774c83dd7d3e7057dc/notes/stopping-printers.md#1-delaying-a-tagged-solution)
with T = H. The required reading is exactly
[Directed.Project.project](../formal/FrontierResearch/Directed/Project.lean#L145).
With finitely many grants there are finitely many **literal** exceptional
ends, including the reflexive partners. All other ends represent Ω.
For every exceptional fixed end y choose a comparison y →* R ←* H(y).
Let b bound their left parallel costs, or use zero for an empty set.

For clarity take the delayed tagged calls X(t) of that argument with
delay g larger than b and the open decoding cost c. Minimize the
directed cost from a call to a literal end over all hits. Such an
end is fixed. Continue the comparison to H(y) paying at most b.
Reaching a binder from X(t) costs g serial rounds, after which
advancing the left to H(X(t′)) and reading gives a hit to y or
another literal end at strictly smaller cost. Here t′ is a reduct of
t. Thus there are no hits. Between different normal tags a common
endpoint must be a binder. Converting the right opening to H costs
at most c. The same descent now gives a cheaper comparison of those
two calls, since hits are excluded. This gives infinitely many classes.
No uniform knowledge of b by the recognizer is assumed.

Consequently, if k is unattainable, **every** proposed recognizer
has a counterexample on a total finite-grant printer. Indeed the
same installed process either collides at finite support, stalls
permanently at finite support, or realizes k by the coverage argument.
Its index is uniform in the proposal. This does not compute which
query witnesses the error.

## A weaker time requirement

It suffices to have a partial procedure returning a bound on a
target-collision proof code in B. Require termination in A, and
correctness **only if it returns in B**. Accept when the resulting
bounded search finds no collision. The procedure can diverge on
every B input. A search that just waits for the last grant has
the wrong termination promise.

The [script](../experiments/route-c/promise.py) checks the literal
open link computation and finite event orderings. Skipping unanswered
queries can miss an outsider. Allowing an empty-list collision loses
the last grant. These controls do not establish the needed separation.
The [correction](route-c-priority.md) rules this out even with all
earlier classifications supplied.
