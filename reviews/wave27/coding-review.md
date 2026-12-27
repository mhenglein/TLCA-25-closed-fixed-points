# Independent review of the complete-history bridge

27 December 2026 · W27 coding review · read-only audit of `report.md` and
`indices.md`

## First verdict

The main history construction in `report.md` is a useful conditional result,
but the freeze-at-hit extension in `indices.md` is **not established as
written**. The problem is a stability gap, not a β-reduction detail.

At a hit, the construction observes an output of a procedure on the current
program for row `i`, then changes that row's future responses so that the row
becomes the literal constant history `c(v)`. An allowed procedure may execute
the supplied history program. Its output can therefore change after the
freeze. The finite β certificates recorded before the freeze do not remain a
certificate for the final index.

## Concrete counterexample to the freeze inference

Let the finite exhaustive set be `S = {m,a,...}`, with `m !=β a`, and let
`c(v)` be the literal constant-history compiler from `indices.md`. Consider
the total procedure `p` which runs its supplied history at time zero and
returns

```text
p(h) = m  if h(0) =β m
       a  otherwise.
```

It is defined on every code, returns a member of `S`, respects equality of
whole histories, and has different outputs on `c(m)` and `c(a)`. It therefore
satisfies the stated procedure assumptions.

Suppose the ordinary, unfrozen row `i` has `p(i) = a`, while `p(c(m)) = m`.
The stage search can certify the difference and trigger the proposed hit,
assigning the current root of `i` the reply `m`. After freezing, the row is
indeed equal to `c(m)`, so the same fixed program index now gives

```text
p(i) = p(c(m)) = m.
```

The pre-freeze output `a` and the post-freeze output `m` are different. Thus
the claim that a hit “makes the compared row equal to `c(v)` at every integer
time” does not contradict the computation that triggered the hit. It only
would contradict a computation known to be stable under the change.

The example does not assert that this procedure is the intended route to a
counterexample. It shows that the current proof has no right to treat the
observed procedure trace as invariant after changing the history.

## Totality and self-reference

The phrase “bounded machine traces” needs a further definition. If the stage
search simulates a procedure for a fixed number of machine steps, a trace can
terminate only because recursive calls to the history index were truncated.
The resulting output need not be the output of the procedure on the final,
unfrozen history. If the stage search instead runs the procedure to an actual
answer, a procedure may execute the self-referential history at a future time
whose construction itself searches for the same procedure event. No totality
argument is given for that unbounded evaluation.

The recursion theorem supplies a fixed program index. It does not by itself
make an arbitrary computation on that index invariant under changing the
program's returned history. A valid proof needs either a finite-trace replay
lemma or a restriction preventing the procedure from executing the supplied
history.

## What remains sound

The finite-set hypothesis is used correctly for the part it actually gives.
If an output is promised to lie in the exhaustive finite list `S`, a finite
β certificate can match it to an element of `S`, and two distinct matched
indices certify inequality. The pinned root zero and the assignment of `m`
to the other roots are also coherent once a hit has been selected.

Those facts do not repair the freeze step. The contradiction requires the
procedure's output on the row **after** the assignment to remain the output
observed **before** the assignment.

The original history theorem does not depend on this new procedure test. Its
computability consequence should remain separate from the extension. The
extension cannot currently be used to claim that every intrinsic procedure
must be undefined on the nonzero rows.

## Minimal repairs

One of the following additional hypotheses would be needed.

1. Restrict the tested procedures to computations that inspect the history
   code as inert syntax and never execute it. Then the finite output trace is
   unchanged by freezing the returned terms.
2. Require and prove a replay condition saying that every history query made
   in the finite trace returns the same β-class after the proposed freeze.
   This is stronger than extensionality on equal completed histories.
3. Freeze a finite set of queried time values while preserving the trace, then
   prove separately that this partial freeze can be extended to a constant
   history. The current assignment to one fixed `v` does not do this.

Without one of these repairs, the freeze-at-hit result is **PENDING**, and it
does not establish a new obstruction to finite fixed-point counts.
