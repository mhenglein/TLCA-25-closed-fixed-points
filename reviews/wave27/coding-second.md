# Second review of the history-index extension

27 December 2026 · W27 coding review, revised after the compiler clarification

## Verdict

With the clarified model, the freeze-at-hit argument is **plausible and the
earlier counterexample does not apply**. There is one fixed program index for a
row. The index's source code never changes. A call to that index returns the
text prescribed by the total syntax compiler, namely `C_n M(i,n)`, both before
and after the hypothetical hit; it never runs a mutable underlying history
computation. The procedure simulation is a bounded universal-machine
simulation that includes all subcalls. The hypothetical freeze changes the
semantic history assignment being proved, not the fixed index, its returned
texts, or any previously executed machine trace.

My first review treated “before the freeze” and “after the freeze” as two
different executions of a mutable history program. That was the wrong model.

## Why the earlier procedure counterexample fails

The proposed procedure was

```text
p(h) = m if h(0) =β m
       a otherwise.
```

The `otherwise` branch is not computably justified when the supplied history
is not β-equal to either listed value. If `p` instead searches positive β
certificates for `m` or `a`, confluence prevents the same fixed term from
having two different successful matches. If it inspects raw source syntax,
the fixed row index makes its output independent of the hypothetical
assignment. It cannot change merely because the proof later establishes that
the row's returned texts are β-equal to `c(v)`.

At a genuine hit, the finite trace has already produced a deterministic output
of `p` on the one fixed index and a deterministic output on `c(v)`. The hit
construction then proves that the history represented by that fixed index is
β-equal to `c(v)` at every integer time; it does not alter what the index
returns. Extensionality of `p` on equal complete histories then forces the two
outputs to agree. The finite β certificates and the finite exhaustive list give
the required contradiction.

## Remaining obligations

The corrected argument still needs these points stated explicitly.

1. A stage `q` must simulate the fixed index and every procedure call for at
   most `q` raw universal-machine steps. This makes the stage computation
   total. If the procedure really halts on the row index, some larger stage
   must reproduce its complete finite trace.
2. The event must require both procedure computations to halt and must record
   positive β certificates matching their outputs to two different members of
   the finite list `S`. No negative β-equality test is available or needed.
3. The same fixed row index must be used in the simulation, in the returned
   history supplied to the procedure, and in the extensionality premise. The
   proof should name this index once rather than speaking of a program “after
   freezing.”
4. The row assigned `v` at the hit must be shown equal to `c(v)` at all integer
   times, including times before the hit. This follows from the ordinary
   predecessor equations and `F v =β v`, but it should be written as an
   induction through the finite prefix.
5. The finite exhaustive-list assumption is essential to this extension. It
   supplies the finite search for a constant whose procedure output differs
   from the row output. The pinned row zero remains assigned `m`, and hits are
   restricted to nonzero roots.

## Separation of claims

The original complete-history theorem in `report.md` does not rely on the
procedure extension. The extension adds a conditional statement about a
preselected list of procedures and an exhaustive finite fixed set. It still
does not produce a new fixed point or settle Q001. A procedure that returns a
preferred fixed class without distinct outputs on two literal constant
histories is outside the contradiction as stated.

Subject to the five explicit obligations above, the freeze-at-hit extension
can be recorded as **READY for an independent formal or machine-semantics
check**, rather than rejected for the earlier stability objection.
