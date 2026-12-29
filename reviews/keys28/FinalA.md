# Independent review of `ClosedKeys.src`

Source SHA-256: `e79bbd9dbb91b11374dc8f6f11ea8e156e83b2611d8d7aee7e51a6aacc6d292b`

Verdict: PASS, with the theorem interpreted exactly as stated.  A strict
stdin replay using
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
returned `RC=0`.  The only printed dependencies are Lean's foundational
`propext`, `Quot.sound`, and `Classical.choice`; there are no project axioms,
`sorry`s, or admitted compiler assumptions.

## Loom

`frontStep`, `backStep`, `trace`, and `pairPrint` establish beta conversions
between the two literal rows.  They use weak-head `Path` only to produce those
finite beta conversions; the later claims do not require arbitrary reductions
to follow the weak-head path.  `raise` correctly uses the two endpoint
hypotheses (`entry -> X` and `twice -> Y`) in opposite directions and applies
the row congruence around the printed pair.  `installed` then supplies exactly
the five `Installed` fields required by the downstream theorem.

## Make and diagonalization

There is no remaining circular compiler premise.  `N` is built from the
explicit `EnumData.nextBuild`; `C` is built from the explicit `trialsBuild`;
`Interpret.covers` supplies a finite syntax datum `a` for the resulting table
body; and `selfRun a` is the diagonal closed program.  `tableAt` verifies the
two cases of `trial`, while `accepts` and `hits` prove the `Program` acceptance
and coverage obligations.  The dependency order does not feed `checkData` or
`trial` back through the table body, so this is a genuine finite
self-reference construction rather than an assumed realizer.

`examIff` is proved in both directions.  It converts a periodicity witness for
the actual action to a `comparison` certificate and converts a certificate
back to periodicity through `atOp`; no extensional equality of programs is
used.

## Conclusion and exact scope

`closedProbes` supplies every field of `Spectrum`.  In particular,

```text
Available F t <-> forall i, Beta (t i) (D · key i)
```

is proved in both directions.  This is coordinatewise uniqueness of available
tuples modulo beta, not uniqueness of a supplier `U`: the definition of
`Available` only existentially quantifies a supplier, and different suppliers
are intentionally allowed.  The forward direction transports periodicity
along the supplier's coordinate conversions; the reverse direction uses the
fixed base supplier `D` and transports its periods back to `t`.

`Fibres` is likewise proved both ways.  `allH` gives uniqueness of the
periodic class of `H`, not syntactic or functional extensionality.  The
`Choices`, `cycles`, and `dynamics` fields are separate term-level beta
claims.  Rotor's `allPeriods` gives period `n+1` for every `n`, separates all
positions `r,t <= n` and packet indices using `Packets.distinguish`, and
reuses the established opposite-key barrier.  Thus no missing diagonal step
or hidden common-period assumption was found.

The result is therefore a verified pure-beta existence theorem with the
tuple-level/non-extensional reading above.  It should not be paraphrased as
uniqueness of every supplier or as a claim about a particular reduction
strategy beyond the finite weak-head conversions used to establish beta
equivalence.
