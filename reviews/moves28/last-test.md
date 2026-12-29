# ClosedKeys supplier audit

## First verdict

The literal construction is unconditional and the strict replay of `ClosedKeys.src` passes, but the source proves equality of the observed two-coordinate tuple, not equality of the supplier.  The distinction is real in the types and in the proof: no declaration establishes

```text
(∀ i, Beta (U · key i) (D · key i)) → Beta U D.
```

The exact field `Fibres H D` is only

```text
Beta (H · U) D ↔ ∀ i, Beta (U · key i) (D · key i).
```

Thus a supplier may be sent to the same `D` by `H` without being beta-equal to `D`.  This does not invalidate `Spectrum`; it invalidates only any stronger prose that calls the supplier unique or identifies it with `D`.

## What the actual source discharges

`ClosedKeys.src` imports the five intended formal modules and has a genuine compiler theorem
`Make.compile : ∃ E P, Loom.Program E P`.  `Conclusion.closedProbes` consumes that witness and constructs

```text
F i = act i (rows E i)
H   = high (raw E)
D   = memory E = point H.
```

The strict command

```text
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < ClosedKeys.src
```

returned `RC=0`.  The only reported dependencies are the expected `propext`, `Quot.sound`, and (where used) `Classical.choice`; there are no warnings, `sorry`s, or unproved goals.

The relevant proof obligations are narrower than supplier uniqueness:

* `mainResult` proves `Joint U → ∀ i, Beta (U · key i) (memory E · key i)`.
* `allTuples` proves `Available F t ↔ ∀ i, Beta (t i) (D · key i)`.  In the forward direction it takes a supplier `U` and periods, then returns only the coordinate equalities.  In the reverse direction it chooses the particular supplier `memory E`.
* `fibre` proves the displayed `Fibres H D` equivalence by applying `v.injection i` to the two outputs of the local reader.  `v.injection` is injectivity of each local action, not injectivity of `U ↦ (U·key false,U·key true)`.
* `separately` is one-key surjectivity (`const y`), not joint surjectivity or pair injectivity.

So coordinatewise beta equality is exactly equality of the observed Bool-indexed tuple, but none of these fields turns it into supplier equality.

## Supplier probes

1. The natural eta candidate

   ```text
   Uη := λx. D x
   ```

   was tested in `probe1.src`.  It strictly proves
   `Beta (Uη · key i) (D · key i)` for every `i` by one beta root.  It would be a counterexample if `D` had no lambda reduct, and the generic lemma
   `etaNotBetaOfNoLam` is compiled.  The actual `D` does not satisfy that premise: `D = point H`, `pointFixed H` gives `Beta (H·D) D`, and `Loom.supply` gives `Beta (H·D) (form c D)`; `form c D` is a lambda.  Hence `D` is beta-convertible to a lambda, and the eta candidate collapses back to `D` (eta-expanding a lambda is alpha/beta-equivalent to that lambda).  It is not a separate supplier.

2. `probe2.src` tried to prove a stronger no-lambda head path.  Its intended first step was wrong: reducing
   `D = (δ H) (δ H)` produces `H · D`, not `H · (δ H) · (δ H)`.  The strict failure records the exact mismatch.  This is a decisive warning against the earlier “no lambda reduct of `D`” route.

3. `probe3.src` independently proves the useful strict fact
   `Beta D (Loom.form c D)`.  The remaining eta-rewrite proof was deliberately not presented as a theorem: the `closedIn`/binder coercion simplification did not close under the strict stdin run, and the later unification hit the heartbeat limit.  No failed tactic is evidence for a counterexample.

No concrete `U ≠β D` was found in the three focused probes.  The keys are `o · sel i`, with `o = d·d`; their head is an unsolvable rigid self-loop.  A finite case-split/interpolant cannot simply inspect the key and branch, so the obvious “agree on these two inputs, differ elsewhere” construction is blocked.  This is an obstruction to the simple counterexample search, not a proof that the key-pair map is injective.

## Required follow-up for a stronger claim

If the intended theorem really needs a unique supplier, it must add and prove an independent key-pair injectivity lemma, for example

```text
∀ U V, (∀ i, Beta (U · key i) (V · key i)) → Beta U V.
```

`ClosedKeys.src` currently contains neither that lemma nor a concrete non-beta supplier.  The safe current conclusion is therefore: **the spectrum identifies one tuple and one image under `H`; it does not identify a unique supplier.**

## Private trials retained

All three last trials are preserved; none was overwritten:

* `waitlift/FullKeys/probe1.src` — strict `RC=0`; eta tuple equality and conditional separation lemma.
* `waitlift/FullKeys/probe2.src` — strict failure; records the incorrect `H·δH·δH` root target.
* `waitlift/FullKeys/probe3.src` — strict failure only in the unfinished eta coercion proof; the preceding `dToForm` declaration compiles.

No repository or GitHub files were changed.
