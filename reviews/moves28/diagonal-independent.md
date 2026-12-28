# W27 Diag6 independent review

## First verdict

The exact W27 fragment is internally sound under its stated hypotheses, but
it does not close the finite-more-than-one question.  `Avoids` is correctly
left-sided, and `returnToCore` is a valid finite-case consequence.  Neither
the arbitrary state parameter `s` nor the finite return theorem supplies a
surjectivity or q-fibre-stability theorem that would turn one off-core fixed
solution into infinitely many.

The reviewed source is `lead/Diag6.src`, SHA256
`5053f0c97be61783de0764b87d28e35e4e489e345c8171b1c41fbaf3839221d2`.
The exact source replay passed with:

```text
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin
```

from `formal/`, using the source as stdin.  Its output is retained in
`Diag6.replay.log`.

## Definition and proof audit

`Avoids c q s X` is exactly

```text
forall n, not Beta (q · loop c q s (it s n X)) core
```

There is no predicate on the right endpoint.  `nextAvoids` is the correct
shift by one state, and every recursive call in `descend` passes only
`nextAvoids ne` for the left state.  The two mixed weak-head cases are
eliminated by the left/right head-shape conditions; the literal case invokes
`missed (ne 0)` only on the left marker.  The extra binder is handled by
`examinePath` before `descend` sees the exposed payload, and the recursive
size decreases through `nodes r`.  Thus the arbitrary `s` is genuine; the
proof does not silently specialize it to `ident`.

`returnToCore` is also correctly discharged.  `Flexible.finite fin` supplies
`z` with `OnlyOneAt (diagonal c q) z`.  Every `supplier c q I x` is fixed by
`fixedSupplier`, so `flat` makes all `loop c q I x` beta-equivalent.  If
`q (loop c q I x)` were off `core`, `offLoop` and the common loop equality
would imply `Beta x y` for every pair of closed terms.  Instantiating this at
the two rigid, beta-distinct `TagA.key` terms contradicts `keyDistinct`.
Consequently finite diagonal range really does imply

```text
forall x, Beta (q · loop c q I x) core.
```

This conclusion does not use or imply a separate equation such as `q D =β A`
unless `D` is identified with one of those generated loop classes.

## Independent strict probes

1. **Exact replay — PASS.**  The complete `Diag6.src` compiles with the strict
   stdin command above; `returnToCore` has no hidden sorry or unproved local
   declaration.

2. **General arbitrary-s fixed family — PASS.**  `periodicLoopFixed` in
   `periodic_fibre.src` proves
   `Beta (s X) X -> Fixed (diagonal c q) (loop c q s X)` by applying
   `leftLaw` and `loopCongr`.  This is the strongest direct extension: an
   arbitrary `s` contributes only at an `s`-periodic state.

3. **Row-transfer condition — PASS.**  `fibreTransferActual` proves that an
   off-core row `switch c z` yields an infinite diagonal family if
   `q u =β z` for *every* fixed `u` of that row.  The proof uses the actual
   `offInfinite` witness sequence and `alias`; the condition is explicit and
   is not inferred from one fixed `U`.

4. **Finite scope — PASS.**  `finite_scope.src` proves `rowFromFixed`,
   `finiteGeneratedCore`, and `offFixedSeparateGenerated`.  Under finiteness,
   an arbitrary off-row fixed `U` is beta-distinct from every canonical
   `loop c q I x`; this is a separation result, not a contradiction.  It
   leaves exactly the plausible finite picture: one collapsed generated/core
   class plus one independent off-row class.

5. **Sequence-versus-term repair — PASS after a preserved failure.**  The
   `offInfinite` witness is a sequence `Nat -> Closed`, so the first attempted
   row-transfer source incorrectly wrote `j · witness n`.  The repaired proof
   uses `j n`; both the failed source/log and repaired source/log are retained.

6. **Application orientation repair — PASS after a preserved failure.**  To
   transport `Beta U (loop ...)` to `I` observations the correct congruence is
   `Beta.app e .refl`; the reversed arguments fail.  A second failed source
   and log are retained.  This was only a Lean-shape issue, not a mathematical
   gap in Diag6.

7. **Canonical-family bootstrap — OPEN/blocked.**  If all `loop c q I x`
   collapse, `returnToCore` says q returns `core` on that family.  An arbitrary
   off-row fixed `U` need not be one of these loops, and no theorem proves
   coverage or a closed beta-invariant section `x -> U`.  Applying a classifier
   to the loop image is circular because it changes q and therefore changes
   the image.  `q D =β A` (whether `D` means the Profile base or an intended
   default) does not repair this missing coverage/stability implication.

## Final status

`PASS`: left-only `Avoids`, arbitrary-s descent, and finite⇒returnToCore are
valid as written; the conditional fibre-transfer theorem is strict-checked.

`OPEN`: one arbitrary off-core diagonal fixed solution still gives only one
off-row fibre point.  To obtain infinitude one must add/prove either:

- q-fibre stability on every fixed point of the off row;
- a closed surjective/section theorem placing the arbitrary `U` in the
  canonical loop family; or
- a new beta-invariant selector-elimination theorem.

All artifacts are private under `waitlift/InspectDiag/`.  No repository or
GitHub files were changed; the prior `DiagonalB` folder was left untouched.
