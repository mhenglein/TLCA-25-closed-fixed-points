# Earlier review · Marker

28 December 2026 · [Current assessment](probes.md) · [Trial manifest](../../results/keys28/probes/checksums.tsv)

ShapeGap, ShapeGap2 and SameBad concern weaker relations. The live comparison is now Ink.pulls and Passage.seeList. The material below records an earlier review. Local paths are shortened. The current proof and status take precedence.

> # K28/Qkeys handoff: old-payload provenance
>
> Date: 2026-12-28.  Audit target: issue #150, claim `8163557946`, base
> `2d6fe3160a8816a06a16f183d0a870122a509a89`, draft `f0402154e32e6290b03abc5a483b5d773884ba6e`.
> Only this private directory was written.  The repository worktree remains
> clean (`main...origin/main`).
>
> ## First verdict
>
> The requested conclusion is **not derivable from a merely structural R**.
> It becomes plausible only after R is strengthened to a marked, lineage-aware
> relation whose marker constructor carries the origin predicate.  “No new
> occurrences of `m`” is not enough: a beta step can erase, duplicate, or move a
> selected occurrence, and the K/J selector edits can choose the opposite arm.
>
> For a right subterm `s`, the needed predicate is at least
>
> ```text
> D(y,s) := Red y s ∨ ∃k, Red (packed J-print at k) s.
> ```
>
> The phrase “right argument arbitrary at one site” is therefore safe only
> syntactically: the marker may ignore the right spelling, but it must carry a
> proof of `D(y,s)`.  If it means arbitrary with no provenance proof, the claim
> is false.
>
> ## Decisive strict tests
>
> `ShapeGap2.src` defines `Shape`, which preserves application/lambda shape but
> forgets variable colors.  It proves, with
>
> ```text
> Shape (var false) (var true)
> ```
>
> while also proving that `var true` is neither a reduct of the designated
> source `var false` nor of the packed print `λ_.var none`.  The test proves the
> strengthened marker relation cannot mark this endpoint unless its `D` proof is
> present.  It also proves `D` is downward closed under `Red` when defined as a
> union of reduct cones.
>
> `SameBad.src` audits the actual existing structural relation
> `FixedTraces.Pairing.Same`.  Its constructor
> `Same.bad` gives
>
> ```text
> Same c d 0 false
>   (var false · var false · var false)
>   (var true)
> ```
>
> because the left term is `Over false`; the right term is unconstrained.  The
> left term is rigid, so `var true` is not its reduct.  Thus `Same.bad` cannot be
> used as the requested R without excluding the `bad` branch or attaching a
> marked origin to it.
>
> Commands (run from `formal/`):
>
> ```text
> LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < ../Documents/ChatGPT/Tasks/2026-12-28/TLCA25-J28/waitlift/Qkeys/ShapeGap2.src
> LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin < ../Documents/ChatGPT/Tasks/2026-12-28/TLCA25-J28/waitlift/Qkeys/SameBad.src
> ```
>
> Both passed with empty logs.  The first attempted formulation is retained as
> `ShapeGap.src`/`ShapeGap.log`; it failed because it tried to vary the fixed
> type parameter through a binder case and used the wrong closed `ident` type.
> That failure is an elaboration repair, not mathematical evidence.
>
> Source digests:
>
> ```text
> ShapeGap.src  3214d8924c7fa8363fab91446304ce0f70da974ad44049eb3e70dcfe18c2d17f
> ShapeGap2.src fc88eed6922e93bf705a883a066b3a48c33103923482e8f877b2f8754f2227ec
> ShapeGap2.log e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
> SameBad.src   67f987fd78b9f3e68781d5e896fc2c969105d6250e3e4af9be828d58dd00b28e
> SameBad.log   e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
> ```
>
> ## What the current FixedTraces theorems actually give
>
> `FixedTraces.Positions.toL` is the closest formal result.  From a common
> endpoint of a shell `K c k flip a b` and a list `L c y`, with the tracked old
> payload `x = a ∨ x = b`, it returns a **smaller common reduct** `q` and a
> source `w` satisfying `w = y ∨ Literal c w`, together with `Red x q` and
> `Red w q`.  This is an existential descent witness; it does not say that the
> specific right endpoint subterm is itself `Red y` or `Red (J-print)`.
>
> `Select.look` has the same shape: it returns a common descendant of the marked
> left payload and a member of the right `D` family.  `Track.compare` returns
> `Find`, again an existential common descendant with a node bound.  `Stage`'s
> `stageCases`/`Travel` and `Track.onLeft`/`onRight` preserve stage/tail shape,
> but they do not supply a positional residual map from one arbitrary endpoint
> to the other.
>
> This is exactly the boundary recorded in `notes/resolution/paired-spectrum.md`
> §2: the old-position statement is for “two histories of the **same raw
> reduct**.”  It does not cover different data lists merely because their
> endpoints have the same outer shape.  `notes/resolution/retained-key.md`
> §2–§4 likewise warns that an arbitrary reduct need not be in the tracked V
> form and that a later tail does not identify which old position was chosen.
>
> ## Minimal assumptions for a repaired lemma
>
> 1. **Marked origin.**  R must be indexed by a distinguished old occurrence and
>    have a marker case carrying `D(y,s)`, or carry an equivalent residual path
>    from the old source to `s`.  Plain shape equality, `Same.bad`, and a common
>    endpoint are insufficient.
> 2. **Residual stability.**  The marked relation must be stable under each
>    parallel beta square and capture-avoiding substitution.  If a beta step
>    duplicates the marker, retain an explicitly chosen residual path (or a
>    finite set of marked residuals); a single unlabelled marker is not stable.
>    If it erases the marker, the theorem must say the claim applies only to
>    surviving marked sites.
> 3. **D closure.**  `D` must be downward closed under `Red`, and stable under
>    weakening/renaming under pending binders.  For prints, this means the
>    packed J-print family must be closed under the same reductions, not merely
>    beta-convertible to an unexposed decoder spelling.
> 4. **No crossing at the selected site.**  A redex crossing the pack/marker
>    boundary must be ruled out or handled by an explicit residual square.  The
>    fact that K/J introduce no fresh `m` occurrence only rules out one failure;
>    it does not rule out selecting another existing branch, discarding `m`, or
>    duplicating its enclosing context.
> 5. **Same list data or a transport map.**  `Stage`, `Track`, and `Select` work
>    with one `Stages.Data c`.  If K and J really use different data lists, add
>    a map taking every K-side `entry/twice` to a J-side packed print and prove
>    it commutes with `Travel`, `Tail`, `View.pending`, and `gCases`.  Without
>    this, “literal J-side print” is not a predicate shared by both sides.
> 6. **Exposure boundary.**  Before the decoder/pack exposes its payload, there
>    is no literal print to cite.  The marker must be carried through that
>    prefix, or the proof must assume the first-exposure factorization used in
>    paired-spectrum §2.  Reductions below the decoder before exposure cannot be
>    silently classified as J prints.
>
> With (1)–(6), an ordinary proof can recurse on the synchronized residual
> path: ordinary constructors recurse, `stageCases` descends through `Travel`,
> `View.pending` opens a fresh binder and invokes the weakening clause for D,
> and a marker returns its stored origin.  Without those hypotheses the exact
> result is the counterexample above, not a proof of C021's stronger positional
> claim.
>
> Status: **REFUTED as stated for shape-only R; REPAIR IDENTIFIED; full
> lineage-aware lemma remains open.**
