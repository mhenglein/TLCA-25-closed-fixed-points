# InspectW25: independent first verdict

Date: 2026-12-28

Scope: private audit of `lead/Pull6.src`, `lead/Outlet4.src`, and
`lead/Role4.src` at the supplied W25/K28 source tips.  No repository or
GitHub files were changed.  Source SHA-256 values:

* `Pull6.src`: `ea853e55ae3a000acc5bc64f36070b3bd76c21321805a939cef0d2ed34e92e30`
* `Outlet4.src`: `8b1062bf01088748006fc7f0d3939f918023aba50fd98e83d5a47f059c0b6b91`
* `Role4.src`: `c8044049756f38947b864c4b592ff949d4434d50773f7b46f517aa5eb424fd19`

## First verdict

The compiled local claims are sound at their stated hypotheses, but the
proposed external corollary is **not discharged by these files**.  The key
missing implication is

```
Beta (J a s) (J b t),  a !=beta b,  a,b,s_i,t_i inert
  ----------------------------------------------------
Roof () (stack (name J) s)       (or an equivalent open-cover witness)
```

`W25.visible` is an anti-readback theorem *after* that `Roof` witness is
provided.  It does not obtain the witness from a collision.  Therefore the
claim that an uncovered `J x` rules out every collision at `a,b` with
arbitrary equal-length zero suffixes remains conditional, not a proved
corollary of Pull6.

I found no concrete counterexample to the conditioned mathematical claim
under the root-cover definition of “uncovered”; the result is `PENDING`, not
`REFUTED`.  The finite root-cover note supplies an ordinary route, but its
collision-to-cover argument is not represented by `Roof`, `pullRoof`, or a
theorem in the three audited sources.

## Pull6 / W25 audit

1. `W25.reflectRun` and `W25.substitute` are the right binder-safe direction:
   `Active m -> Active (sub t m)`.  `Sheet.fill`, `Sheet.rename`, and
   `Sheet.parallel` preserve the distinguished name through lambdas using
   `Option.map`, `up`, and `some`; no capture bug appeared.  This handles a
   subterm already active before substitution becoming active after filling.

2. The converse needed by a collision descent is much narrower.  `hiddenBack`
   and `pullRoof` require `Zeroes s` and an exact variable equation
   `s x = var y`; `pullRoof` then lifts a `Roof` of the substituted term back
   to a `Roof` of the open source.  A collision fills the distinguished slot
   with a closed zero, not with a variable, so this hypothesis cannot simply
   be instantiated.  `substitute` alone is not a converse and does not prove
   that a site active only after a zero substitution was active in the source.

3. `sameCover` and `sameStack` are valid and important: appending inert closed
   arguments preserves `Roof` in both directions.  The induction includes
   binder cases via `closedSheet`.  They preserve an existing witness; they do
   not create one from two differently filled stacks, and they do not compare
   two stacks of different lengths.

4. `agree` turns an existing `Roof () (name J)` into `Agree (J x) (J y)`;
   `blindAtZero` transports it through an inert suffix; `noReadback` and
   `visible` then contradict a left inverse at exactly `omegaTerm` and
   `ident`.  Thus the formal shape is:

   ```
   Roof witness + two exact probe readbacks -> False.
   ```

   It is not:

   ```
   collision of arbitrary zero-filled stacks -> Roof witness.
   ```

5. Root activity appearing only after substitution is therefore the principal
   raw risk.  `Active` is preserved forward, while the required reverse
   transport must use a separate collision/zero descent lemma.  `hiddenBack`
   is not that lemma because its marked substitution is `x |-> var y`.

## Equal and unequal list lengths

For equal-length lists, a valid extension of the root-cover argument could
freeze coordinates where `s_i =beta t_i` and mark only coordinates that
differ; the first coordinate `a,b` would remain marked.  That extension is
ordinary mathematics but is not stated or formalized in Pull6.  `sameStack`
only covers the special case where the two sides already have the same
suffix and an open `Roof` witness is known.

Unequal lengths require a separate exact-arity lemma.  Nothing in `visible`,
`sameStack`, or `pullRoof` proves that the residual application spine cannot
lose or gain an argument under an uncovered open focus.  The imported
`HiddenDemand.Arity.arity` result only says that a variable-head observation
after a closed substitution yields a bounded leading-binder form; it is not an
unequal-list-length injectivity theorem.  The arity step must be supplied and
must use the uncovered hypothesis.  Without that hypothesis, unequal lengths
definitely can collide (for example a constant/erasing `J` can ignore an
extra argument), so the condition cannot be omitted.

## Outlet4 / Role4 scope

* `K28.Moves.codeOut`, `codeProbe`, and `inj` are literal beta calculations;
  `unique` correctly characterizes periodic points of the auxiliary
  `run H (const z)` under the full `Spectrum` hypotheses.  `oneTupleAllCounts`
  constructs the auxiliary `Uniform` package, not a direct theorem that all
  fixed points of the original target are already classified.  The decoder
  readback is unconditional for `code D` at `outlet`, but the bridge from a
  target collision to a `Roof` witness is outside this package.

* `K28.Installed.uniqueH`, `injection`, and `returnsExactly` are valid under
  the explicit `Installed` fields (`eval`, `good`, `covers`, `raw`, `link`).
  `injection` is for the installed `act i (C i)` only, and
  `returnsExactly` characterizes the displayed `image` family; neither result
  silently proves injectivity for arbitrary suppliers or the proposed
  equal/unequal-list corollary.

## Checks

All three supplied sources replayed strictly from `formal/` with

```
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin
```

and exited 0.  Logs are private at:

* `waitlift/InspectW25/Pull6.strict.log`
* `waitlift/InspectW25/Outlet4.strict.log`
* `waitlift/InspectW25/Role4.strict.log`

These are compilation checks only; they do not discharge the missing
collision-to-`Roof` or exact-arity implications.

## Handoff question

The next decisive test is a theorem with the exact intended quantifiers:

```
not Roof () (name J) ->
  Beta (stack (name J) (a::s)) (stack (name J) (b::t)) -> False
```

for inert closed entries, first with `s.length = t.length`, then with
different lengths.  It must either implement the root-cover descent in terms
of `Roof` (including zero substitution under binders) or produce a literal
counterexample.  Until that theorem is present, `visible` should be cited as
conditional anti-readback, not as the external corollary.
