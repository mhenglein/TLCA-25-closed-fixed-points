# H27-0524 frontier review: preloaded roots defeat provenance splitting

## Verdict

**PENDING / obstruction found.** The height slack observation is valid for a
fixed marked spine, but it does not identify where that spine was printed.
It cannot be iterated into a prefix of fields followed by the particular
`x_w` without a new root-free-input or least-packet lemma. A prior packet can
preload every field which the later packet appears to have printed.

## Structural preloaded-packet counterexample

Let `e =β K`, and let `x_w` be any closed fixed input at `e`. Put

```
x_r = F_e^(w-r)(x_w)       (r < w).
```

Then `F_e(x_r) =β x_r`. Consequently the front produced by an approved row
at index `r` would have the literal shape

```
F_e^(r+1)(x_r) = F_e^(w+1)(x_w).
```

The two presentations have the same protected roots at every relative
address. No residual tag or free-delivery square can say that the first
`w+1` roots came from the row at `w` rather than from the row at `r` and its
preloaded input. The existing symbolic check uses `r=3`, `w=11`, eight
preloaded fields, and returns twelve identical roots.

The same construction can be nested through a sequence of earlier rows. A
diversion at each row can consume zero visible slack because it changes the
packet boundary while preserving the literal field chain. Thus a cumulative
sum of `H-(L-1)` diversions has no lower bound from the current hypotheses.
The example is conditional on the indicated rows being admitted. It is an
adversarial structural counterexample, not a claim that the full self-
enumeration has already admitted these exact rows.

## Why the current gate does not repair this automatically

The print-floor argument says that a completed key-equivalent field has
height at least `L-1`. It does not say that the closed input of an earlier
packet has no protected `F_e` spine. Saturation also only bounds the semantic
height `a(x)` by `L`. A literal input may contain arbitrarily many field
roots while remaining β-equivalent to `P`, so semantic height does not count
the proposed provenance boundaries.

The documented index schedule gives a shortlex lower bound and special
padding for `p≤8`. For the relevant `p≥9` rows, it assigns the next index.
There is no established monotone relation between an input's number of
literal fields and the full record length, since source trees, budgets and
the target also contribute to that length. Therefore it does not currently
prove `r≥w` for the preloaded construction. An audit might add such a lemma,
but it is absent from the v2 assumptions.

## Erasure and pending keys

Field roots are closed zero-headed applications. Their selected wrappers can
be protected and persistent, yet residual ancestry is still many-to-one and
many-to-zero under β copying and erasure. A root copied from one closed input
can supply several marked roots, while an erased copy leaves no address to
trace. The neutral pair preserves the chosen wrapper once. It does not expose
the boundaries of nested fields inside that wrapper's closed payload.

For `e =β K`, the free-delivery result is a path from the observed closed pair
to a reduct of a literal packet. Until the key and pending raw indices have
been discharged, this is not a literal `F_e` root path. The front and back
need separate treatment. In particular `b(e)=R_e R_e` cannot be opened by the
defined free contractions, so provenance through a field obtained by opening
`b(e)` requires an additional ordinary residual argument.

## What survives

For one already identified marked spine, the remaining-length calculation is
sound. If a continuation has at least `L-1` protected roots after its first
diversion, at most `H-(L-1)` positions lie outside that chosen suffix. The
common masked endpoint and direct ordered-history marks can preserve actual
occurrences on that spine. They do not determine which approved packet or
which nested input supplied those roots.

To make the proposed diagonal route decisive, add one of the following
missing inputs and prove it for every earlier approved row:

1. a root-free certificate for each packet input, or
2. an index/record-length inequality forcing a packet carrying `d` protected
   input fields to have index at least the target row's index, or
3. a canonical least-packet residual map that survives copying and erasure.

Without one of these, the common switched chain remains a conditional local
count and does not close the delivery-provenance gap or Q001.

## Evidence and limits

Read `notes/resolution/heights.md` §§4–7, the H27-0423 handoff and square,
the v2 schedule, and the delivery review. Replayed
`delivery/switch.py` with Python 3.12.5. Output was
`{'r': 3, 'w': 11, 'preloaded': 8, 'roots': 12, 'same_syntax': True}`.
No repository files, formal declarations, installation materialization,
external writes or branch changes were made.

## Follow-up on `central/tail.md`

The precise existential statement in `tail.md` changes the verdict on the
counterexample above. A change of spelling with the same marked wrapper is
explicitly **not** a diversion. The preloaded presentation

```
F_e^(r+1)(F_e^(w-r)(x_w)) = F_e^(w+1)(x_w)
```

therefore follows the agreeing branch and is absorbed into the final,
unconstrained residual input `x_w`. It does not refute the tail descent. A
claim that those rows are actually installed would additionally need distinct
valid shortlex records and their full literal lengths. The symbolic switch
alone does not establish that, and the tail theorem does not require it.

The abstract theorem `PaidTail.descend` is sound and passed a fresh Lean
recheck. Given its `OneMove` premise, every genuine different marked wrapper
consumes `u ≥ 1` fields, so repeated diversions on that one specified pair of
reductions have total discarded prefix `D ≤ H-(L-1)`. Later free work inside
the selected child does not change the already marked outer fields. This is a
real conditional advance over my earlier provenance objection.

What remains is the lambda-calculus instantiation of `OneMove`, rather than
the induction itself. At every first different marked wrapper, the proof must
show that the chosen side is a genuine print, that its closed child has a
free continuation to a specific approved packet with key `β K`, and that the
marked child survives copying or erasure. The back case also needs its stated
head-form argument because `b(e)=R_e R_e` is not free-openable. Pending keys
and raw indices must be discharged before calling the child a literal
`F_e` field.

Thus the updated verdict is **PASS for the scoped existential descent,
PENDING for its actual v2 instantiation and for the global exclusion**. The
descent ends with one packet prefix plus an unconstrained residual `x_w`; it
does not prove that the repeated nonfree events lie on the literal packet
prefix. Events hiding in that residual remain the principal unresolved case.
