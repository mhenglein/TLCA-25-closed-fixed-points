# H27-0624 adjacent-block bridge audit

## Question

Fix the original v2 marked comparison through `d < r`.  Let one old-line
canonical block be the nine events

```
BB, BM, i, l, d, j, r, s, BB.
```

The final `BB` is the first activation of the next field.  The proposed bridge
would say that this next first-round binder is always a physical site `z` in
`U`, directly selected by `A₁`, with `beta_z` exactly the singleton word for
the `x` lambda selected by `A₀`, and with `alpha_z` retaining every record from
the preceding block.  I checked this against the residual rules in
`shift.md`, `diagonal.md`, `direct.md`, and the payload ledger in
`0624/central/tile.md`.

## Verdict

The bridge is **not implied** by the present marked-grid hypotheses.  Its
strongest unconditional form is `UNKNOWN`, pending an additional
occurrence-sensitive residual theorem.  The first-round next `BB` is a
persistent copy created by the original `BB` substitution at the `x x` arm of

```
B = lambda x. x M x D I (x x),   P = B B.
```

It is not a residual of the immediately preceding `s` firing.  The canonical
syntax can therefore continue from a source selected in the first event while
the last event acts in the decoder branch.  Syntactic continuation of the old
line does not identify residual ancestry.

The residual rules permit three further possibilities which the proposed
bridge excludes without a premise.

* The next `BB` can be a copy of a surviving selected source in an argument.
  The copied occurrence receives the insertion prefix and a lifted word.
  It need not have the same source scope as the preceding `s` event.
* A selected source can be erased or cancelled in the residual square.  A
  newly exposed redex made by putting a lambda against an application has no
  `A₀` source under the current projection convention.
* Work in an intervening ancestor can prefix, copy, or erase the whole host.
  It preserves a residual source only when the exact physical occurrence is
  tracked.  Equal endpoint syntax and equal bracket shapes do not provide
  that identity.

Consequently, even when a physical `z` is found, the current result gives no
  reason that its `beta_z` is a singleton.  The B-side route can carry its own
  selected brackets up to depth `q`.  The singleton fact appears only in the
  special `useful.py` control, where one deliberately chosen inner-left node
  has `wordB == (num,)`.  `graph.md` explicitly treats that as a finite reset
  control and says it is not a fact for a general approval.

## Local canonical control

I ran the existing independent `padded_minimum` reducer on the actual
canonical `candidate(0)` path.  After the eight rounds ending at `s`, I fired
the next head redex.  The output was

```
canonical-block PASS rounds=8 next_head 000 next_payload_counts
{'A': 5, 'R': 11, 'leaf': 33}
```

Thus the first next-block binder in the canonical local history carries a
non-singleton inherited word with five `A` and eleven `R` constructors.  This
is not a full A₀/B₀ installation run, so it does not by itself refute the
special statement about `beta_z`.  It does refute the stronger inference that
the next binder's history is automatically the singleton selected lambda or
that the preceding block's final event determines its provenance.

## What survives as a valid conditional statement

For a first-round next-block activation, one may conclude the desired result
only after supplying all of the following as explicit premises.

1. A concrete `At` witness identifies one surviving physical slot `z` in the
   direct `u₁`/`U` host, and the next redex is the residual of that occurrence
   rather than a fresh redex or a copied sibling.
2. The residual square from `A₀` to `A₁` identifies the same slot and its
   application-to-lambda edge.  The edge has to survive cancellation and
   erasure, with the selected round recorded.
3. The B-side ledger for that very slot proves
   `beta_z = [x-lambda]` as a complete word.  This is a new singleton lemma,
   not a consequence of `Via` or of an empty matching response.
4. The alpha history is the ordered transport of the particular prior events
   along that same occurrence.  If any event was copied, the proof must state
   which copy and transport its full payload under lifting, renaming and
   substitution.

Under these premises, `RecordCall.coupled` in `central/Common.lean` applies
with one closing substitution for the whole slot and both views.  It proves
simultaneous transport of the operator and argument payloads.  It does not
manufacture the slot correspondence, prove singleton `beta_z`, or identify
histories across two copies.

## Non-immediate next activations

If the next canonical activation is separated from the prior block by one or
more selected steps, the same statement weakens further.  A fixed residual
lineage gives one transported history under its own closing map `rho_i`.  Two
copies may use different `rho_i`, and an erased or newly created redex has no
lineage at all.  The existing copied-source control (`copied/copy_arguments.py`)
already shows one source occurrence feeding two calls with different closed
arguments while the endpoint syntax and route shape agree.  Therefore no
generalization may reuse one `z`, one `rho`, or one singleton B-word across
the intervening steps without an occurrence map and a `Fit` ledger.

The remaining useful target is an explicit adjacent-block residual theorem
for the actual v2 grid.  It must prove source identity and the singleton B-side
word before using the nine-event payload table.  Until that theorem is proved,
the cross-block bridge remains open and cannot be used to exclude the finite
case.

## Checks and release

* Read-only project records and the current private hourly reports were read.
* The local canonical control above passed under Python 3.12.5 using the
  existing `experiments/resolution/payments.py` and `padded_minimum.py`.
* No Lean file, repository file, branch, issue, or publication artifact was
  changed.  This report is the only retained path for this assignment.
* Scope released at 2026-12-27 06:50 UTC.  The global TLCA question remains
  `UNKNOWN`.

## Correction after narrowing the boundary

The preceding verdict used the independent terminal `P` which is present in
the `x x` arm of the initial `BB`.  That is outside the requested boundary.
The relevant old child is the one obtained by supplying `s` in `s s`, and the
comparison is specifically `D_d/S` against `D_(d+1)/S`.  The local control
above must therefore not be read as a counterexample to this restricted
claim.

Under the narrower premises, the first-round bridge does hold for one fixed
pasted occurrence, with an important qualification about what “singleton”
means.

* The first-round selected redex in the old child is a selected residual by
  assumption.  Row projection supplies its selected ancestor in `A₁`, and
  the `A₁` row itself is the residual of the `A₀` first row across `B₀`.
  Inducting over the actual residual squares gives one physical source `z` in
  `U` for that occurrence.  This uses `S` first and then the prescribed
  projected blocks.  It does not identify the next redex with the preceding
  `s` redex.
* The application-to-immediate-lambda edge is preserved through this first-row
  projection.  A selected ancestor can prefix the application, and external
  substitution can change the lambda body, but neither operation inserts an
  `R` or `A` bracket between the application and its immediate operator
  lambda.  Since the source lambda in the fresh `x` labeling has a singleton
  number word, the B-side word at this binder is the transported singleton
  `beta_z = sv(rho)([x-lambda])`.  It is a singleton **word modulo the
  transported open class**, not necessarily an unchanged raw closed term.
  The old child being closed, linear, and never supplied is the boundary fact
  that rules out an additional B-side copy or prefix there.
* The A-side word is different.  Following the same occurrence through the
  old line, each prior canonical firing on that line contributes its actual
  `R`/`A` emission.  The permanent old wrapper and the `s`-supply preserve the
  chosen occurrence once.  Therefore `alpha_z` is the simultaneous transport
  of the nested records from the preceding block, including the operator and
  argument payloads.  This statement concerns the selected old-line
  occurrence only.  It does not apply to the independent terminal, an erased
  sibling, or a fresh redex made by a substitution.

The corrected local conclusion is thus

```
selected first-round binder in the supplied old P
  -> one residual physical z in U
  -> beta_z is a transported singleton source-lambda word
  -> alpha_z carries the prior old-line emissions under one occurrence map.
```

The formal payload ledger in `central/Common.lean` can consume this as an
`At` plus `Fit` witness and then supplies one closing substitution shared by
the alpha and beta views.  It still does not prove the physical `At` witness
from an unlabelled route, so the bridge is conditional on the row-projection
and permanence hypotheses above.

For a non-immediate next activation, the same induction works only while a
particular residual lineage is named.  Each copied lineage can have its own
closing map, and erasure or newly created redexes have no source.  Thus the
correct generalization keeps a separate `z` and `rho_i` per surviving
occurrence.  It cannot reuse the singleton B-word across unrelated copies.

This correction supersedes the earlier broad statement for the supplied-old-P
boundary while retaining the global status `UNKNOWN`.  No repository or
external state was changed.  The adjacent scope is released after this
correction at 2026-12-27 06:55 UTC.
