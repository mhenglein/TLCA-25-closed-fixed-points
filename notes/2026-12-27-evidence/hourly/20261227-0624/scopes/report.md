# Boundary soundness of the semantic-label reset

## Verdict

The proposed reset is **not sound from the word-level factorization alone**.
If `f` is only a prefix found in `Via` for the two words, and `z` is only a
fresh-U number, choosing new outer environments can make the two words look
compatible but does not establish that the `R`/`A` operator-and-argument
payloads came from the same physical call. In particular, the predecessor
host `u_(k-1)` is a different physical source tree; a matching route does not
identify its source occurrence with the `z` occurrence in the `u_k` host.

There is a sound **conditional** statement. Once the route is represented by
one surviving physical slot with a declared source scope, term, and history,
and the initial/final words satisfy the ledger invariant (`Fit`), one closing
environment `rho` transports the whole payload to both alpha and beta views.
This is the result formalized in the private `central/Common.lean` theorem
`coupled`, together with the payload tile in `central/Tile.lean`: the
operator lambda and argument must be carried as open terms and compared modulo
open beta after every lift, rename, and substitution. It is not a theorem that
the current `Via` factorization supplies the required physical slot
correspondence between `z` and the predecessor node `t`.

## The exact boundary

For a source position use a record of the form

```text
Source = (scope, term : T scope, history : Bundle scope)
```

and let its ledger entry mean that there exists one
`rho : scope -> Closed` with

```text
v = val (sub rho term)
p = boxMap (sv rho) history.
```

The `coupled` theorem takes an actual `At` witness for the selected source
node and an explicit word split

```text
w = a ++ slot z v p :: b.
```

Under `Fit (ledger src)`, it obtains one `rho` and uses that same `rho` in
both `view alpha` and `view beta`. Thus the semantic label reset is sound for
one actual physical occurrence, including the inherited payload words, rather
than merely for the unlabelled route. The theorem also preserves the prefix
stack condition (`scan [q] a = v :: tail`), so the argument is a projection
statement, not an appeal to arbitrary confluence.

The scope is essential. “`U` and `u_k` are closed” does not imply that every
subterm `z` is closed in isolation. If the inherited word for `z` mentions
enclosing variables, `scope` must be the full binder context of that source
occurrence (with the corresponding de Bruijn lifts). Treating such a `z` as
`scope = Empty`, or selecting one `rho` independently per view, silently
changes the question and can change the payload.

## Four falsification/repair attempts

### 1. Bare `Via` factorization

`Via` and the live reset facts from H27-0423 identify a route shape and a
fresh number in a word. They do not expose a source term, its scope, or its
history. Therefore they cannot imply the ledger equation or identify the
operator/argument pair at the route's `R`/`A` brackets. A same-shaped route on
the beta side may be an inherited projection from `B_(k-1)`, not the same
physical U occurrence.

**Result:** fails as a proof of semantic compatibility. Repair by adding an
`At`/residual identity witness and a `Fit` ledger to the selected route. The
first required theorem is a residual-square map carrying `slot z` to the
predecessor slot `slot t` while preserving `Source.term` and `Source.history`
after one common context transport.

### 2. Equal endpoint syntax or route colors

The copied-source experiment in
`20261227-0624/copied/report.md` gives a closed source `S` copied into two
descendants and called with distinct closed arguments `I` and `K2`. Both
marked descendants survive with the same `R/A` route shape and identical
endpoint syntax `C C`, but their actual call lists remain `[I]` and `[K2]`.
The source is closed, so this is not an exterior-variable artifact.

**Result:** endpoint syntax and canonical colors do not yield a common
argument list. This does not refute one-environment transport for one chosen
lineage; it refutes merging distinct physical copies. Repair by quantifying
per selected lineage and retaining copy identity in the route witness.

### 3. Literal R/A payload comparison

The payload tile in `20261227-0624/tile/report.md` checks the needed algebra
when each `R`/`A` carries `(operator lambda, argument)` as terms in the same
open context. Raw syntax is not stable: binder renaming or an outer
substitution changes the literal pair even when the two residual events are
the same. Capture-avoiding `ren`, `sub`, and open-beta quotienting repair this
representation issue.

**Result:** conditional pass for payload transport, with no new support for
the missing physical `z <-> t` correspondence. The payload theorem must be
used only after the selected residual lineage has been established.

### 4. “New outer environments” at the predecessor

Picking a new environment on the predecessor side can close inherited
variables, but it is existentially unconstrained unless it is the image of the
same source environment under the actual residual map. It can therefore prove
only that each side has *some* admissible word, not that the two sides carry
the same semantic call. This is especially dangerous at a reset boundary,
where `u_(k-1)` and `u_k` have different physical trees and the inherited
history may mention exterior variables.

**Result:** unsound without a commutative residual square. Repair by requiring
one `rho` at the common source slot and proving that predecessor substitution
is its transported image; otherwise keep separate alpha/beta witnesses and
leave the semantic matching claim open.

## Minimal theorem needed to use the reset

To upgrade the current word-level reset, prove the following for the *actual*
paid route, not for an arbitrary route with the same colors:

1. The factor through `z` selects a surviving physical slot in the direct
   `u_k` host, with its source scope, term, and full R/A history.
2. The selected predecessor projection contains a corresponding surviving
   slot `t`, and the two slots are related by the same residual map (not just
   by equal numbers, equal endpoint syntax, or equal route colors).
3. The source term and history at `t` are the alpha/beta transport of those at
   `z` in one common open context. The same context transport is applied to
   every R/A operator and argument payload.
4. The ledger `Fit` invariant holds before the route and is preserved by each
   selected step, including copying and erasure. Only then may `coupled` be
   instantiated to obtain one closing `rho` and matching colored prefixes.

If (2) or (3) is unavailable, the correct conclusion is **UNKNOWN**, not a
semantic reset lemma. The current formal tile closes the local transport once
these premises are supplied, but it does not manufacture them from `Via`.

## Evidence and limits

Read-only evidence used: H27-0423 `central/interfaces.md` and `central/live.md`,
H27-0524 `central/direct.md`, the copied-source counterexample, the rich
payload tile report, and the private `central/Common.lean`/`central/Tile.lean`
scratch proofs. No repository files, branches, publication files, external
systems, or builds were changed in this scope. This report does not claim a
global solution, separation, coverage, or a solved residual `x_w` branch.

## Release

The scope is complete and released. Ownership of this investigation is
explicitly released at 2026-12-27 06:24 UTC; no paths outside this new
`scopes/` report are retained.
