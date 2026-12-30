# q=0 tagged-word review (provisional)

`qzero.md` was not present in the shared scratch tree when checked; this
review is against the proposed argument in the handoff message and the word
transport rules in `notes/resolution/padded-minimum.md`.

## Promising part

At q=0, the residual grid has `u_(j+1) = u_j`, so a stationary old input is
available for all j.  A genuine written firing can be named before the step
and transported through the full residual family.  If its result-root R-word
is protected and every selected old start has a distinct source lineage, then
the proposed counting contradiction is valid: each i>=2 supplies a distinct
node of the finite `u_j`, while j can be chosen larger than `|u_j|`.

## Initial concern and the stationary repair

That was a real gap in the short handoff version: residual exchange alone
does not prove that a label is a **top-level** `R[l_i]` on a distinct node of
`u_j`.  Root words can be copied, prefixed, or nested, and a bare inequality
`mass(W) < mass(l_2)` would not by itself rule out a later top-level sibling.

`central/stationary.md` now supplies the missing controls.  It states the
word-transport invariant that a node word is carried as a contiguous whole,
copied/erased, or embedded inside a bracket, and an embedded bracket cannot
re-emerge at top level.  It also protects the old B B root and proves that all
later top-level R work is inside its fixed suffix W.  Consequently the tagged
`R[l_k]` is the last top-level R above the threshold `br(W)` at its host.
`central/Marker.lean` formalizes the remaining combinatorial step: one
`lastHeavy` value per host plus strict distinct `br(l_k)` values gives
`t_j-1 ≤ |u_j|`, even if the reading copies one host many times.  This closes
the possible `R[l_i] R[l_h] W` collision: such a host could decode only its
last heavy value, not both origins.

For a fully self-contained ordinary proof, the protected-start invariant
should be stated for every two selected old starts whose endpoint roots
project to one source node:

1. either they are the same residual start, or the later start is strictly
   inside the earlier protected B B body, hence its R-word lies inside W;
2. an outside copy/erasure cannot turn two distinct start lineages into one
   source node while preserving both protected endpoints; and
3. the word order is a numeric bracket-mass order, not merely a strict prefix
   or lexical order, so `l_i > W` really contradicts nesting in W.

The stationary proof’s remaining readback obligations are:

1. the protected B B root really survives the full `D_j/S` projection and
   no later **top-level** R bracket of charge above `br(W)` can be introduced
   outside W;
2. `br(l₂)>br(W)` and strict growth of `br(l_k)` hold for the actual selected
   starts, not just for the canonical written schedule; and
3. the tagged ancestor lies inside `u_j`, rather than in the surrounding
   D_j context, after copies/erasures under binders.

The text gives ordinary residual arguments for all three (fresh bit at the
written firing, protected child under the neutral pair, and the matched old
children), but `Marker.lean` assumes them as `origin`/`right-light` inputs; it
does not formalize the lambda residual transport itself.  This is now a
clearly stated ordinary-proof dependency, not the earlier word-collision
objection.

The provenance sentence “final root is under j matched old children and
protected” should therefore be presented as that residual-lineage lemma.  A
marked written result may be copied into an operand or nested under a later
R/A bracket; the cube preserves the mark, while the word-transport invariant
is what preserves the needed top-level status.  The earlier padded-minimum
warning about an operand arriving from an outside substitution is the relevant
control.

## Revised verdict

With the full stationary proof and its `lastHeavy` host lemma, the q=0 test is
**PASS, conditional on the three stated residual/protection facts**.  The
earlier provisional “top-level concatenation” objection is discharged by the
last-heavy decoding; the remaining work is only to write/read back those
lambda residual facts at the scope claimed.  This is not a Lean proof of the
overall project result, and it still says nothing about growing nonstationary
inputs.
