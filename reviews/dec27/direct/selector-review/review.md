# Selector review

Session D26-2108/S. Read-only review at repository `main` HEAD
`779e9762f19ac47d5ebc4315a6453ad8c396325a`. I read `AGENTS.md`, then
`research/problem.md`, `STATE.md`, `research/INDEX.md`, `research/registry.json`,
the relevant C027 record, B2 `report.md` and `v2.md`,
`notes/resolution/padded-minimum.md`, and §1 of
`notes/resolution/ordered-histories.md`. No build or repository check was run.

## Verdict

**PENDING / conditional.** I find no refutation of the local literal old-chain
observation, but the stated consequence for an arbitrary first switch into a
print is not established by the cited invariants.

The following restricted statement is sound in outline. Assume a genuine
minimum with `U = u₁`, `m = a(U)`, and explicitly assume `L >= m+3`. Since
`u₃` is a reduct of `U`, monotonicity gives `a(u₃) >= m`; hence the endpoint
of the three nested prescribed splits has at least three more old fields.
On a path that remains on the same live old residual, three `B B` starts are
therefore necessary. The literal schedule forces the `B M`/selector work for
opening 2 before opening 3. The marked `M` copied from the right `B` at
opening 1 is then consumed by that `B M`, and the ordered-word rules prepend
only residual prefixes. For a *surviving* residual this gives the claimed
suffix relation to a selected operator word of `D3` (and hence a finite set of
possible suffixes).

That is weaker than the requested global sentence. A height lower bound on the
`D3` endpoint does not itself show that the short route's first three changes
are projections of those three selected old starts. Confluence can join the
routes after an unselected short-side contraction, or at a print whose child
does not contain the old marked syntax. The ordered-word paragraph in
`padded-minimum.md` preserves the binder word of a selected contraction when
its residual survives; it does not prove either of the needed additions:

1. every prefix touching this marked `M` before the switch is on the selected
   `D3` ancestor chain (rather than an unselected contraction of the short
   reading), and
2. the mark/history is live through the first old-to-print switch and remains
   on the actual `D` continuation.

Without those two facts, “the mark survives further old openings” stops at the
switch. A print can erase or replace the old child, and a short-side operation
can copy/prefix the mark without its word being a suffix of a `D3` selected
operator word. The private finite selector control follows the exact old path
through two openings; it does not test this switch/liveness implication or an
independently generated raw payload. The qualification about not comparing to
raw labels is appropriate, but it does not supply the missing residual map.

There is also a numerical qualification: `L >= m+3` is not automatic from
“genuine minimum.” With `m = h+d` and `L = h+i+2`, it requires `i-d >= 1`.
If `i-d = 0`, the stated argument gives only `L = m+2` and cannot force three
starts. The phrase “the first M” should likewise designate one live residual
occurrence; the old `B B` substitution creates copies, so syntax alone does
not identify a unique marked occurrence.

## Required repair for a positive verdict

State and prove a marked-residual lemma for the designated common rectangle:
for every first switch continuation, a live residual of the opening-1 right
`B` is traced through the opening-2 `B M`, every prefix on its ancestry is
accounted for by a selected `D3` contraction (or proved to be a suffix of that
operator word), and the first switch preserves that history on the actual
`D` label. Under that lemma, plus `L >= m+3` and a specified occurrence, the
finite-suffix charge follows. Without it, this is a useful local selector
constraint but not a charge consequence and does not close B2's unresolved
`(*)` or the separation question.

## Release

I release this review and every path under
`TLCA-25-swarm-live-direct/selector-review/` to the parent coordinator. I
retain no ownership, approvals, or follow-up work. No repository files,
branches, issues, or public records were changed.
