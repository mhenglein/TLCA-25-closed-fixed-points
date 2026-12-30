# H27-0828 trace audit of activation/cost

Base checked: `2d6fe3160a8816a06a16f183d0a870122a509a89`. Scope was the
private notes `central/activation.md`, `central/cost.md`, and the assumptions
they cite. No repository files, branches, builds, or external writes were
used.

## Verdict

`PENDING`, with a real unclosed quantifier. The index exclusion is valid only
after adding a metadata-aware lemma saying that an active payload has a clean
decorated path for **every** Wild annotation that can arrive at it. The current
dispatch argument establishes this only for boxes in the translated numeral
`N_j`. The activation note then uses it for a box at any position of a supplied
index, including the `E` component of `t = lambda d. d E N_j`.

That extension is not a harmless restatement. The dispatch proof explicitly
says that decorations on `E` are outside its claim. A box in `E` is selected by
the `t pi` guard and can be copied into the `G_E` computation. The proof gives
no path showing that such a box is crossed before the protected packet, nor an
induction that the selector/fold invariant covers it. The same issue appears
when a late index supply is traced into an already-active payload. Therefore
the sentence in activation part (B), “mark **any** one position in the
supplying `N` expression ... it still becomes Wild”, does not supply the
needed clean-path conclusion. “Wild” only records a reduction to a marked
normal pair. It does not imply that the controller clears every mark in the
pair's `E` component.

## Concrete stress case

Take a normal marked index whose `E` is `E' = lambda f g. Box_i((f pi pi)
(g pi pi))`, with the box below the lambda. Its `t pi` projection exposes this
marked `E'`. Applying `E'` as the `G` head yields a boxed application of the two
translated children. The box is not crossed merely by reducing inside that
application. This is exactly the kind of residual that the current dispatch
claim excludes from its premise, so the existing `Q/Go/Case/Clear` checks do
not establish a clean endpoint for this stress case. It may eventually be
cleared by a complete fold, but that is an additional theorem and the current
argument does not show that the relevant packet reaches that fold on the same
decorated path.

This is a proof gap rather than a verified counterexample to the final TLCA
claim. It also shows why ordinary erasure/confluence is insufficient by itself.
`Path.grid` joins paths from the same decorated source, but one needs a
region-local predicate preserved through all copies and late `N` substitutions.
The existing statement “active payload clears under all Wild assignments” is
precisely the missing predicate, not an established consequence of dispatch.

## Cost audit

The backward one-position trace and the `max(0,e-1)` accounting are sound
conditional on that missing protected-field bridge and on the earlier
one-component/packing comparison. Exterior duplication does not by itself add
cost. However, the assertion that a traced position “cannot enter” a late
supplied index invokes activation (B), so the lower bound is not unconditional.
If the supplied index can carry the stress residual above, the trace may enter
the argument and the claimed exterior-step cost exclusion has not been proved.

## Required repair

Prove one explicit theorem at the exact decorated cut: for every allowed
marked `t` reducing to `lambda d. d E N_j`, including arbitrary marks in `E`,
every active `Raw(C,t)` occurrence has a no-live-box path that reaches the
specified fold before either handler can retain the packet. Transport that
path through `Path.supplied` for each copy and show the protected S residual
is the same physical occurrence. Alternatively restrict the invariant to
marks in `N_j` and separately prove that late supplies cannot place a marked
`E` inside an active payload. Until one of these is written and checked, the
index alternative and the cost bound remain conditional.

Evidence consulted: `research/problem.md`, `STATE.md`, `research/INDEX.md`,
`research/registry.json` (Q001/C027), `notes/resolution/heights.md`,
`central/dispatch.md`, `central/activation.md`, `central/cost.md`, and the
independent pending-index/fold-trace follow-ups in this hourly folder.
