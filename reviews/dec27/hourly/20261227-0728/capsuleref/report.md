# H27-0728 / #150 — independent capsule-reference review

**Base:** `2d6fe3160a8816a06a16f183d0a870122a509a89`
**Scope:** private review of the proposed second-sort live binder/tag construction.
**Verdict:** **conditional local pass; global claim not established (UNKNOWN, with a concrete missing invariant).**

## Question and conclusion

For one named old-line occurrence, an external annotation can be carried through
the displayed `BB, BM, i, l, d` prefix.  The 0728 `twins/canonical_marker.py`
probe reports a tagged binder at each of those cuts and a tagged bracket at its
endpoint.  This supports the intended local transport intuition.

It does **not** show that every actual `BB` at the final corner is individually
bound to its selected predecessor, nor that the same parent/reference survives a
competing recomputed path.  The proposed construction therefore cannot be used
as a proof of the #150 obstruction without strengthening the state and proving a
new residual theorem.

## Four adversarial checks

### 1. Fixed old-line replay — supports only a local statement

With the marker placed on the immediate lambda of the selected left `B` in the
literal old `s s` supply, the finite replay keeps the marker through
`BB -> BM -> i -> l -> d`.  This is useful evidence for a *single selected
occurrence*.  It does not identify the next `BB` after `s` with that occurrence:
that redex is freshly exposed by substitution, and the independent `x x` in the
body of `B` remains available.  The replay has deliberately excluded that
unselected occurrence.

### 2. Operator crossing — the stated transition system is incomplete

`central/Hit.lean` has `Hit.fire` for an untagged `lam`, and `Hit.relay` for a
tag on the operand.  There is no rule for a tagged lambda used as the operator,
such as `Hit (tag b (lam body)) n ...`.  Thus the sentence “the binder itself
used as operator becomes broken” is not a harmless annotation detail: it is the
point at which the selected chain can stop.  A `fireTagged`/operator-crossing
rule must specify exactly whether the tag is copied to the result, to every
inserted argument root, and/or recorded as broken.  It must then satisfy the
capture-avoiding substitution and renaming equations in `Box.lean`, and the
`Hit.more`/`Step.diamond` cases.  `Right.lean` proves rank preservation for the
current rules; it does not discharge this missing operator rule.

If the “binder” is real lambda syntax rather than an external `D` decoration,
wrapping the whole application changes the redex tree and can change the
selected beta path.  If it is external metadata, all transition cases above are
obligations, not consequences of ordinary beta reduction.

### 3. Copies and references — ancestry is not a unique predecessor

Copying a marked source into two calls gives both copies the same parent tag but
can give them different arguments and different payloads.  The 0624
`copied/report.md` control has one marked source copied into calls with `I` and
`K₂`; the endpoint/routing observation can agree while the actual payloads are
not beta-equivalent.  Hence “parent tags distinguish copied ancestors” is false
unless a tag also carries an occurrence/branch path and the proof tracks that
path through every copy and erasure.

Copying to *all* argument insertions is safe as taint, but over-approximates: it
also marks unrelated residuals (including the independent `x x` line).  A list of
prior head tags records ancestry, not which copied child is the selected old-line
child.  The final claim needs a chosen branch identity plus a coverage theorem
that every actual `BB` under consideration lies on that branch.

### 4. Recomputed competing path — bare confluence is too weak

The current `central/Grid.lean` results `Step.diamond` and `Path.grid` produce an
**existential** common endpoint for decorated paths.  They do not provide a
bijection between copied tag occurrences, nor do they say that the tag selected
on one path is the tag at the corresponding redex on the other.  Cancellation can
erase a tagged branch; a different reduction order can copy it before the
cancellation.  Therefore recomputing a competing path after inserting tags can
change the tag forest while preserving the unannotated beta endpoint.

The required theorem is an annotated diamond/rectangle with an explicit partial
residual map (including copy multiplicity, erasure, projections already done,
and the operator-crossing rule), followed by a proof that the selected old-line
branch is in its domain at every written cut.  `Step.diamond`/`Path.grid` alone
cannot supply that identity.

## Required repair before relying on this route

1. Define tags as external metadata with an occurrence path (not merely a parent
   list), and define `broken`/operator crossing.
2. Prove naturality under `rn` and `ps`, including all inserted roots and
   capture-avoiding lifts.
3. Prove a branch-aware residual/diamond lemma, not only equality of dropped
   terms.  State what happens to a tag under duplication, cancellation, and a
   projection performed before the selected round.
4. Prove a final coverage statement: every *actual* final-corner `BB` is on a
   named selected branch, or explicitly restrict the conclusion to the named
   occurrence.  The latter is insufficient for the #150 finite-count claim.

Until these are supplied, the strongest justified result is the local old-line
transport through the tested prefix.  This review makes no repository edits,
builds, issue comments, pushes, or external writes.  Scope released at
2026-12-27 07:49 London.
