# Checks on the cover argument

26 December 2026. [Research scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8096242671) ·
[Integration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8096246324) ·
[Lean inputs and replay commands](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8096326578).
Base [82ec497](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/82ec497d8c5b5fe8836288729c703ed6fd914893).
Ordinary argument in [the walk theorem](../notes/resolution/nonfixed-walk.md)
and [its application](../notes/resolution/root-cover.md).

## What was challenged

The original argument grouped moving owners at each later mark.
One shared owner need not determine the group. In particular there
need not be a single partition of the owners. The present proof
instead takes paired **visible uses** at the end of their own
block, then recovers the groups in birth order. A whole activation
is an actual list of lookups. A different such list at the same
owners can be selected later.

Four independent Astra 6.3 checks recorded a first verdict before
looking at one another's findings. Their scopes were the local
group equations, the special cuts and infinite path, literal
comparisons intended to break the argument, and the two passages
between closed and open terms. They supported these implications
under the stated inputs with the following qualifications.

* A block can end on a lookup. Take the cut **after its last
  event**. The first push and last pop of a group give different
  cuts, possibly with nonempty stacks. Only the waits selected
  across the cut must be complete.
* The prefixes crossing these two cuts give the exact change
  formula. For a lookup still ahead in the same block the older
  transfer would interlace the one witnessing the cut. This
  explains both zero terms in that case.
* Inheritance concerns the specific activation before loss.
  The other child of a branch must meet an actual vertex of the
  chosen path. Apply inheritance between sampled first cuts at
  the first loss, even if intermediate vertices were skipped.
  This avoids a separate constancy claim for infinitely many bits.
* A common reduct may contain calls of one color inside tags of
  the other color. In the two readings keep the head and activity
  tests. Equating the two resulting open terms by β just from
  outermost cuts would be unjustified. For the collision argument
  one comparison suffices. No agreement of residual grids inside
  independently reduced labels is needed.

The combined proof obtains arbitrarily late varying moving owners
by projecting the escaping marks along the first reduction. It
counts a marked variable on its reference **before** lookup.
Deleting the marked event leaves a cut in the projected walk,
and the descending equations still recover the surviving bits.
No lower bound on the number of survivors of one contraction
is required.

## Review of the combined proof

A separate reader recorded a verdict on [309c4b0](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/309c4b06edf2a81e2188dc51ea9b68f262c769af)
before reading the four checks or the new experiment. The reader
found no gap in either ordinary implication under the cited walk
and transfer results. The short summary now spells out both
hypotheses on the labels. Syntactically different labels with the
same β class would give no information. For F = I no positive
power has a cover.

The reader tested projection independently by climbing lexical
ancestry on finite prefixes. There were 111 literal steps and
7,363 cuts. Of 889 deleted events, 614 had a nonempty surviving
selection. All 1,661 suffix-boundary tests passed. One negative
control starts from ((λx.x) I) z with I = λx.x. Deleting the
outer push, pop and lookup while its push is pending at the
inner lookup changes the surviving selection at the last cut
from empty to the inner lookup. This is why the proof uses the
condition on pending slots in addition to deleting entire bundles.

An accompanying Lean check (`DeletedCut.agree`) derives agreement
at a cut from the two equations, forward dependencies and the
transport of the truncated rows of surviving lookups. The input
does not suppose survival of the event at the cut. It does assume
row transport. The local runs used Python 3.12.5 with assertions
and, from formal/ with the review input on stdin,

    LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin

The input SHA-256 digests are
`ae9965a5a19ba6a4bf7edd8489187e5d212052edc817ed5b46ea1bd12ba3c30f`
for lexical.py and
`766ea58e44d547839c1e34e57bc15b627c081dba4ea570287f7ab48542cafc41`
for Projection.lean. These two extra reviewer inputs are local.

## Literal controls

From the repository root with Python 3.12.5 and assertions enabled,

    python3.12 -IB experiments/resolution/walk_cuts.py

The [program](../experiments/resolution/walk_cuts.py) uses no external
data or randomness. A 500-visit guard raises an error. It checks
a fresh walk after every literal β step, including the marks
at projected cuts. It compares stamped copies with the backward
pending-slot calculation. It builds activations at use blocks
and compares them with components in birth order, enumerating
paths separately from the bit differences.

* 15 finite comparisons, 659 visits, 47,503 instances of the
  cut identity, 150 special cuts including 4 under pending frames,
  75 groups and 58 edges. All 191 path counts between groups in
  different blocks passed. There were 52 inheritance tests with
  51 losses at the next first cut.
* In one example owner 0 occurs in both {0,4} and {0,2,4,6}.
  Another has two different activations of {0,4}. In a third,
  the bits of an earlier group A at q(P), q(Q), r(Q) are 1,1,0.
  The change to r(Q) goes through a sibling supplying Q.
  A separate 14-visit control has individual jumps +1 and −1.
* The independent literal implementation in review used 336
  finite comparisons varying the number of arguments, two
  particular slots and the number of calls. It found 1,344
  changes at a final empty-stack lookup. Its initial normalizer
  missed a redex exposed by reducing the operator. Comparing both
  projected terms caught that error. This was an additional local
  test, outside the checked-in replay.

These finite controls show that the exceptions matter. They
cannot certify an infinite walk, its impossibility or the total
number of solutions.

## Lean scope

The [six exact external inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8096326578)
were retrieved again, checked against their SHA-256 digests and
replayed from the unchanged formal tree
`8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. Lean 4.33.1 with
warnings as errors passed. The reported declarations use only
subsets of propext, Classical.choice and Quot.sound.

* Cross assumes the finite cutoff equations. Prefix assumes
  nesting of a single selected list. Bits assumes paired drops
  and pointwise order. A preliminary last-change test incorrectly
  used a rise. The correct last **drop** of the earlier bit must
  be followed by a drop of the later bit.
* Ray proves inconsistency from the graph laws and the signed
  two-cut recurrence of §7. In particular it derives the common
  descendant, including the descending minimum argument. It assumes
  the supply and thinning laws, the base and single-edge inheritance
  implications, and the recurrence. The graph of all increasing
  pairs of naturals supplies a positive control for the laws
  without that recurrence.
* Tags and Root use the project term type. They check the effect
  of editing mixed calls, preservation of the two observations,
  and the final inference of activity from the two partial tests,
  given the edit comparisons and restoration hypotheses. They
  do not construct the cuts of the histories.

The machine projections, derivation of the graph laws from the
walk, application to marked histories and transfer to the equation
system are ordinary proofs. The Lean checks do not certify the
complete result. The next question is the count of **all** closed
tuples of the system, including inequivalent solutions with
identical finite observations.
