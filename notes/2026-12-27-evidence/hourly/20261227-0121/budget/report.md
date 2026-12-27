# H27-0121 / Budget27 — actual V endpoint cut

27 December 2026. Private, read-only subtask for the coordinator. Base
`2d6fe3160a8816a06a16f183d0a870122a509a89`; formal tree
`8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`.

## Question and route

The question was whether B2 tests 1–3 can force the first disagreement on the
*actual* reading (V) of (U=u_1) propagated from a shortest (x) through
(B_0), when (V) is allowed to be nonminimal. I used the following notation:

* h = a(x), L = h + i + 2, and m′ = h + b is the depth of the supplied
  reading (V);
* m = h + d is the least depth at U, with d ≤ b ≤ ceil(q/8);
* p is the written left-arm budget and q the B₀ (short-arm)
  budget;
* G = ∏ₜ(4aₜ + 1), with aₜ the application counts of the written
  left sources; (a_T) is the application count of the record endpoint (T).

Route: (1) replay the first-disagreement calculation without changing (V);
(2) try a common-endpoint/noncrossing proof on the same selected sites;
(3) try provenance-coloured weights; (4) try Church–Rosser continuation to
recover a clean endpoint; and (5) state the exact extra clean-edge hypothesis
under which the original B2 proof would work without repair.

## Verdict

**Endpoint shortcut not established; the cube route is conditionally viable;
Q001 and separation remain UNKNOWN.**

1. The *local first-mismatch arithmetic* from B2 test 1 can be stated for the
   actual (V), provided (V) is a valid reading and the residual tiles are
   fixed. For a first short-side mismatch at site (r), with (t) prescribed
   old starts on the selected chain,

   `t ≥ r + i + 1 − b` and `8(t − 1) + 1 + lost ≤ r p`.                 (1)

   The older `t ≥ r + i + 1 − d` is valid only for a least reading (b = d);
   replacing d by b is necessary for a nonminimal V. If
   `i + 1 > b` (as supplied by the indexed gate), (1) forces `t > 0`.

2. Tests 2–3 cannot currently turn that local statement into a first
   disagreement for arbitrary V. The repair U →* W →* V′ changes
   the selected reading. The universal-loops cube gives endpoint equivalence
   and transfers genuinely old labels, but it does not identify a literal
   right edge at V with a unique live residual at V′, nor does it preserve the
   least-eligibility certificate. Those are the missing facts.

3. Keeping (V) and using endpoint comparison does not fix this. A visible
   (BB) may have its right (B) introduced by an outside substitution. The
   pure-β control

   `(λv.F_K^d(Bv)) B → F_K^d(B B)`.                            (2)

   has exactly that shape. Reversing the path groups the complete outside
   suffix; a width (d+1) interval can contain the translate of a width (d)
   interval. Noncrossing forbids crossing, not containment. Thus the desired
   ``width at most one'' conclusion does not follow for the original V.

4. Provenance labels do not repair (2). They can say that the right (B) is
   an inserted copy, but the additive nonnegative pullback puts that insertion
   on the old operand edge. The two interval lists are then allowed to nest.
   A signed correction would be a new theorem: it is not the noncrossing lemma
   used by padded-minimum and would not preserve the monotone weight argument.

5. A clean-edge/residual-liveness lemma would suffice. It must say, for every
   selected old P = B B in the first m′ + 1 matched positions, that the
   exact right-B edge is a unique residual of the corresponding edge in U,
   is never created by an outside substitution, and survives to the common
   weighted endpoint on both arms. No such lemma is proved for an
   arbitrary reading V. Establishing it would be essentially the missing
   content of the least-eligible repair, just stated directly. The
   universal-loops cube supplies only the endpoint square, not this lemma.

Consequently: B2 test 1 survives as a conditional first-mismatch inequality
for (V); B2 tests 2–3 still need the repaired reading or a new clean-edge
theorem. The actual-(V) route is **not proved** under the current hypotheses.

## Attempt 1 — direct residual tiles on the original (V) (partial PASS)

Keep the original path U →* V and project the fixed (A₀, A₁, …)
tiles without any repair. If the first (r-1) short positions agree, the
same selected pair application survives on both arms, and the long arm has
the one-position shift described in B2 test 1. This part uses no right-edge
argument and no choice of a new source.

At a first mismatch the prescribed side is a print, whose child depth is

`m′ + t − r = h + b + t − r`.

The print floor is `L − 1 = h + i + 1`, hence the first inequality in (1). The
serial supply clock is unchanged: one old opening costs the initial round,
then seven compulsory spine actions before the next start, giving the second
inequality in (1). The assumptions needed here are:

* V really is a reading with all earlier old slots retained;
* the selected (Aⱼ/Bⱼ) residual rectangles are fixed before the comparison;
* the mismatch is a print on the prescribed side, rather than an untracked
  change of representative; and
* `i + 1 > b` (the actual gate gives much more than this).

This establishes only a necessary condition for a first switch. It does not
rule out all (m'+1) matches.

## Attempt 2 — join (V) and the prescribed endpoint, then use noncrossing (FAIL)

The no-switch branch would need the two paths to reach one weighted endpoint
with the (m'+1) selected old sites marked. At the final child, the short arm
has one extra old opening, so the two lists above the selected right edge
should be identical and offset by one. A width greater than one would then
cross its translate.

For (2), however, the visible right (B) in (BB) is the argument supplied
to (v), not a residual of a (B) edge already present in the source. When
the path is reversed, the external supply carries the entire suffix. The
short interval can therefore contain the long translated interval. This is a
strictly allowed noncrossing configuration, so the contradiction does not
start.

The control is not claimed to be an accepted/minimizing v2 record. It is a
pure-β counterexample to the generic inference “surviving visible (BB)
implies its current right binder was present on that edge earlier.” The v2
hypotheses supplied here contain no exclusion of this residual shape for an
arbitrary (x) or arbitrary reading (V). A separate v2-specific exclusion
would be needed before this route can be revived.

The existing finite control makes the obstruction concrete. Its compressed
source produces the following `(number of fields, source right depth)` values:

```text
[(1, 19), (4, 21), (16, 23), (32, 24)]
```

The 32-field case comes from the same outside-supply absorption mechanism;
the last right depth is 24. This is exactly why padded-minimum first repairs
the edge before applying the width argument.

## Attempt 3 — provenance-coloured/nonnegative weights (FAIL)

Mark the original (U)-edge with one colour and the supplied argument with a
second colour. The residual labels do preserve this information syntactically:
the right (B) in (2) is visibly an inserted copy. But the noncrossing proof
pulls endpoint widths backward by *summing* the widths through a substituted
body onto the old operand edge. Therefore the inserted copy contributes to the
same edge as the original marked use. The resulting intervals can be nested,
which is the exact width-(d+1)/translate-(d) control.

Assigning the inserted colour a negative value could cancel the outside unit,
but then the hypotheses used by noncrossing fail: weights are no longer
nonnegative, head increments are no longer monotone, and the interval proof
does not apply. Assigning the inserted colour zero simply loses the missing
unit and gives no offset contradiction. Assigning it one counts an external
edge as though it were the selected old edge and changes the quantity that the
schedule is supposed to charge.

Thus provenance helps diagnose the failure but does not produce a valid
endpoint inequality under the existing theorem.

## Attempt 4 — Church–Rosser continuation to a clean common endpoint (FAIL)

One might take a common reduct of the original V, the repaired reading
V′, and the prescribed arm, hoping that the common endpoint restores a
clean right edge. Forward confluence does not do this:

* a common reduct need not retain the selected application or its right edge;
* if it does retain a syntactic (BB), the endpoint syntax does not identify
  whether its two (B)'s came from the original application, a copied residual,
  or an outside substitution; and
* a residual tile projects a *chosen forward path*. It does not provide a
  backward map from a common endpoint to the selected history.

The standard duplication adverse case is enough: a redex can duplicate a
marked subterm, and an arbitrary continuation may reduce either copy or erase
one. Equal endpoints do not choose which copy is the descendant of the
selected site. The repaired proof avoids this by selecting one least-eligible
lineage and then using that same repaired path on both arms.

To make this attempt work one would need a new liveness theorem saying that
all m′ + 1 marked old sites and the right edge survive every continuation
used to form the endpoint, with unique residuals. That is stronger than the
current reading invariant and is not available for arbitrary (V).

## Attempt 4A — the universal-loops cube (conditional salvage, not a proof)

The cube in `notes/resolution/universal-loops.md` §2 is valid and does remove
one concern: for fixed paths R and V from U, the two routes
`R ; (V/R)` and `V ; (R/V)` have the same target, and old labels transfer
around the square. The eligible-singleton argument in padded-minimum §4 can
provide the no-open premise for a repair evaluated on its new reading. That is
stronger and more specific than the cube identity; it must be applied at every
repair step.

Here is the smallest pure-β control. Let B be closed and normal, put
`A = (λu.B) B`, `P = B B`, and `U = (λz.z z) A`. Let R contract the root of
U, and let V contract the displayed A in U's argument. Then

```text
R:       U                 → A A
V:       U                 → (λz.z z) B
R then V/R: A A            → B B = P
V then R/V: (λz.z z) B     → B B = P
```

The residual of R after V creates the literal P, even though R first produces
`A A` and does not create P in that order. The square is correct, but this
control is not a counterexample to the eligible-singleton lemma for a selected
P already literal at V: the V endpoint here is `(λz.z z) B`, which has no
literal P at the selected bottom. It only shows that cube commutation by itself
does not prove “no new P” or clean ancestry. The existing sentence in
`padded-minimum.md` that no residual opens P is proved by the eligible
singleton exclusion using the current terminal word l and its two normal
halves. It must still be instantiated for the arbitrary V in this question.

There are two further obligations even if that no-open lemma is supplied:

1. No opening is weaker than liveness. `(R/V)` could duplicate or erase a
   selected P, or preserve its syntax through an outside substitution while
   changing its right edge. The induction needs every one of the first
   `m′ + 1 = h + b + 1` selected pairs and the bottom to have a unique live
   residual, with the right-B edge still the old edge.
2. A P visible at V is not automatically an old mark from U. Universal-loops
   transfers old labels and gives a history isomorphism, but the context map
   may have a kernel and the construction allows erased or duplicated holes.
   A literal P born during V therefore needs a marked-edge lift and a proof of
   uniqueness before it can be compared on the D arm. Equality of visible P
   syntax is insufficient.
The no-open statement must hold on the V arm and the D arm simultaneously, not
just on the reading used to choose R. Equality of the first h+b visible pairs
does not by itself identify their histories or their right edges. The needed
two-sided square lemma says that R/V and R/D preserve those same right edges,
with equal transferred weights, and that the next first opening is P on both
arms. This is the precise missing alignment fact.

The phrase “the last h+b+1 first opening is via P too” is exactly the additional
`ExtensionMatch` part of that lemma: the extension after V must preserve all
old marks, and its first new opening must be the same literal P on both arms.
Without it, noncrossing at V′ can find its first mismatch at the newly appended
site and does not imply a mismatch already at V. Eligibility itself need not be
transported: the repair can be re-evaluated on each new reading, as the
singleton argument requires.

Thus the proposed cube induction is a valid conditional route under
`RepairSafe + MarkLift + ExtensionMatch`, but those hypotheses are a new
clean-edge/history theorem. They are not supplied by d ≤ b ≤ ceil(q/8), by the
cube identity, or by the current arbitrary-reading invariant.

## Attempt 5 — direct clean-edge hypothesis (conditional PASS, not available)

Suppose one adds the following explicit premise `Clean(V)`:

1. every selected old P = B B in the first m′ + 1 matches has a unique
   residual in V;
2. its right-B edge is the residual of the corresponding edge at U,
   not an argument inserted across a binder; and
3. the U →* V path and the prescribed arms can be continued to one
   weighted endpoint while preserving those marked residuals and equal
   endpoint weights.

Under `Clean(V)`, no repair is needed. The additive noncrossing argument can
be run directly on (U,V), with the same selected sites. If all m′ + 1
positions match, it yields

`m′ ≤ G² a_T`.                                                     (3)

and the retained-key comparison gives

`j(c, K) ≤ (m′ + 1)(2p + q) + 1`.                                  (4)

The schedule can then price (3) exactly as in B2 test 3. If a mismatch occurs,
(1) supplies the necessary clock and print-floor inequalities. This is the
strongest positive result available without changing (V): the proof reduces
to the existing B2 tests once `Clean(V)` is supplied.

`Clean(V)` is not implied by d ≤ b ≤ ceil(q/8), by the selected
mass bound G², or by a bound on the terminal bracket cost. Those control
depth/price, while (2) is an ancestry condition. The outside-substitution
control violates precisely item 2.

## Constants and limits to carry forward

* For nonminimal V, use b in the print-floor inequality, not d.
  The old (d)-bound is recovered only when (V) is least or when one proves
  the extra (b-d) levels are irrelevant to the first mismatch.
* The serial lower bound uses the left budget p:
  `8(t − 1) + 1 + lost ≤ r p`. The right budget q only supplies
  `b ≤ ceil(q/8)` here.
* `J + 1 ≤ G²` bounds the two terminal binder words on the selected chain
  under the existing selected-lineage hypothesis. It does not imply that
  either visible right edge is the original edge.
* The repaired proof additionally obtains
  `right(W) − 1 ≤ (J + 1)(right(U) − 1) ≤ G² a_T`. There is no
  corresponding bound for `right(V)` from b alone; arbitrary height-neutral work
  can increase syntax right depth.
* The noncrossing theorem requires the same weighted source, the same weighted
  endpoint, nonnegative weights, equal endpoint weights, and one selected
  surviving path. A common unlabelled reduct or equality of visible (BB)
  syntax is insufficient.

## Evidence and reproducibility

Read-only checks and source evidence:

* `git rev-parse HEAD origin/main` =
  `2d6fe3160a8816a06a16f183d0a870122a509a89`; `HEAD:formal` =
  `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`.
* `python3.12 -IB experiments/resolution/padded_minimum.py` passed with
  assertions and no random seed. Relevant output was
  `fields and source right depths [(1, 19), (4, 21), (16, 23), (32, 24)]`.
  This does not execute the v2 controller or establish an approved minimum.
* Existing B2 private arithmetic run: `private-test.lean` SHA-256
  `d682984277d0b2cc5fcad269e7be942118b2afad870fbdb118fb7ccc1d66e936`,
  with the report's stated Lean 4.33.1 PASS. It proves only the listed
  conditional arithmetic/lineage lemmas, not the full trace or noncrossing
  transfer.
* Private cube replay: `cube_obstacle.py` SHA-256
  `bf7f50378898f009bb0538c689d64046402cb55b01b31713f2cb5c7d51a5ad8c`;
  Python 3.12.5 output was `PASS: R;(V/R) and V;(R/V) both end at P, and
  R/V opens P`. This is a pure-β control only; as noted in Attempt 4A, its V
  endpoint does not itself contain a selected literal P.

Source SHA-256 values used:

```text
experiments/resolution/padded_minimum.py  a77a58aabd23240c46b5fd21b8e5623cf2569e659958fdc7a14211c36368291f
notes/resolution/padded-minimum.md        cbd6388fc1398c3cf3ba5d1ee2867dc064ff227270d8e57bb450217d084f9e33
reviews/padded-minimum.md                 d33050bfe88a2efa2ffb08bf8ebb7e4092f029af8a760dadb67bd6753c93e830
notes/resolution/heights.md               5dd6f4bbe4ba102aae63e49152a19d4776608077fe38c7b25740e4dc4d9bf886
TLCA-25-swarm-live/B2/report.md           b86066c847e2b6b2c89378a18b33eda2551b98c910f06123a0f696f87312aed8
TLCA-25-swarm-live/LB/candidate-v2.md     7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c
TLCA-25-hourly/20261227-0017/joint/report.md
                                           1ba45509cd29f0adf6b9cdf212175693350dccf26fad29a1cbcf97cb1a3b883e
TLCA-25-hourly/20261226-2316/depth/report.md
                                           1e2b3a673318ac1dcdfbb46f3c3f8b4c133e6d92957f6ab8a42ad11887778861
```

No repository files, branches, issues, builds, publication files or external
messages were changed. Release this budget review and all paths to the
coordinator; retain no ownership.
