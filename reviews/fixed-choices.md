# Review of the fixed choices argument

26 December 2026. [Proposition and proof](../notes/resolution/fixed-choices.md)
from [this base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/46d4d0965f0f30498803c1fb8d3fd3cca09d6f7f).
[Question and scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8092490843) ·
[Coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140#issuecomment-8092491993).

## What would refute the proof?

One mark cutting a pair of matched events need not be aligned.
An attempt to move every mark by projection would need a reason
to identify the original selected uses with those at the new
representative. Instead the proof works entirely on the original
walk. The two independent readings of the argument agreed on
the following checks.

1. With B sampled from invariant cuts, an unmatched wait must
   not change the bit on its own side. Check this by following a
   path **starting at the specified lookup**, including the case
   when it already lies inside the wait. Every edge goes from a
   surviving lookup to a pending frame that must then survive.
   An unrelated path to the same binding would be insufficient.
2. The first B push in a segment might disappear on one side.
   Its matched-bit comparison follows by skipping unmatched waits
   to the first survivors on the two sides. There is no assumption
   that the marked push survives, or that its history equals that
   at the start of the segment.
3. At an interior visit the bit for the later of two uses must
   imply the earlier bit even at other marks. Check the descendant
   list in [first choice §2](../notes/resolution/first-choice.md#2-two-kinds-of-difference).
   For the reverse order of uses one needs **both** pushes before
   the earlier use. The argument chooses the owners first, then
   takes late common uses past both births. Disjoint transfers in
   I (I I) illustrate the risk.
4. Distinguish the three sequences. An auxiliary thinning supplies
   uses for the comparison of waits. The waits themselves are
   from the original B. For an interior visit the owners chosen
   at the left endpoint are fixed before allowing their uses to
   tend to infinity. Only these owners need to persist. The proof
   requires neither a uniform choice across all birth cutoffs nor
   closure of the final varying set under h.

One can also check the final use of the action directly. Take
infinitely many a,h(a) in R with increasing segment numbers.
The two sequences of pushes reconstruct the same R and G by
[binding choices (3)](../notes/resolution/binding-choices.md#3-what-is-intrinsic-to-a-choice).
For any matched owner, unbounded selected uses on one sequence
are equivalent to unbounded selected uses of its mate on the other,
by alignment. All forward read paths move and lift. Thus membership
in R agrees at every matched pair. In particular any escaping
sequence of R pushes used to define hG has its matched tail in R
again, giving G by the same reconstruction. A finite orbit was
never needed.

## Reproduction

The [two complete Lean inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8092692056)
were checked separately and then fetched back, compared byte
for byte and run again from `formal/` with
`LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`.
PASS with Lean 4.33.1 on the stated base. Each printed dependency
list is propext, Classical.choice and Quot.sound.

* `Support.aligned` and `Support.inWait` check a finite directed
  graph with edges in increasing order and the two equations on
  it. For the latter, membership of the last vertex is in the
  half-open interval of event times. In the wait application
  the first event is a push and cannot be that lookup.
* `Nested.interior`, `Nested.leftEdge` and `Nested.rightEdge`
  check the paired changes used for width two. They assume the
  all-cuts implication and the indicated lift of each loss or
  gain. For example, an earlier zero of F at every proposed
  first loss of G suffices for persistence of both bits.

From the repository root run
`python3.12 -B experiments/resolution/choice_cuts.py`.
PASS with Python 3.12.5. No random inputs. For sizes 2 through
9 the [program](../experiments/resolution/choice_cuts.py) visits
20,608 nonempty strictly increasing partial matchings without
fixed points. Of their nonempty sets of paired changes starting
with both bits zero, 54,933 respect the nesting implication.
There are 331,887 interior cuts counted with multiplicity,
31,260 carrying ones from the applicable endpoint. A separate
run over all forward graphs of sizes 1 through 5 retains 406
with Boolean solutions at every cut. It checks 12,670 changed
bits against direct reachability.

**Correction during testing.** An initial assertion tested
direction on an arbitrary subinterval with equal bits at each
of its endpoints. This is false. Pair event i with i+2 for
0 ≤ i ≤ 6 and toggle at every pair. At cuts 3 and 6 both
bits go from one to zero, although the arrows point right.
The first loss of the later bit is paired with an event before
cut 3. The code retains this control. The proof compares whole
segments of B or whole components, which retain the mates.

These checks do not derive the graph hypotheses from β-reduction
or formalize the infinite thinnings. The result strengthens the
conclusion of [binding choices §§5 and 6](../notes/resolution/binding-choices.md#5-the-action-of-the-matching).
Its earlier §§7 and 8 remain conditional arguments about the
case now excluded. The [covered example](../notes/resolution/rounds-test.md)
does not provide this nonfixed comparison. To test the outstanding
label question, track both actual argument uses through the
contraction and distinguish a copy in an unrelated branch.
