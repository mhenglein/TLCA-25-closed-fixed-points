# The earliest switch forces progress at every preceding split

[Starting argument](report.md) · same base, hypotheses, scope and limitations · 27 December 2026.

**New constraint.** Among shortest readings of x choose one with the earliest possible first disagreement r. For each 1≤j<r let t_j be the starts on D_j/S before any completion. Then

    t_j ≥ j+1.

In particular, at p=9 the first eight blocks have t_j=j+1, the first block makes two starts in precisely nine rounds, and the written left comparison already needs an exact chain of selected activation histories. A delayed surplus only at the far switch is impossible for this choice of S. This argument makes no assertion that every S has this property.

## Mark convention

Work only up to N=h+ceil(q/8)+1. By the v2 bit bound N<L. Compare S with D_j for j≤N using the prescribed rectangular projections. Finish pending guards and supplies at the original bottom only as needed to turn the started old openings into fields, with no additional old start. This is possible under the completion hypothesis. The resulting depth h+t_j is at least j, since the corner descends from the j prescribed fields at depth at least min(L,h+j). Compare positions from outside in. As long as they agree a common closed pair child contains the next comparison. A mismatch means the S pair is a different wrapper from the prescribed old pair of that field.

The test does not depend on incidental order of the completion. For the h original pairs, and for the further pairs already displayed, each chosen final application persists once, disjoint from any distinct wrapper in that field. For a started but unfinished opening, follow the unique distinguished s supply in D_right through its two s occurrences in the old pair. The other supplies needed to display the old application are fixed. Competing guard or pending steps commute with that choice. A completed prefix can always be continued with the same marked sites after another extension by taking the residual square. If a P is advanced again this only adds further sites below those already selected. Thus a test through j already available positions has the same result on any continuation keeping these marked histories. This is an assertion about the designated old chain. It does not choose between arbitrary new readings of a common term.

The path equivalence and completion arguments of report §§2,4,5 show some such first disagreement occurs by N. Indeed the continuation through the repaired U reading carries exactly the old marks of S with its b extra openings and no arbitrary switch of readings. The short comparison is a continuation of S against D_r. At least r sites were available before continuing, so a mismatch could not have been created by moving two previously identical sites apart. The same persistence shows that the tests of shorter prefixes agree with the corresponding initial positions of longer comparisons. The print floor thus gives t_r≥r+i+1 at the earliest disagreement too, directly by completing D_r/S.

## Dropping a matched prefix

Take 1≤j<r. Complete the comparison of S and D_j as above. The first j marked applications agree. On the D_j side restrict the continuation to its deepest prescribed slot. It starts at u_j and gives a specified reading V_j there of depth l=h+t_j−j. On the S side the j positions removed are exactly the first j chosen ones. We have l≥h because x goes to u_j by B₀ then B₁ through B_(j−1), a path denoted Y_j. Suppose t_j≤j. Then l=h and

    S' = Y_j ; V_j

is another shortest x reading.

Compare S' against D_(r−j). By the actual grid D_(r−j)/Y_j is the nested A_j through A_(r−1) out of u_j. The same list of blocks is precisely the suffix of D_r after D_j in its deepest old child. The projections of this suffix over V_j thus give the comparison inside that child. On the D_j side work outside that closed slot commutes with the restriction. In the full S versus D_r rectangle one may first project through the D_j prefix and then project its suffix. Inserting the completion used for V_j extends the corner by the cube, preserving the already chosen sites by the mark convention. Conversely the previously available r sites of the original comparison persist in that common extension. Hence after the removal of the j matched sites the first disagreement is at r−j, including when it lies one or more openings past the original h. This contradicts earliest choice. Thus t_j≥j+1.

In this argument monotonicity alone gives h≤l. It is the equality l=h that permits a new shortest x reading via the right restrictions. Starting with an independently shortest reading of u_j would lose the comparison. If a(U)=h, the argument can also be run among shortest readings beginning with B₀, since S' has that prefix for every j≥1.

## Consequences at p=9

The switch clock gives r≥8i+1, greater than eight for this schedule. For 1≤j≤8 the serial bound t_j≤ceil(9j/8)=j+1 is exact. In block one the only possible sequence on the chosen bottom is B B, B M, i, l, d, j, r, s, B B, one in each projected round. This allows other simultaneous selections elsewhere.

Use fresh distinct original letters on x. The first B B operator is the exact word of a first-round selection in the written record, hence is a singleton. The second selected operator has word v A[left] right and is an actual second-round selection. Its mass is bounded by 4n₁+1, where n₁ counts selected redexes in the first written round. Hence J_x=br(left)+br(right)≤2n₁−1. Every bracket on the right is at outer depth one, since one inside-first round starting with singletons uses only singleton binder words. This also follows from the one-round rule for ordered labels.

Apply least-eligible repair at x to this shortest reading. At most 2n₁−1 ordinary steps suffice for the protected right edge at a cut W_x with right(W_x)−1≤2n₁(right(x)−1). The repaired history is the original S plus a projected extension which does not touch the literal bottom. The cube keeps the first switch and the serial comparison. No claim is made that both halves are normal at W_x. Their binder edges are present there under the cited repair lemma.

[Prefix.lean](../../../lean/hourly/20261227-0121/anchor/Prefix.md) and [readback](../../../../../results/dec27/hourly/20261227-0121/anchor/observations.md#out-2) verify the extremal implication from Shift, the first eight equalities and the absence of an idle bit in nine positions. They do not establish Shift in lambda calculus. Run python3.12 ../../../TLCA-25-swarm-live/lean-slot.py < Prefix.lean here. The first attempt used a lambda and id as two different inputs to omega. The final proof uses id throughout.

Next test. Can the two compulsory B B openings from one actual nine-round projection onto S have the needed residual restrictions at U, with the first-round binder and second-round word above? The known 9/20 script has a synchronized cancellation and is rejected, and free or history-only relays cannot replace this test.
