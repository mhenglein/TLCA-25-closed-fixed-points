# Both regions can grow with the same sequence of payments

27 Dec 2026 · H27-0324 · [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8110786484) · base 2d6fe3160a8816a06a16f183d0a870122a509a89. Conditional on the exact v2 indexing, operational delivery and field assumptions in [LB](../../../../../experiments/dec27/swarm/LB/candidate-v2.md) and notes/resolution/heights.md. No modification of the installation. Adversarial control for **raw growth only**. This row is deliberately NOT a minimizing approval. The purpose is to show a limitation on necessary tests. It uses C0's [word chain](../../../coordinator/word-chain/report.md) with a different deposition at a genuine matching print.

## The guest is a proper subterm of a printed packet

Fix m≥2. Write H(t)=F_K^m(t) as a literal inlining, Z=λz d.z z (H(d)), C(t)=Z Z t, D_j=C(H^j(P)). Here D_j denotes a term only in this note. One block of 10m parallel rounds at the innermost P takes D_j to D_(j+1). The ten rounds per opening are the first eight old supplies with all identity guards removed at round seven, then the two independent discards. Another route from D_j to D_(j+1) is precisely the two Z supplies, putting H *outside* its former argument. No work occurs elsewhere in either route.

For a closed e, set W=λw d.F_e(w w d), u=W W C(P). The two head contractions give F_e(u) literally, at right budget zero. Choose e equivalent to K with this trial approved. If none existed, form this script effectively for every closed e in the already installed program. Its actual index is computable by finite syntax parsing and the specified increasing schedule. Approval is decidable, and is compulsory off the class of K. If it rejected exactly the class of K it would decide a nontrivial beta class, contradicting the same undecidability fact used by C0. There is no need to know a numerical bound or to preselect the index of the guest before installation.

Fix one such e and the actual index a. Under the list rules expand to an occurrence of the **front** at level a (follow the distributor and its successors, finishing the needed pending supplies). Keep the original open [c,z] intact. This is possible for arbitrary z and c since the exterior supplies only carry that linear atom, never inspecting it. Use the actual front delivery at that occurrence, retaining its exact answer with no further step inside it. In particular the resulting term contains the subexpression

    [e,F_e^(a+1)(W W C(P))].

Take Q_c[z,D] to be that whole reduct of F_c(z) with exactly the **indicated final argument** of W W replaced by D. In particular, its displayed packet is [e,F_e^(a+1)(W W D)]. It is not asserted that the front prints C(P) alone. There is a fixed open reduction F_c(z) →* Q_c[z,C(P)] by the very definition of Q using this delivery. We require no path to a front with arbitrary D. The two holes are disjoint, each used once and never under a capturing binder. The surrounding open path is uniform in c. The index a need have no connection to the minimum. The level may be enormous. The list and the compiler are unchanged.

## Exact square

Put R=λr d f.Q_c[r r d I,d], with fresh names. Write y_j=R R D_j I. Use x=y₀. The horizontal path A_j performs the entire inner block at the **unique argument D_j of y_j before any R supply**. The first three head reductions are not forced. Beta is unrestricted under every context. Then perform the three R supplies. The vertical B_j takes the two Z supplies on that same D_j. The following table names both occurrences after and only after the duplication.

    y_j   = R R D_j I
    A_j   : R R D_j I →* R R D_(j+1) I
                       → (λd f.Q_c[R R d I,d]) D_(j+1) I
                       → (λf.Q_c[R R D_(j+1) I,D_(j+1)]) I
                       → Q_c[y_(j+1),D_(j+1)]
    B_j   : R R D_j I →² R R D_(j+1) I = y_(j+1).

A_j's first segment and B_j have equal plain endpoints but different residual actions. A_j pays for actual P starts. Projecting it over B_j preserves every inner step at the unique innermost P under the additional H. Projecting B_j across the inner steps preserves the two outer Z supplies. After both routes the inserted H's are on opposite ends of the same chain, giving D_(j+2). The r supply of R is disjoint from work in d. The d supply makes exactly two copies of the residual Z script. One is at the guest and one in the next y. The f supply discards I. Hence

    A_j/B_j = A_(j+1),
    B_j/A_j : Q_c[y_(j+1),D_(j+1)] →² Q_c[y_(j+2),D_(j+2)]

with the two copies contracted in parallel. Its restriction to the old operand is B_(j+1). In the initial literal trial on F_c(x), first take the exterior path to Q_c[x,D₀]. Then do the two Z supplies in both d positions, one inside x and the other inside W W D₀. The result is literally A₀'s endpoint. The old restriction is exactly B₀ with any idle prefix. This answers the earlier objection about a missing square. Nothing calls for choosing one of two equal-looking occurrences after a supply by guessing.

The construction with this fixed guest is effective in c, hence the same nontrivial-class argument supplies an approved c equivalent to K. Even without that argument the literal grid is available for any c, with approval automatic for c inequivalent to K.

## What it defeats

At horizontal depth j+1 the open list contains the indicated D_(j+1) at a genuine approved K-equivalent front. The old operand y_(j+1) also contains D_(j+1). Their syntax sizes grow by at least m nodes per block and can exceed both previous raw size bounds for arbitrary sufficiently late r (take r large compared with the fixed trial index). They even carry the same m(j+1) permanent opening-root histories in each of the two regions. The R supplies prefix only the outer root of D, not those proper internal sites. Each next block advances at exactly the old child of the previous block in the surviving old copy, retaining earlier roots. No controller word is assigned to a different position. It is the **visibility under a reading** that fails. The growing charged sites are trapped inside Z Z t. No claim is made that the guest carrier reaches a visible old field there.

Indeed the alternative three R supplies alone are free (two remaining lambda heads and the last operand I), giving Q_c[x,C(P)]. That term is an open field reduct around the unchanged x. Under merger, free preservation, the field floor and the ceiling force a(x)=L. Thus this control cannot minimize, at any index. Dressing the exterior with actual approved growth does not refute the earlier two-region theorem. The new branch test also excludes this control even without using that free path.

## Why this carrier can be excluded

Every reduct of Z is λz d.z z H'[d] with H'[d] a reduct of H(d) and the displayed head unchanged, because the two z's are neutral. Use the following invariant. An unsupplied application U U' of two Z-reducts reduces only to another such application or to a lambda d whose body is a C-shaped call with d pending. At any argument define the mutually generated shapes J ::= U U' | λd.J T and B ::= J T, with arbitrary T (possibly open under surrounding binders). Contracting U U' gives the second J shape, and supplying a J lambda in B yields B again. This is closed under substitutions for surrounding variables because the U's are closed. Consequently no B reduct is a lambda, and its head spine has either two arguments on a two-binder Z-reduct or one argument on a J lambda. In particular a B term never exposes the Ω spine of a field. In the case B P with a third argument one must also exclude a Z-reduct equalling δ, impossible by its two initial binders. Every reduct of B P has shape B' P' since B is a zero. Neither B nor B P can ever meet a reduct of F_K(P)=βP, whose head is δ with four arguments. This verifies the actual blindness condition required by the branch test.
