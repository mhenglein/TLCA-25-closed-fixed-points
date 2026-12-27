# A first switch starting at any shortest reading

H27-0121, 27 December 2026 · [scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8108590050) · main 2d6fe3160a8816a06a16f183d0a870122a509a89 · Q001 open. Private ordinary argument for the [v2 listing](../../../../../experiments/dec27/swarm/LB/candidate-v2.md) at digest 7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c. No new gate. This is conditional on the list, field, price, noncrossing, completion and ordered residual facts used in [B2](../../../swarm/B2/report.md), [its v2 correction](../../../swarm/B2/v2.md), [C0’s check](../../../coordinator/lineage/report.md) and [the transfer calculation](../../../direct/schedule/report.md). No compiler or controller verification here.

## 1. Statement

Assume merger and a minimizing approval at a key c equivalent to K. Let h=a(x), L=h+i+2, and use the exact residual grid from [retained-key §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe31/notes/resolution/retained-key.md#4-a-recurrence-on-actual-terms). Write D_r for A₀ followed by A₁ through A_(r−1) in the prescribed old children. The right restriction is B₀ from x to U. Its length is at most q. An unindexed B denotes a normal half of P. The trial has p left rounds and q right rounds. The v2 index is i and the right terminal P is separate from the old child.

Choose **any** shortest reading S of x with its specific h old fields and literal bottom P. This includes the one through the common middle argument of [the preceding investigation](../../20261227-0017/joint/report.md). For each j, observe the actual edge D_j/S out of that very display. Let t_j count starts of the distinguished old P along that edge. Let b count the corresponding starts on B₀/S. Then d=a(U)−h ≤ b ≤ ceil(q/8). There is an r ≤ h+b+1 with

    t_r ≥ r+i+1,          r(p−8) ≥ 8i+1+lost,

where lost counts unused rounds of D_r/S before and including its last start, measured against the eight serial supplies per complete opening. Idles after the last start need not be counted. On a continuation of this same rectangle the selected old chain meets a print at prescribed level r, with all earlier positions matched. The first opening seen on A₀/S is part of this history. No choice of a second independently shortest reading at U is needed. The earlier floor on a separate U reading had a loss d.

The distinction matters when b>d. S transports to a depth h+b reading at U. We do not assume that this is a minimum, that all readings represent one choice of prints, or that two different paths to one unlabelled term preserve a marking.

## 2. Carrying S through the written right arm

Use the finite labelled squares and cubes of [universal-loops §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe31/notes/resolution/universal-loops.md#2-interchanging-histories). Paths with mutually empty projections have identical residual action on subsequent comparisons by the cube. Compare S against B₀. From the corner finish the b started old openings, including pending supplies and guards, without starting another. Call this completion C. The path V=(S/B₀) C starts at U and reads to depth M=h+b. The chosen part from x has two descriptions

    B₀ ; V   ≃   S ; (B₀/S) ; C.

The old components are closed and their surroundings never supply or substitute into them. The m earlier fields of any display are retained under arbitrary further work, with new readings needed only in the old bottom. The partial-opening restoration is the one in [padded-minimum §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe31/notes/resolution/padded-minimum.md#5-aligning-the-two-readings). The q-round bound gives b≤ceil(q/8). The upper bound a(U)≤M follows from this particular V. Appending exterior work that leaves this bottom untouched does not change b.

## 3. Paying for V even when its depth exceeds a(U)

Write g(s)=∏(4s_j+1) for application counts in a list of written sources. Let G=g(s) on the left and R=g(t) on the **full** right, including any selection outside x. Set C₀=max(G³,R). Here C₀ is a number, distinct from the grid contexts. Every selected operator on D_j has mass ≤G^j in fresh x labels for j≥1. For the induction, D_j/B₀ is the suffix of j nested blocks starting at U. Resetting to fresh U labels can only decrease each selected mass, because restoring the B₀ labels gives the word of an actual preimage in D_j. Substitution of the A₀ labels in U costs at most G. Prepend A₀. This bounds selected words and does not price all intermediate terms.

Start at the S display with the labels inherited from x. Let L_n and R_n be the two operator-root masses of the literal halves after n old openings down its bottom, ready for the next start. Use arbitrary interior words. Exterior work and the order of guard and discard steps do not change these two histories. Project D₃ over S. Its endpoint has height ≥h+3 by the three prescribed fields, monotonicity on the B paths and L≥h+3. If fewer than three starts were seen, completion would give depth ≤h+2. Thus two B M operators and the third B B operator really fire. The B M word has form v A[left] right, so

    L₀+R₀ ≤ C₀,      L₁+R₁ ≤ C₀,      L₂ ≤ C₀.

If b≥1, the last actual start of B₀/S gives L_(b−1)≤R, even if it is the very last round before C. Fresh labels inside x at the beginning of the restriction suffice, since each right source contains the corresponding old subterm.

For clarity about unseen interior labels, in B_left B_right the second step applies B_right to M_left. The resulting three selector supplies return **D_right**. Its two s occurrences are the two fixed positions in that right interior. The second x in the original left B passes a copy of B_right to the s binder. The two substituted copies therefore receive identical prefixes except for those s-occurrence words. Only the two roots acquire new prefixes. The two interiors are unchanged copies of the old right interior and remain so after every opening. The initial difference between the two new roots is consequently the same on all subsequent openings.

More explicitly, let v,w be the two s-occurrence masses from D_right. Then R₁+v=L₁+w. After the first opening there is a constant u≥0 such that for n≥1

    L_(n+1)=4(L_n+R_n)+u+v,      R_(n+1)=4(L_n+R_n)+u+w.

Of the four incoming sums, two travel through the d step, once as the returned root prefix and once as the copied argument prefix. A third travels in the application returned at B M through the discarded r supply, and one comes with the B supplied to s. The B B result prefix is on the independent outer application. The remaining contributions use only the shared unchanged interiors. The first opening can have a different common offset. Neither partial exterior work nor work under a guard prefixes a half inside the neutral s s.

Hence R_n≤L_n+C₀ for n≥1 and u+v≤C₀, u+w≤2C₀. For b≥2, L_(b−1)+R_(b−1)≤3C₀. In all cases L_b+R_b≤27C₀. Freshly numbering U before V can only lower this sum. For its terminal bracket total J, the word identity mass=2 br+1 gives

    2(J+1) ≤ 27C₀.

This uses the third selected start to pay for positions invisible to the first two, including the second x in the original right B. It does not extrapolate a uniform eightfold bound per grid block.

For a applications in T the v2 bit length satisfies n≥5(sum s+sum t)+5a+4(p+q)+11. Each application costs two bits and each of the k+1 leaves of a k-application term costs at least three. Include c,x,T and both unary headers. The per-source inequality (4k+1)^3≤2^(5k+2) covers all k. At k=1, 125 already exceeds 2^5, so a charge of 5k with no source overhead would be false. Use 2^n≤i+1, a+1≤2^a and 2p+q+1≤2^(p+q+1) to obtain

    16 C₀ (a+1) (2p+q+1) ≤ i.

Thus the old width bound M≤(J+1)a, if all sites match, pays for M(2p+q)≤i even on this nonminimal reading.

## 4. Repair is allowed without sacrificing the chosen opening

Apply [padded-minimum §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe31/notes/resolution/padded-minimum.md#4-finding-the-actual-operand) to V at U. That proof uses the chosen depth and two terminal words. It never uses minimality of that depth. Each least-eligible source contraction f changes a current reading v to f ; (v/f). Its endpoint is also reached by v ; (f/v). No residual on the latter leg opens the bottom because the eligible singleton cannot equal the left binder word. Both arms are the same residual history up to mutual projection. This is stronger than unlabelled confluence. By induction the resulting factored reading V* through W is equivalent to V followed by an extension avoiding any more starts on the selected old chain. Thus

    B₀ ; V* ≃ S ; E,

where E takes exactly b full old openings and stops at the next literal P. No right edge in the original U display had to be clean. The crucial clean edge is in W. Confusing the original endpoint with the repaired one would be unjustified.

Compare B₀ ; V* against D_j on the short side and A₀ ; V* against D_j on the long side, inserting into the designated U on the latter path. On the V* display the unlabelled short comparison has j nested projected blocks and the long one j−1 from exactly the same U reading. This uses the residual grid and distinguishes the two initial label assignments. Use the same initial blocks at every j. Previously chosen pair applications persist. The first M+1 sites are available when needed. If all M first sites agree, the next required site entails a start, since a depth-M display cannot remain unopened at the corner of D_(M+1). The prescribed height is at least min(L,h+M+1)>M. Finish pending guards and supplies only to exhibit that extra site.

If all M+1 sites agree, join continuations from the one weighted D_(M+1) endpoint retaining its selected old applications. Follow the intrinsic rightmost B in the last child. Extra starts below that field contribute zero width. The first additional short opening carries one unit back through the s supply and second x, while the long side has its additional unit outside U. The clean right operand edge in W means the first M common units yield the same list of intervals in W translated by one. Noncrossing makes each width at most one. Hence M≤(J+1)a by the right-depth estimate. The operand and retention lemmas applied to the first M positions then give j(c,K)≤(M+1)(2p+q)+1, contrary to approval by §3. These are precisely the anchored uses of B2 tests 1–3. One must use V* on both arms here.

Consequently there is a first short disagreement r≤M+1. If t' is the number of actual starts at that comparison on the edge out of V*, the print floor gives

    h+b+t'−r ≥ h+i+1.

In particular t'>0 since b≤q≤i. This statement so far concerns the repaired comparison.

## 5. Returning to S, without a change of bottom

For a path out of the selected display record one bit per round. It is one precisely when the round advances the next required step in the repeating sequence

    B B, B M, i, l, d, j, r, s.

The last six entries denote supplies to the three selector and three decoder binders. Each enables the next one. After s the new B B is the chosen one at the two unguarded s occurrences. Ignore the independent terminal and every discarded copy. The pending t,u do not delay this count.

Here is the local residual check for this marking. Before the first step both B halves are normal. Up to the j supply the next head contraction is forced on the selected spine. Extra work at the other terminal, or in the discarded M M, cannot affect that redex. The j supply enables the identity guards inside the decoder. Those steps are inside the remaining binders, leaving the r,s applications untouched. Before s the old s s is neutral with a single designated pair location. Substitution there creates a new application redex. It cannot be the residual of an already selected application redex because its operator was a variable. After s the child may be under guards and pending t,u. A guard transporting the child uses it once. Exterior list work carries the selected old wrapper once under the open-field and guarded restoration properties. Discarding t,u does not discard that child. Thus a step in the designated child persists against exterior work with a single chosen copy. The argument repeats under any older pending binders. The eight transitions create the next required redex rather than carrying it as a previously active redex. Concurrent inside-first work cannot mark two successive transitions in one round.

In a square with incoming bits e,f, the outgoing bits are therefore e AND NOT f and f AND NOT e respectively. If both fire, they consume the very same occurrence and cancel. If just one fires, exterior work preserves it and cannot itself have marked the next redex. This mechanism excludes transfers from the terminal tail or from an unrelated printed P. Induction across rectangular paths gives

    count(F/E) = max(0, count(F)−count(E)),

with count measuring individual compulsory supplies, and starts the ceiling of count divided by eight. This arithmetic and projection are checked on arbitrary bit lists in Clock.lean. The assignment of bits to the specified lambda reductions is ordinary reasoning.

By the cube in §2 the comparison D_r/(B₀ ; V*) is the actual residual (D_r/S)/E. Count(E)=8b, including completions. Thus t'=max(0,t_r−b). Positivity in §4 gives t_r=b+t' and hence t_r≥r+i+1. The clock 8(t_r−1)+1+lost≤rp proves the stated inequality. The very same S already has a start on A₀/S since A₀ targets height ≥h+1. Its occurrence and the remaining starts are on this one chain in D_r/S.

For the site assertion use the joining face of the same cube. The endpoint after D_r and S continues to the corner after also developing E. The prescribed field marks persist through that continuation. The short marks persist from V* through its opposing leg, with the extra field completed if needed. All of these identify marks at one common continuation. No identity of marks is inferred from two independently chosen equal reducts.

## 6. A second bound on successive right restrictions

Let H_j=a(u_j) at any stage in this same grid. For r,k≥0 put N=max(pr,qk). Whenever H_j+ceil(N/8)<L,

    H_(j+r+k) + r ≤ H_j + ceil(N/8).

Compare r nested A blocks and k consecutive B restrictions both out of u_j. The first path projected over the second consists exactly of r nested A blocks starting at u_(j+k), by iterating the same grid square. Its endpoint has height at least min(L,H_(j+r+k)+r). The two paths, of lengths ≤pr and ≤qk, both project to the empty path over N full parallel developments. The cube implies their rectangle join does too, since its second leg is a projected path. Thus the join reduces to the N-fold development of u_j. Monotonicity and the ceiling bound give the result. Equivalently compare both paths over a shortest reading at u_j and use the maximum of the two serial counts from §5. This is a maximum, even if the rectangle is traversed by taking two edges successively.

For p=9, q>0 choose r=8 and k=floor(72/q). If H_j+9<L then H_(j+8+k)≤H_j+1. For example q=1 gives at most one increase over 80 right restrictions, versus eight restrictions by the left-only estimate. If q=0 the right path is idle. No positive lower density of height increases has been established.

## 7. Implications and stopping point

This removes the loss of d in the required clock inequality and links the first activation from the common middle argument to a late activated chain for that same choice of S. At p=9 even when d=1, r≥8i+1. It does **not** preclude a very tall h, prove that all transports minimize, or imply that the right restrictions increase height at a particular rate. The arithmetic at p=9 still permits r=8i+1 and t_r=9i+2. No trial is constructed by that numerical example.

Next falsifier. At u_j compare projections of a single S along the two arms of each nested rectangle, one reaching the original designated chain and the other advancing it by one. Test whether a first switch forces repeated increases of H_j within a single block satisfying §6. A comparison that reaches a high-depth reading at u_j does not by itself imply its minimum H_j is high. That distinction is the first thing to try to break.

## Checks and boundaries

* [Price.lean](../../../lean/hourly/20261227-0121/anchor/Price.md) and [output](../../../../../results/dec27/hourly/20261227-0121/anchor/observations.md#out-3) pass. Theorems terminal, indexPay and bill verify the mass and charging implications from the specified transfer equations, bit estimates and cut. Initial omega normalization and library lemma errors are retained in first-price.lean and first-price.log.
* [Clock.lean](../../../lean/hourly/20261227-0121/anchor/Clock.md) and [output](../../../../../results/dec27/hourly/20261227-0121/anchor/observations.md#out-1) pass. Theorems grid, serial, fullFloor and diagonal check the bit-grid projection and resulting numerical implications. The final proofs report at most propext, Classical.choice and Quot.sound. Neither Lean input proves the lambda instantiation, noncrossing, controller, or a fixed-point count.
* [replay.py](../../../../../experiments/dec27/hourly/20261227-0121/anchor/replay.py) and [output](../../../../../results/dec27/hourly/20261227-0121/anchor/observations.md#out-7) track coefficients for all 2,719 fresh sites of the finite reference P, across four openings for 16 combinations of guard, discard and tail work. The original guess of s index 2 missed the list and pair binders. The test stopped at that assertion. The corrected test checks the explicit right decoder location at index 4. Its two positions are the only difference after the first opening. [tiles.py](../../../../../experiments/dec27/hourly/20261227-0121/anchor/tiles.py) and [output](../../../../../results/dec27/hourly/20261227-0121/anchor/observations.md#out-9) check 32 literal marked squares under pending discards, eight successive phases and four choices of activation. These bounded positive controls use the repository finite filler, never the materialized v2 table.
* [Versions and hashes](../../../../../results/dec27/hourly/20261227-0121/anchor/observations.md#out-10). Run bash check-version.sh, python3.12 -IB replay.py, python3.12 -IB tiles.py and python3.12 ../../../TLCA-25-swarm-live/lean-slot.py < Price.lean or < Clock.lean here. All inputs deterministic. No builds, changes to repository files, clean-checkout reproduction or claim of integration. No expectation that a failed proof search disproves a statement.

## Addendum

[The earliest mismatch](prefix.md) imposes a strict excess of old starts at every earlier split, conditional on [the explicit marker rules](marking.md). The referee's first objection and the later conditional acceptance are both preserved. The budget reviewer rejects using unrepaired endpoints directly. The argument here uses the repaired path and residual equivalence. Rerunning bash replay-all.sh gave [five exact output matches](../../../../../results/dec27/hourly/20261227-0121/anchor/observations.md#out-8).
