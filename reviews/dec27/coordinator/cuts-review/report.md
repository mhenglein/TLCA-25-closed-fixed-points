# R3 | Moving cuts and concealed starts | 27 December 2026

**Conditional PASS for 1 and 2. PASS for 3 as a local control.** Private handoff to C0 on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8109987565). Independent ordinary review. The formal check below concerns the integer bounds. No claim of merger, separation, minimum realization, or a classification of closed fixed classes.

Use the literal v2 merger and a minimizing p=9 trial, h=a(x), m=a(U)=h+d with 0≤d≤1 and L=h+i+2. Assume the actual B2 residual grid, the visible mismatch at depth ≤m+1, the protected old occurrence, print floor L−1, exact projections and old opening rules from the assignment. In particular comparisons are by the chosen residual tiles with common selections cancelled. For each fixed m+1≤C≤L−2 and all integers 0≤a≤8(C−m−1), the least visible departure ρ(a,C) exists and strictly increases with a. **Every** attaining reading has depth C and the specified nine activations. For any one such choice per cut, both paid roots per cut survive together after D at R=max ρ blocks, in pairwise disjoint printed children across cuts. No uniformity across different caps is required.

## 1. Independent route through the original grid

Write H(n) for n rounds of D, so D_r=H(9r). Use r≥1 for a departure among l already displayed choices. In the comparison with D_r let T count actual starts on the displayed old bottom. Complete only the starts made, restoring guards and finishing outstanding supplies. Do not start a fresh copy. The r-th printed operand then reads at depth l+T−r. By the print floor and compulsory spacing,

    r+L−1 ≤ l+T,          8T ≤ max(9r−a,0)+7.

For the initial witness take a=0, l≤m+1. Its departure r₀ satisfies r₀≥8(L−1−l)−7≥a+1 for each proposed cut a. Move H(a) in front of this witness by projection and finish pending starts. The length is at most m+1+ceil(a/8)≤C. This cuts the very same comparison before D_{r₀}. The suffix projected against the completion reaches a continuation of the old disagreement. The initial paired applications were already there and persist. This proves existence at each cut.

For a general witness the second inequality uses cancellation of the shared prefix, even if a were ≥9r. That extreme would force T=0, impossible by the first inequality. Together they give the useful stronger estimate

    r ≥ a+1+8(L−2−C),     a ≤ 9(r−1),     a+9 ≤ 9r.

Thus no comparison beyond D_r is needed to get the nine payments. This also handles a=9k+8 and the case r=k+1, which requires k=a=0. In the latter case the floor forces l=C=L−2 and T=2.

For r>1, let b count starts on rounds a+1 through a+9 projected over the witness. At H(a+9) the first field matches. Finish the b starts, strip the first matched field, and retain the restricted reading V of length l+b−1. The source of V is exactly the endpoint of H(a) projected over B₀ from U. Indeed H(a+9) is A₀ followed by this projection in its old operand, by the grid, also for an incomplete final edge. Drop independent exterior moves. Restart from x by

    H(a)  followed by  B₀/H(a)  followed by  V.

Here / is projection over the indicated path. The endpoint of the second piece is the source of V by the prefix rectangle. Since 9(r−1)≥a, compare with H(9(r−1)) by cancelling H(a). The remainder projected over B₀/H(a) is exactly the suffix from H(a+9) to H(9r) inside that child. This is obtained by splitting H(9(r−1))/B₀ at a rounds. The completion at the split commutes against the suffix to an extension of the original comparison. Its first r−1 remaining witness sites were already displayed before completion. Hence the restarted comparison still departs by r−1. If l+b−1≤C this contradicts minimality at the **same** a. Since b≤2 and l≤C, necessarily b=2 and l=C. No inference about the least height of the shifted state enters.

Two starts leave exactly seven intervening supplies. They are B M, selector i,l,d and decoder j,r,s, from the first B B to the next old B B. No unused round remains. A witness at a+1 is eligible at a, but cancels the first round, allowing at most one start. It cannot attain the same minimum. This argument also crosses the block boundary.

The proposed split W_k,R_k gives the same shift locally. Projecting the remainder across Z_k and then its next prefix gives the next remainder and prefix, ignoring only independent exterior work. The extra W_r after the comparison transports already displayed marks forward. It cannot change their equality or inequality. The stronger bound above avoids needing any payment from this extra segment. Earlier prescribed exteriors can be joined in the open at keys convertible to K. In the independent argument only the first matched field is stripped.

## 2. Stress test of simultaneous marks

The adverse case is a shared source application, for instance round a+9 serving both as a ninth and a first payment if cut a+8 is eligible. A tag need not have a unique image. Use one component per payment, initially empty until its own pre-round source. Attach its letter to the application, not just its operator binder. Run the same unlabelled horizontal selections. For each component separately start its rectangle at that source against the projected witness continuation. This requires no inverse transport of a late tag. Erasing other components commutes with the prefix and substitution rules.

A surviving residual application retains the letter under copies and added prefixes. If some copies cancel, the specified actual projected firing still has its own residual. At its contraction the application prefix precedes the result root word. In this firing B B becomes (B M B D I) P, with a zero operator. This root cannot fire again. The selected inner old child is protected through pending supplies, guards and the linear wrapper. Thus the two paid roots are preserved with C and C+1 earlier fields. Complete any pending starts to exhibit the fields. Both roots are inside the printed child since r≤C and the first r sites were present from the outset.

Extend each comparison along the rest of D to D_R by rectangles, carrying the components placed on D. All projected continuations now issue from the same labelled D_R. Join this finite family by iterated residual rectangles. Each protected marked occurrence survives once in its presentation. Distinct surviving application constructors cannot merge under substitution. For r<r' the second route takes D's old child at r, disjoint from the first route's print there. This is physical disjointness even with coincident print indices or common source tags. Requiring exclusive tag images or inferring ownership from equal words alone would be invalid.

## 3. Concealed control

With the G,Z,C(v),R of turns §3, the guarded s supply gives G(P) at step eight. The two outer Z supplies transform C(v) into C(G(v)) while transmitting v once. In horizontal block n slot j starts with phase j and b=n+floor((n+7−j)/8) shells. It moves to j+1 mod 8 after nine inner steps, adding floor((j+9)/8) shells at the inside. In destination slot 0 the increment is two, otherwise one. At fixed slot j from n to n+1 the increment is two just when j=n mod 8, otherwise one. The exceptional vertical slot therefore rotates. This bookkeeping describes actual tiles because the R parameters d_j occur once, the duplicated r holds R alone, the Z input occurs once, and inner work is strictly inside the transmitted argument. The vertical four rounds add shells outside. At n=0 both arms end at F_c(state(1)).

After t=0,…,8 rounds choose the argument initially in slot −t mod 8. Its innermost child is literal P. Even at t=8 it first fires before crossing the boundary and then continues in the rotated slot. No exterior substitution affects any node inside this P. Thus all operator histories for the specified internal steps agree with isolated evaluation from that same labelled child. At inequivalent c the finite comparison passes any finite key threshold. For equivalent c the slow-alias existence argument needs the uniformly computable record position for each c in the fixed complete installation. Otherwise stated, if every equivalent c failed this gate, its bounded join test on these records would decide membership in the nontrivial β-class of K. This is existential. Under merger and equivalence, eight blocks of R supplies alone return x under eight fields for free. Earlier operators have two binders and the final argument has two. Height preservation and the field bound with ceiling L force a(x)=L, excluding minimization.

**Restoration challenge.** Replace only the chosen cut occurrence by fresh z. Even mid-block it remains under C, possibly in pending G shells. Repeating the Z pair and finishing shell discards exposes arbitrarily many complete fields around that z. Suppose a reading reaches its retained copy at the bottom of l fields. A zero has no possible lambda crossing its boundary. Replay exterior steps with z, omitting internal reductions in all copies. At the endpoint give each z leaf its own fresh name, distinguishing the chosen one. Lift the open join against an exposure with n>l fields along the reading side by replaying the same addresses on these renamed leaves. Renaming free leaves changes no selected redex. Copies inherit their leaf name. Restore each other name by its own closed reduct from the reading endpoint. This commutes with replay and yields a reduction from the l-field open chain. Its chosen leaf therefore survives once. In the uniform join each surviving z from the exposing side has an intact n-field chain, closed except for that single hole. Outside work may copy or discard a whole chain but cannot enter across its zero boundary. The chosen occurrence's n-chain therefore contains no other leaf whose restoration could spoil it.

Finish the l exteriors on the route to that leaf. The n protected field roots still persist. In the finished presentation exactly l application roots on this path have form Ω k V t with descent into V. Intervening heads are list and pair binders, variables or distributor spines, including child-to-tail applications. No descent into a key, terminal or other payload occurs. This contradicts n>l, including l=0. The exclusion concerns the retained occurrence, not a separately generated term spelling P. The failed inference is from exact local clocks and words to actual visible payment locations.

## Evidence and handoff

Closest earlier result was the single visible switch of B2 and review §3 with a restart at the original origin. The additional input to this test is a common depth allowance and exact prescribed prefix. The moving conclusion follows for each such cap. It does not bound how many actual printed exits a minimizing trial could supply. The first open implication downstream is that these many disjoint exits are impossible for the installed minimizer. Next falsifier for a proposed bound would be a repeated source with **surviving different printed descendants** after two overlapping windows, testing actual readings and tags. A concealed clock is insufficient. No attempt here to realize the compiler or reprove B2. Pure β throughout, no restriction on closed solutions and no inference about the total count from a selected family.

One blind review cycle, checkpoint and first verdict saved before inspecting turns or controls. One independent arithmetic test, two Lean invocations. First elaboration failed to use an implication as a negation. Preserved cut.lean and cut.log. Explicit negation in cut2.lean passed with exit 0. R3.reach, R3.space and R3.force check initial room, the stronger bound and saturation from spacing, floor, same-end and minimal restart hypotheses. Printed dependencies propext, Classical.choice, Quot.sound. No lambda residual theorem follows solely from this check. Supplied Cut.nCuts assumes Bounds, First, Drop and lift. Cut.room specializes to C=h+i. Cut.noHole assumes pulse saturation. Cut.turn, vertical, rotate and allWindows concern arithmetic. Supplied wheel.txt reports the finite filler, first square and nine windows of 259 internal histories each, not the interpreter. Inspected without rerunning. No random seeds or bounded search in my check. A bounded miss would be UNKNOWN.

Base and origin/main 2d6fe3160a8816a06a16f183d0a870122a509a89, formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, clean formal inputs, exploration marker preserved. All 15 supplied hashes matched inputs.sha256. Additional and local hashes in outputs.sha256. Recheck from $REPO with Python 3.12.5 and Lean v4.33.1.

    R=swarm
    D=$R/C0/cuts-review
    git rev-parse HEAD origin/main HEAD:formal
    git --no-optional-locks status --porcelain -- formal
    shasum -a 256 -c "$D/inputs.sha256"
    shasum -a 256 -c "$D/outputs.sha256"
    cd formal
    python3.12 -B "$R/lean-slot.py" < "$D/cut2.lean"

The helper runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. No build. Release the entire private cuts-review scope to C0. Retain nothing. No public or repository changes.
