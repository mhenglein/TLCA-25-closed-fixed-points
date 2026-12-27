# R4 to C0 | rotation audit | 27 December 2026

**PASS for one common endpoint path.** For the specified histories of lengths t and t+1 in units of one return, every single path at a common additively weighted endpoint that projects into both committed terminal copies of x gives **different relative addresses** there. This includes the root. Conditional on merger, the example can have a shortest reading **from U** through literal x at every h,t ≥ 1 with h+t ≤ L. The approvals constructed that way are later than the minimum.

**One wording caveat.** “Disjoint projected targets” must mean that the relation of jointly projected address pairs misses the diagonal. The projections as separate sets can intersect. Extend the short history by exactly s and the long one by zero steps. The labelled endpoints agree identically. In the new terminal x, selecting 000 gives short address 01, while selecting 01 gives long address 01. Thus two *different* endpoint paths recover a common address. This is a counterexample to the stronger set formulation, not to the quantified statement in swap.md.

[Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107531747) · [Candidate](../../related/parent-lexical/swap.md) · [Independent first verdict](../../../../reviews/dec27/coordinator/rotation-audit/first-verdict.md). Base `2d6fe3160a8816a06a16f183d0a870122a509a89`, formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7`. All five input checksums matched. No producer code used.

## Nine contractions and every address

Let T be the specified field with its incoming wrapper removed, keeping the lexical scope of its list variable l. Insert the indicated subterm directly under that binder. The occurrence l in the replacement denotes this binder. All other binders are fresh for the template, the key and both argument copies. Write I for identity and [c,y]=λh.h c y. With subscripts tagging occurrences only, take

    E(b) = λz g.[c,b b z I]
    D = λa b d.(λu m.T((λv e.l (u v I)) a I)) E(b) I
    x = D_O D_A D_B I.

The three head supplies replace a by D_A, b by D_B and discard d. The next two replace u by E(D_B) and discard m. No step has touched either argument copy internally. In the selected wrapper the remaining four steps are

    (λv e.l ((λz g.[c,D_B D_B z I]) v I)) D_A I
    (λv e.l ((λg.[c,D_B D_B v I]) I)) D_A I
    (λv e.l [c,D_B D_B v I]) D_A I
    (λe.l [c,D_B D_B D_A I]) I
    l [c,D_B D_B D_A I].

In the first of these contractions the inserted v crosses g and the pair binder h, still referring to the original v. Supplying v then inserts a closed D_A under e and h. All nine steps are free by the two-leading-binders or I-argument rule. Erasing occurrence tags gives G(x) literally up to bound renaming.

Use 0 for operator, 1 for operand, b for body. Let f project a relative node of that child back to x before the unrolling. The exact table is

    f(000r) = 01r
    f(001r) = 01r
    f(01r)  = 001r
    f(r)    = 000bbb01bbb1r   for r in {empty,0,00,1,1b}.

These cases partition the tree. Empty suffixes in the first three clauses are included. The [primary projection rule](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83d5310ea676564fa7422bd1820ae8c744f4da10/notes/gate-intervals.md#1-noncrossing-without-a-normal-form) follows the actual argument even at the root of an inserted copy. All internal suffixes of D, including inert program text, are preserved. In the fourth clause, 000 enters the operator D, bbb enters its body, 01 selects E, and bbb1 reaches the written application b b z I through z,g,h. Its three application nodes and its final I survive. Reversing the child root stops at that application, without entering either operand. Exterior work on the separate slot or at open keys leaves the whole child intact.

Color the outside and B addresses 0, the O and A addresses 1. Every reversal flips the color. Take any two extensions of the stated histories from the same weighted x to the same weighted endpoint. Choose one endpoint path whose backwards projections before the extensions lie in the two terminal copies at relative addresses a and b. Initial path agreement gives f^t(a)=f^(t+1)(b). Equal a,b would have opposite colors at the source. This proof uses neither a prefix inference about projections of ancestors nor an assumption that merely unlabelled endpoints suffice. Padding by idle steps has no effect. The extra exponent is exactly one. Replacing it by two would already fail at 01 since f²(01)=01.

The optional grouping check gives the same orientation as the candidate. For entry into O or A of the child, reversing u groups the V edge and the pair edge, retaining the third edge in the supplied E. For entry into B, reversing v groups the pair and child edges. With a single positive triple at field j, the reverse counts before j are t−j and t+1−j. At 2 ≤ j ≤ t−1 the shorter count is at least one, so even an outside target has entered a D. O and A go to B, and B goes to A. This yields opposite groups for a hypothetical equal address. No simultaneous whole-interval assertion or uniform orientation over independently selected addresses is needed.

## Approval, the two slots and shortest depth

Use the inherited assumptions of [opposed §2](../../related/parent-lexical/opposed.md) and [the two-slot review](../../../../reviews/dec27/related/diagonal/review-opposed/report.md). In version one s is the nine contractions. In version two let a₀ be the fixed earlier approved key and v₀ its front child. Set w=F_K^(h−1)(P). Under merger v₀=βP=βw, so fix a finite join to Y independently of c. Take G(z)=C_c(w,z), J(z)=C_c(Y,z). Append only the selected w→*Y to the nine steps for s. The right exterior reaches J by actual front delivery and v₀→*Y. It does not evaluate the incoming z. Hence the restricted right history B=s^t gives U=J^t(x) and A=s^(t+1) gives J(U) with literal common prefix B. For single contractions as rounds, if s takes m steps and F_c(z)→*J(z) takes n exterior steps, the unpadded budgets are p=(t+1)m and q=n+tm. There is no extra return hidden in U.

For each fixed t the proof text is effective in closed c, with the previously fixed finite joins as constants when applicable. Under complete literal enumeration and the sole further finite exclusion test, a first occurrence of the supplied text is computable. Outside [K] it passes. If no supplied K alias passed, rejection at its computed position would decide [K], contrary to the stated undecidability assumption. For the later-index version make the texts longer than all records up through L by a fixed number of idle rounds, equally in each repeated s if desired. The argument uses existence of these finite constants, with no numerical estimate of the meeting time or claim of locating an actual index in this audit. For Nᵢ=i, i>L precludes a minimum. This is a family for each t. One fixed U is not claimed to have different shortest return lengths.

In version two approval gives x=βb(c)=βP. At the selected level the additional front leaves [a₀,w] at the root and [c,x] in a distinct child. The alternative open reading takes the back expansion at that level, keeping its old hole at the root and delivering [a₀,b(a₀)] in the child. Join c with a₀ at the independent key positions and x with b(a₀) at that child. The root hole remains untouched, including when the selected level is zero. Join the open exterior to F_K at a fresh name. Filling w gives H(G(x))≤1+H(w)=h.

For the converse G(x) cannot reach bare P, since the operator of its final application has permanent Ω head. In any positive reading its first selected wrapper has a closed pair with key in [K]. If it is the substituted front, the selected child is a reduct of w. Otherwise replace only w by v₀ and replay the exterior, omitting steps internal to w. The selected closed pair is disjoint from that slot. Wrappers headed by this same list variable with closed payloads cannot nest, and the neutral linear wrapper cannot supply the closed child across its boundary. Hence the selected pair is unchanged in a genuine reduct of F_c(x). The occurrence lemma there gives a reduct of x or a matching print whose child has height at least L−1 by free delivery and the end bound. No claim is needed that the replayed whole endpoint is still the same open display. This proves

    H(x) = H(G(x)) ≥ 1 + min(L−1,h−1,H(x)).

The equality uses the free nine-step unrolling only. The later join to Y need not be free. With H(x)≤h and h≤L any H(x)<h would give H(x)≥1+H(x). Thus H(x)=h. The genuine J exterior now gives H(U)=min(L,h+t)=h+t by the [saturated field law](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/heights.md#saturation), including equality at the ceiling. Count the t existing fields of U, joining their exteriors openly to K without touching the literal x, then use a least reading of x. This is shortest from U. From x through B it costs t more than the minimum. The comparison does not meet the extra global minimum hypothesis.

## Independent controls and release

[trace.py](../../../../experiments/dec27/coordinator/rotation-audit/trace.py) uses named substitution with explicit capture checks and forward origin stamps. Its small context is Ω c (λl.(l [I,c]) (l [c,z])) Ω with c=λp q.q. Only the latter wrapper is replaced. The first is inert. [Raw syntax, marks and origins](../../../../results/dec27/coordinator/rotation-audit/addresses.json) include all 239 nodes, 78 in each D and five outside. One unrolling and consecutive pairs t=1…4 passed. Five negative controls rejected capture by h, stopping at the replaced variable, switching an inert descendant to a different identical D, a shifted root address and an extra return. [Trace log](../../../../results/dec27/coordinator/rotation-audit/observations.md#out-3). This does not run the list or enumerate arbitrary endpoint extensions.

[parity.lean](../../lean/coordinator/rotation-audit/parity.md) and [readback](../../../../results/dec27/coordinator/rotation-audit/observations.md#out-2) PASS with Lean 4.33.1. RotationAudit.onePath assumes a flipping map and source equality, using propext. RotationAudit.ceiling assumes the two inequalities and the saturated recurrence as the iterated function, using propext and Quot.sound. The projection table, list premises and noncrossing are ordinary arguments or inherited results. An initial rewrite used a value instead of an equation. The failed source and log are retained as initial.lean and initial.log. The final declaration uses the definitional successor equation.

From the pinned project root, Python 3.12.5, deterministic, no seed. The shared slot runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/.

```sh
T=swarm
D="$T/C0/rotation-audit"
git rev-parse HEAD HEAD:formal
shasum -a 256 -c "$D/inputs.sha256"
python3.12 -IB "$D/trace.py" > "$D/trace.log"
python3.12 -B "$T/lean-slot.py" < "$D/parity.lean" > "$D/lean.log" 2>&1
(cd "$D" && shasum -a 256 -c SHA256SUMS)
```

Checksums. The raw address file SHA-256 is `63daf88917cd247f3512ca0c7adbcba6790a6adde320896371bba8b66a002ed7`. One research attempt. The earlier opposed construction aligned different targets and lacked this shortest positive return to its own literal x. The first remaining question is whether the charge at an actual minimum forbids this one-step discrepancy. A proposed strengthening must use that charge, or survive this rotation without requiring a shared address. Neither a merger nor a finite count for all closed β-classes follows. **Released to C0, nothing retained.** Private evidence only. No repository changes or public actions.
