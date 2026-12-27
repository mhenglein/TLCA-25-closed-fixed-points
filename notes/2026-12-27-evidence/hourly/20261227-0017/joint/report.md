# What a pair of matched transfers can and cannot force

H27-0017 · 27 December 2026 · [scope on #150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107323630) · [2d6fe31](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2d6fe3160a8816a06a16f183d0a870122a509a89) · Q001

**The common fork imposes a stronger finite necessary test. A 19-step construction defeats even arbitrarily many simultaneous forks on a single ancestry. Every such example in §3 is excluded from the minimum by a separate argument about the three operands of Ω.** That last argument localizes a necessary change to the middle operand for *every* minimizing comparison under the assumptions below. No switch has been exhibited on a minimum. No spectrum claim follows.

## 1. One missing fork on the actual two arms

Use the [previous definitions and assumptions](../../20261226-2316/phase/report.md), [R3 review](../../../coordinator/lineage/report.md), and literal [v2 specification](../../../../../experiments/dec27/swarm/LB/candidate-v2.md) at digest 7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c. Keep the assigned index and original approval rule. The [modified rule](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107234213) lost coverage. The [opposed groups](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8107531747) concern the recipient, separate from the current selected operator.

A word is a sequence of original letters and entries A[w] or R[w]. The marked contraction rules are those of [ordered histories](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/ordered-histories.md). Descending one entry costs one edge. The old opening uses the selected left binder through the supplied B, the selector head, two result transfers, the d supply, two further results, then the left s occurrence. At d the body is d. Both R and A enclose the very same binder word. The [local square](../fork/report.md) checks this when that contraction itself is retained. The next argument does **not** assume an arbitrary backwards cut preserves the pair or keeps their contents equal.

Let Q(0,w) always hold. For Q(n+1,w) inspect the required outer entries at offset n mod 8 in the list

    A A R R both R R A.

For each required kind d, there must exist a d-entry in w whose payload satisfies Q(n). At 'both' these are siblings in the same word. No equality of their payloads is required. Q(8,w) requires the same A R R prefix before branching, with R R A A below each choice. New openings make Q grow by eight. The identical-history pair at d establishes both choices by traversing the same preceding path. Extra letters or siblings do not interfere.

The actual last old selection is Wⱼ, with j < r, r+i+1 ≤ d+t, and Q(8(t−1),Wⱼ). Here d is the height difference, unrelated to the entry variable. W₀ is a written selection, of depth at most the left budget p. For every k=1,…,j assume Wₖ=w[a], Wₖ₋₁=w[b] on the same fresh-U word w, using the labels at the distinguished U via A₀ and B₀. These are the ordered hypotheses of the previous result. They require the actual residual tiles.

**Necessary deficit.** Some U node u, integer 0 ≤ n ≤ p−9 and kind k required at offset n satisfy

    a(u) has a k-entry with Q(n+8) inside,
    b(u) has no k-entry with Q(n) inside.

If this never occurs then Q(l+8,w[a]) implies Q(l,w[b]) for every l. Induct on l. At a required outer entry, either it comes from the common word and its payload obeys the induction hypothesis, or it lies in an inserted a(u) and the missing-deficit condition supplies its replacement in b(u). At a fork use the argument separately for the two kinds **in the same ambient word**. This tolerates asymmetric cuts. An offending entry would require at least n+9 edges in the p-round A arm. Chaining the implication gives 8(t−1) ≤ p+8j, contrary to p < 8(i+1−d) and the floor. In particular with p=9 an A-entry of a(u) must contain Q(8), and b(u) must have **no outer A at all**. With p=8 this is impossible.

A weaker useful test follows by dropping the bottom full block of every branch simultaneously. If an earlier bracket in this shortened tree was part of an inserted a(u), its payload already contained one whole block somewhere below it. Otherwise every retained bracket belongs to the common skeleton and survives any replacement. This yields the same contradiction whenever all a(u) avoid such a buried block. This proof uses neither a rightmost-letter choice nor a different ancestry for each period.

## 2. Strict improvement over all individual periodic tests

Use [B2 test 5](../../../swarm/B2/report.md) with five layers. Write juxtaposition of brackets for a forest, suppressing letters. Each original supplied R has root forest A[R[empty]]. A layer R π R with equal outer forests v on the two halves returns a copy with forest

    R[R[v]] R[R[A[v]]] A[A[v]] A[R[v]] v.

The first four terms follow the left input. The suffix follows the right. Decorations at separate occurrences can have distinct letters. In particular every concatenation of up to five tokens RR, RRA, AA, AR can reach the same original right binder on the right output. Its b-label is its own singleton. Every cyclic sequence of Z=ARRRRRAA and Y=ARRARRAA is a sequence of those tokens after rotating by four symbols. For Z take RR AA AR RR and for Y take RRA AA RRA. The outgoing four-symbol suffix RRAA is common. Repeat a period five times, then group tokens by fives. Each piece consumes at least ten edges on the old graph for a cost of eight. Traverse the pieces backwards. Each transition begins and ends at the original right binder. Returning to the starting phase produces a positive closed walk and hence a positive cycle. This works for every finite mixed period, without a bound on its length.

Yet no layer can supply a whole fork anywhere. Nodes below the roots of these forests are either previous roots, empty, or unary. A fork needs both kinds at one node. At a root, no R child begins with A, so the path RA is impossible. The A children begin with A[v] or R[v]. In the first case RRAA is impossible, and in the second it would require RA inside v. Thus no A child supplies even RRA. The sole other U labels are plain or inherited unchanged under copying. The §1 tree test now rejects this relay for every layer count. The original independent free-path argument also excludes it from minimizing.

## 3. A different closed construction pays twice per split

For every closed key c in the original installation use capture-free literal insertion of these finite terms. M=λi l d.d and I=λz.z. The following definitions are in dependency order.

    L  = λx.x M x
    D₂ = λj r s v t.F_c(s t)
    R₂ = λh.h I I D₂ I I L
    D₁ = λj r s t.s R₂ t
    R₁ = λh.h I I D₁ I I L
    X  = L R₁

Here F is the actual field macro Ω c V(c,z) P, not an abstraction waiting for z. For each stage L Rᵢ with any remaining arguments,

    L Rᵢ → Rᵢ M Rᵢ → M I I Dᵢ I I L Rᵢ →³ Dᵢ I I L Rᵢ.

The four D₁ steps give L R₂ R₁. The next stage keeps R₁ pending. Its five D₂ steps give F_c(L R₁). Thus X has a literal 19-head-step left arm and an idle right arm. This is a finite closed record. In each stage, s receives the displayed L after two preceding result transfers from Dᵢ. The d supply is literally the identity at that point. The remaining t (or v,t) prefixes stay outside the inserted L. Each L after a stage has both complete paths back to the **same preceding L**. At the endpoint the original right arm leaves X untouched. Choose the root L application again at that old X. The restriction projection against the idle right arm repeats the same selection at every split. The resulting label contains two nested complete fork blocks per split, with the two sibling payloads identical at each d. All 2^(2j) choices reach the same first L letter after j splits. In particular all mixed periodic path tests have positive cycles. The common-word requirement and simultaneous branching alone do not rule this out.

It is important that L R₁ is not the selected old B B. L is closed normal and differs from B even in the number of head arguments. No projection of L can become B. This is a falsifier for an inference which only uses the repeated ordered demand, even synchronized at both branches. It leaves the full semantic question open.

For c=Ω approval follows at the actual index since K is an abstraction. Even an approved c=βK exists, without knowing its spelling. If the gate rejected this valid record for every c=βK, its computable test at its own finite assigned index would decide equality to K. Indeed off-key terms always pass. To see the contradiction directly, use effective finite syntax and numerical representability in lambda calculus. Given a decider define the numerical operation taking the code of T to the code of T applied to the numeral for its own code. A closed term G on a numeral n tests that resulting code, returning Ω on equality to K and K otherwise. Evaluate G at its own code. Either answer contradicts correctness. This uses K ≠β Ω. No concrete on-key spelling, numerical gate run or merger follows.

## 4. Every literal Ω reading comes from one middle operand

For arbitrary finite lambda terms x, if x reduces to any literal Ω a b d, there is a reduct Ω c₀ v₀ p₀ of x reducing to **every** such endpoint of x. This is stronger than existence of a common later reduct. It places one source before all the readings.

Apply exact [weak head factorization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/formal/FrontierResearch/WeakHead.lean#L284) to any one reduction. It gives a deterministic head prefix to u c₀ v₀ p₀ with u reducing to Ω. Reduce just u. For any other endpoint the corresponding head prefix is comparable. Once the first operand u can reach Ω no further head step can consume c₀, v₀ or p₀. Otherwise a reduct of u would be a lambda, impossible by confluence and rigidity of Ω. Whichever prefix comes first, its last three arguments are unchanged along the later head steps. The remaining internal reductions therefore give the claimed reachability. If the head prefix already reaches a literal Ω c v p, this very field is a common source.

Fix the B2 minimizing hypotheses and a shortest reading of the input x. Its height h is positive by retained key, and the print floor e exceeds h. The endpoint is a reduct of F_K(y) with y at depth h−1. Use the common source above. Suppose the written endpoint of the comparison is Ω k v₁ t. Then v₀ reduces to v₁. Reduce c₀ and p₀ to k and t but leave v₀ untouched. Height stays h. Indeed the prior shortest endpoint is still attainable with just its key and terminal advanced to common reducts by confluence. Its middle operand stays identical. This still gives a field of the same depth since the external key and terminal reduce independently of the selected list. Monotonicity gives the reverse inequality.

The written endpoint is a reduct of F_c(x), so the [field bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2d6fe3160a8816a06a16f183d0a870122a509a89/notes/resolution/heights.md#5-the-old-height-and-the-minimum) gives height at least h+1. Consequently **no free path from v₀ to v₁ exists** under the free-square hypotheses. More strongly v₀ cannot be a reduct of the bare list V(c′,z) for c′=βK and any z of height at least h. Otherwise reduce F_c′(z) to the shortest middle endpoint using that list path. Join only the external c′ with the shortest key and advance the terminal P to the shortest terminal. This produces a reading of height h, contradicting the same lower bound.

In particular §3 cannot minimize. Its deterministic head path already reaches the entire F_c(X). Every positive reading would therefore have to come from that very field. The minimum would require both h and at least h+1. No test of a different construction was substituted.

**Next question.** Starting at v₀, compare the earliest change of the middle operand that is not free with the old wrapper reached in the shortest reading. Can it be charged to the same actual B B occurrence in the projection before a switch? A test using just the relative order and multiplicity of the two d copies is exhausted.

## 5. A selected activation inside the common middle

The localization has a version that uses actual residual selections. Choose the reduction from x to Ω c₀ v₀ p₀ in §4, and the continuation to a shortest field endpoint carrying the specified h old sites. Project the written p-round arm across that **whole fixed path**, using the same two rectangles consecutively. At the intermediate corner after projecting across the common-source prefix, take the three separate paths on the operands. The head Ω has only stuttering work. The projected arm has a descendant of the written endpoint as its target, hence height at least h+1.

Continue the same projection across the shortest continuation. If the edge out of the shortest endpoint never opens the bottom P of that reading, all h fields and their chosen old operands persist by exterior stability. The endpoint would still have a depth-h reading, impossible because it descends from the written endpoint. Thus the **first actual opening** of this selected bottom is required. Because h≥1 it occurs inside the middle operand. Trace the chosen projected contraction back twice. It comes from a selected contraction in the middle path at the intermediate corner and then from a particular selection in the written left arm. Neither of the other operands can contribute it. The middle selection cannot be free because residuals of free contractions remain free and the literal opening is not. This is ordinary reasoning using the same marked projection and old-slot assumptions as B2. It localizes a required activation and does not identify this particular shorter reading with the path via U used in the many-split argument.

## Review and reproducibility

An independent referee checked the 19 head steps and also the path with the displayed Ω of the generating field replaced by a fresh variable. The reviewer found ZZ and ZY. The common two-stage calculation and [the direct replay](../../../../../results/dec27/hourly/20261227-0017/joint/observations.md#out-6) give the other two choices as well. They are distinct internal paths in **one** selected L word. No claim is made about persistence of either path through arbitrary subsequent reductions.

**Rejected strengthening.** The referee suggested that a positive reading must drop to a shorter reading of X. The old receiver of a field reading can instead hit a print. This is precisely why the height bound uses min(e,h). The current proof excludes minimization only. It does not assert that X has no finite reading. The direct exact-endpoint proof in §4 avoids the marker restoration assumption entirely.

Formal inputs at tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, Lean 4.33.1. From this folder, run

    cat ../../20261226-2316/phase/Join.lean Joint.lean Asym.lean > Combined.lean
    python3.12 ../../../TLCA-25-swarm-live/lean-slot.py < Combined.lean
    python3.12 ../../../TLCA-25-swarm-live/lean-slot.py < Head.lean
    python3.12 -IB relaycheck.py
    python3.12 -IB two.py

[Combined.lean](../../../lean/hourly/20261227-0017/joint/Combined.md) and [readback](../../../../../results/dec27/hourly/20261227-0017/joint/observations.md#out-1) PASS. Joint.trim and Joint.needed give the whole-tree bound. Joint.safeRelay is about the letter-free forest representation. Transforming literal relay steps into those forests is ordinary reasoning. Joint.violation and Joint.nine check the asymmetric test under the ordered-link, supply, history, clock, and index premises. Earlier tactic and constructor syntax failures are retained in failed.log and failed-atom.log and were corrected. [Head.lean](../../../lean/hourly/20261227-0017/joint/Head.md) and [readback](../../../../../results/dec27/hourly/20261227-0017/joint/observations.md#out-2) PASS. Guard27.commonField, absorb, preserve and middle are on actual untyped terms and reductions in the project library. Reported axioms across these checks are at most propext, Classical.choice and Quot.sound. No Lean claim for the full marked lambda calculus, interpreter, transfer to the switch, old height, search decision or fixed-point count.

Python 3.12.5, deterministic, no random seed. [Relay check](../../../../../experiments/dec27/hourly/20261227-0017/joint/relaycheck.py) and [output](../../../../../results/dec27/hourly/20261227-0017/joint/observations.md#out-5) PASS on 1,022 cyclic periods through nine blocks and closed small relays through three levels. [Double-selector check](../../../../../experiments/dec27/hourly/20261227-0017/joint/two.py) and [output](../../../../../results/dec27/hourly/20261227-0017/joint/observations.md#out-6) PASS on three recursive repetitions with the finite normal filler used by payments.py. The checks include all four, sixteen and sixty-four required paths to the same original binder with identical sibling payloads, and graph edges for every period of one to three blocks. No bounded experiment substitutes for the general proofs. No expanded v2 controller or clean checkout reproduction run. No repository path, branch or publication change. All coordinator work remains private apart from the project issue handoff.
