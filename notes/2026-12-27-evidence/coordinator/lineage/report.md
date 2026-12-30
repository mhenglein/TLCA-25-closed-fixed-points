# C0/lineage | Independent B2 Tests 2–4 audit | 26 December 2026

**Conditional PASS.** If the v2 controller and the inherited field, retention and residual arguments hold, every minimizing approval under merger must switch on the short side by m+1. The no-switch price contradicts the actual gate. The selected operator in (*) can be traced through one sequence of occurrences. One must fix the residual tiles, and distinguish occurrence ancestry across projections from survival through a contraction on one path. No mass upper bound, separation, merger witness or new total count follows.

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8106273346). Base 2d6fe3160a8816a06a16f183d0a870122a509a89. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7. C0 screened concurrent work and public activity. I saved checkpoint.md before testing and first-verdict.md before reading the specified D26 comparison. Only v2 is used.

## Quantifiers and dependencies

Fix an arbitrary approval minimizing i+a(x) at c =β K, assuming P =β b(K). Write h=a(x), L=h+i+2, U=u₁, m=a(U), d=m−h, p,q the written budgets, a the number of applications of T and s the list of application counts of the p written left sources. Set G=∏_{b∈s}(4b+1) with multiplicity. For **any** least reading of U perform the least-eligible repair below. Use that single repaired path on both arms. The assertion is about the resulting comparison, not every possible β-join.

I take the following inputs in the meanings of heights §§2–5 and padded-minimum §§1–5. The controllers produce their specified syntax, the list has the corrected tail application rule, the old closed operand persists once under its neutral wrapper, any other observed key-equivalent pair has print floor L−1, and arbitrary reducts of the old bottom can be completed along the chosen old chain. I use the height bounds, the operand and retention lemmas, and the weighted noncrossing theorem for paths from one weighted source to one weighted endpoint. The audit checks how these are used. It does not certify the interpreter or independently formalize those lemmas. Earlier exclusion gives p≥9. The T bounds give

    min(L,1+m) ≤ a(T) ≤ h+ceil(p/8),      h ≤ m.

Indeed U is a reduct of x. Since i≥2^n−1 and n≥p+5, the upper bound is below L. Hence 0≤d≤ceil(p/8)−1 and m+2≤L. No assumption on normalization or distinguishability occurs. The off-key coverage used in this route quantifies over all closed fixed classes, including divergent ones. These implications alone do not count the exceptional fixed set.

## 1. Which contraction survives a projection?

Use the literal parallel selections, with common selections cancelled and no extra selections. Write Dₖ for A₀ through Aₖ₋₁ nested at prescribed old operands. Write Eₖ for the suffix A₁ through Aₖ starting at U. Projecting Dₖ across B₀ gives Eₖ. For the first square this defines A₁. The other edge restricts to B₁ at the sole surviving old operand. Exterior work can move that operand under an unreduced supply but cannot touch its inside, duplicate it or erase it. Induction at that restriction proves the assertion block by block. The same proof works up to any round within a block. Use the same ordered occurrences and tiles in each restriction.

In a tile write λ-word w, application word a₀, substituted use word v. An inserted root is prefixed by v A[w], and the result by a₀ R[w]. These operations commute with filling earlier words for fresh letters. In a retained redex the λ is the direct operator child. Internal work cannot change its own root. Copying that redex can prefix the application but cannot put anything between the application and its λ. A cancelled or erased selection gives no descendant. Thus each *specified projected selection* has an actual source selection with identical operator word. Backward origin is single-valued with the tile and occurrence fixed. Forward residuals need not be unique.

**Adverse test.** Put R=(λy.y) I and duplicate it by (λx.x x) R. Project the R step through the duplication. The two copies in R R have application prefixes v₁ A[w] and v₂ A[w], but the same untouched y-binder word. Either copy can advance alone in an arbitrary continuation. The prescribed residual of the R step advances both. If the duplicator instead returns (λz.x) x, a subsequent erasure can delete the second copy. Choosing a survivor still traces to the same R selection. No step permits replacing it with a different lookalike elsewhere. In particular equal endpoints do not identify a selected history, as even idling at Ω and contracting Ω have identical syntax. This is the failed implication if the prescribed rectangular projections are dropped.

## 2. Paying for the actual repaired cut

Use fresh letters at x. Let α and β here denote the mass vectors on U inherited via A₀ inside T and via B₀ respectively. Each mass is positive and α≤G pointwise by padded-minimum (5). For a selected operator of A₁, restore its freshly numbered U word by β. The preceding projection argument gives the word of an actual A₀ selection, of mass ≤G. Thus the fresh word costs ≤G. Restoring by α instead gives ≤G². Hence **selections** of D₂ cost ≤G². Project D₂ over B₀, obtaining E₂. Resetting at U cannot increase these selected masses because every replacement has positive mass. This second projection need not send a chosen A₀ occurrence to only one child. The bound holds individually for every child. No bound on all nodes in E₂ is used.

Project E₂ across the initial least reading U →* V. Its endpoint has height ≥min(L,m+2)=m+2 by the two fields and u₃ being a reduct of U. So does the corner. If the edge out of V made fewer than two actual old starts, completion would give depth at most m+1. Hence the first B M must fire on that edge. No completion contraction was counted. Its operator word is v A[l] r′ for the two terminal B words l and r′ in V. The first B B result prefix lands on the outer application instead. Since this selection costs ≤G² and mass is 2 br+1, the initial J=br(l)+br(r′) satisfies J+1≤G².

Apply padded-minimum §4 to **this reading**. Its stopping argument only needs that budget on the two histories. Number afresh, consume the least eligible singleton in an innermost bracket, excluding the entire singleton left word. The selected binder cannot open the recorded P, since that would require precisely the excluded left word. Restoring the previous labels after the step inserts at least one bracket in the recovered pair, giving strict decrease. Distinctness here is per current numbering, not global uniqueness of original letters in copied subterms. At stopping the left singleton locates the application g. A prefix reaching its right root from outside or from an internal root contraction would be dirty by the earlier-origin invariant of §4. The right binder is clean, so **its edge** survives, not only g. This is why the outside substitution (λv.F_K^b(B v)) B is not an allowed shortcut.

Least choice ensures a λ already entered by a repair cannot be consumed later. Thus a consumed λ's paths to its bound uses have right length at most right(U). The §4 right-depth argument gives a repaired path U →* W →* V′ with the same m fields and

    right(W)−1 ≤ (J+1)(right(U)−1) ≤ G² a.

Here U occurs inside T, and has positive right depth since it reduces to a display containing an application. No equality of the initial and repaired corner histories is needed. From now on both arms use the **same repaired path**. The initial comparison just paid for W.

## 3. What needs m+1 matching positions

Let S be B₀ then the repaired path and let the long path be A₀ then that path inside U. Use prefixes of one D comparison without completing between splits. On S the edge out of V′ consists of Eᵣ projected over the repaired path. In the long comparison the first field is already prescribed and the remaining unlabelled comparison uses Eᵣ₋₁ over that very path. This shift compares sites, without identifying α with β. Earlier matches persist because each matched pair has an unconsumed neutral head and one old operand. Thus at a first short disagreement r≤m+1 the long side still matches through r. For r=m+1 a first old start is forced if the first m match, since an unopened P cannot itself be a prescribed field. Finish pending guards and supplies only when needed to exhibit that extra field, leaving an unstarted old P untouched.

Suppose all m+1 match. Put the additive noncrossing weights on x, starting at zero. Both continuations leave the **same weighted** Dₘ₊₁ endpoint. Join them from there, marking the m+1 old sites. Their uniqueness and the weighted tiles give a common weighted endpoint with those same sites. At the final child both sides have a reduct of P. Choose the intrinsic rightmost B via the chain of last operands. This is well-defined because proper P reducts have zero head and a remaining P tail.

**Extra-opening test.** Allow the short side to start the second old B B immediately under pending t,u after s, in round nine, and even to start further ones. At depth m+1 the old child of the *first* such field is still a reduct of P after completion. For the second start its additional old branch lies inside the head. The intrinsic rightmost path instead takes the independent terminal, reversing through the right x of x x. Repeating this reversal handles arbitrary further tail work. These steps lie below the m+1 marked edges and carry zero width. Reverse the first extra field itself via the right s in s s, the bare B supplied to s and the second x of x M x D I. This transfers one unit to the original bottom's right edge. Guard restoration and discarding t,u cannot move that unit inside the supplied B. On the long arm only tail reversal is needed there, so the bottom edge gets zero, with the extra unit outside U.

The two identical W →* V′ paths retain the repaired right edge. Projecting back the m preceding marked edges therefore gives identical lists of total width m above that edge in W, offset by one in the two full paths. An interval of width greater than one crosses its unit translate. Noncrossing rules this out. Thus m≤right(W)−1≤G²a. This step needs all m+1 matches. At a switch the argument cannot charge the mismatched pair this way.

The key estimate only needs the first m. Use the prefix rectangle of S against Dₘ, before any optional completion. At the matched m-th pair application the original operands are P and uₘ. The operand lemma yields Z →* P and Z ⇒^(mp) uₘ. For m=0 the required source is **x itself**, which reaches P by B₀ and the depth-zero reading and reaches u₀=x in zero rounds. Append Aₘ. Retention uses the separate terminal P reduct and the key path of length (m+1)q, giving j(c,K)≤(m+1)(2p+q)+1.

For every written source or T with b applications there are b+1 leaves, each costing at least three bits. Counting the two-bit applications and both unary headers gives n≥5Σs+5a+p+q+5. Shortlex including malformed words gives i+1≥2^n. Since (4b+1)²≤2^(5b), a≤2^(5a), and 2p+q≤2^(p+q+1), the bound m≤G²a implies m(2p+q)≤i. Hence j(c,K)≤i+2p+q+1, contradicting approval. No p≤8 pricing restriction enters this implication.

## 4. What survives a first switch

At the first short disagreement r the recorded pair meets a print on the prescribed side. Count t actual old starts along the same bottom on the projected edge before completion. Completing those starts gives a reading of its child at depth m+t−r. The print floor yields t≥r+i+1−d. In particular t>0. Consecutive starts need the seven intervening supplies, so 8(t−1)+1+lost≤rp. This yields r(p−8)≥8(i−d)+1+lost. The m bound from the no-switch case is not used.

At each old opening the B M operator and waiting second x receive at least l+r′ in mass from the current halves. The M head and successive selector result prefixes carry the former to D and through j,r to s. Each inserted B at s s thus has mass at least 2(l+r′). This gives B2's lower bound 4^(t−1) for the left operator at the last start. The last start is a projected selection on the edge out of V′, not an optional completion. Trace it back through S to eⱼ in Aⱼ of Dᵣ, 0≤j≤r−1. Its operator has the identical word there.

For k=j down to 1 use the **occurrence** eₖ of Aₖ in the last block of Eₖ=Dₖ/B₀. This identification forgets the enclosing old contexts, keeping the round, address in the old operand and selected occurrence. Trace it back through that rectangle to eₖ₋₁ of Aₖ₋₁. This defines one compatible chain. For the fresh-U operator word wₖ of eₖ on Eₖ, relabelling by α computes its mass in Dₖ₊₁, while relabelling by β computes the mass of its particular preimage in Dₖ. Thus

    Mₖ = ⟨wₖ,α⟩,    Mₖ₋₁ = ⟨wₖ,β⟩,    M₀≤G,    Mⱼ≥4^(t−1).

Telescoping gives ∏_{k=1}^j Mₖ/(4Mₖ₋₁) ≥ 4^(i−d+1)/G since t−1−j≥i−d+1. The empty product convention also applies. The lower bound exceeds one by shortlex and d≤p. This proves the claimed necessary condition. It gives no upper estimate along this chain.

## Comparison after the blind verdict and stop

D26 schedule §§1–3 agrees on the shortlex payment and on projection followed by a fresh reset. It counts more bits, uses three splits for an interior selector history and obtains a stronger lower growth per completed opening from additional prefix contributions. Its §1 assumes the cut for the no-switch application. The argument above checks that cut and identifies the successive preimages for B2. A completed opening and a projected split are different events. The D26 calculation does not supply an upper bound per projected split or identify a fresh print history with one inherited from x.

**First unproved implication.** The forced first switch has not been ruled out for a genuine minimizing approval. Equality of an unlabelled packet and a print does not give equality of histories for an independently run printer. The next falsifier for C0 is to trace the proposed matching print occurrence with the inherited labels of that very Dᵣ corner, checking whether an alleged restriction on its history survives duplication before delivery. No new mass variant or search initiated.

One reassigned audit cycle, with two adverse cases above. B2's five earlier tests remain frozen. No bounded misses used. All C0/lineage paths released to C0, nothing retained. This is private evidence only. No public activity, branch, builds, repo edits or publication.

## Evidence and replay

Ordinary conditional proof above. The only Lean import is FrontierResearch. With matching checked-out formal tree and compiled library, from the project root:

    R=swarm
    D=$R/C0/lineage
    git rev-parse HEAD origin/main HEAD:formal
    git --no-optional-locks status --porcelain -- formal .exploration-mode
    git show 2d6fe3160a8816a06a16f183d0a870122a509a89:notes/resolution/padded-minimum.md
    shasum -a 256 "$R"/B2/{report,v2}.md "$R"/LB/candidate-v2.md notes/resolution/{padded-minimum,heights}.md
    shasum -a 256 "$R-direct/schedule/report.md"
    cd formal
    python3.12 -B "$R/lean-slot.py" < "$D/control.lean"
    shasum -a 256 "$D"/{checkpoint.md,first-verdict.md,control*.lean,control*.log,report.md}

HEAD and origin/main matched the stated base. Clean formal and exploration marker. Git 2.50.1, Python 3.12.5, repository toolchain v4.33.1. Slot runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin. First invocation FAIL on missing Nat qualification of power lemmas, retained as control-1. Corrected invocation PASS, exit 0. No new dependencies. FrontierResearch.Lineage.copies assumes Par r s for closed r,s and exhibits the duplication diamond and each unilateral step, no axioms. Par alone does not encode marks or labels. FrontierResearch.Lineage.gate assumes the displayed length, index, width and finite key price bounds for arbitrary Nat inputs and proves incompatibility with the strict gate. It uses single, bound and small, with propext, Classical.choice and Quot.sound. No Lean check of actual controller output, labelled residuals, repair or noncrossing is claimed. No seeds, bounded search or repository reproduction.

SHA-256

    B2/report.md             b86066c847e2b6b2c89378a18b33eda2551b98c910f06123a0f696f87312aed8
    B2/v2.md                 5cab80a5169edcb133287ae4454f364bd742184c840fcc28a68681c285542ef8
    LB/candidate-v2.md       7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c
    D26 schedule/report.md   7d63012e2af664453b7c273d5cb107978dac7f3d42101c4457c8aa07896b4f19
    padded-minimum.md        cbd6388fc1398c3cf3ba5d1ee2867dc064ff227270d8e57bb450217d084f9e33
    heights.md               5dd6f4bbe4ba102aae63e49152a19d4776608077fe38c7b25740e4dc4d9bf886
    checkpoint.md            a228547c6dd5fd99c212849839b47aa1cfe4b4a02bf525df64b9e85546500f67
    first-verdict.md         8c5ae4613362ae0b1751af1bf5e07c631ee017454b3eeb2061245e3957867e43
    control-1.lean           4226a6abe6e85351919ed81263ffb633a98677216b24fdc984167d61b904f713
    control-1.log            bc29df98bb9731257c594491d1ebb134e3f87bf7d7c6a432189946a4dcc044e6
    control.lean             cbfebe07c70de180a0168aee0a301be672ef01858c81781a75884ee04bdea995
    control.log              96c2017eb8349be9f324b558469f2cde8359449737a93c4a89a8c1140ad4b014
    lean-slot.py             0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52
