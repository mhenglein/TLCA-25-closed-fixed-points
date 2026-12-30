# R1 commands-review | S26-2040/C0 | 27 December 2026

**PASS with one local correction to probe.md line 43.** [Assigned question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8114284479). The statement about the order of reductions there is false literally. The required single-spine bound follows without that order, by factoring the operator path to the exact pending abstraction. One Lean check of this repair passed. The rest is an ordinary proof.

For each fixed g ≥ 1 and literal v2 installation, assume the local projection of spec.md and free literal delivery, with d(x_i,F(x_i)) < g for every approval. Then the closed λt.Z(t) from probe.md maps all closed β-classes into Fix(λx.F(x)), reflects β equality and misses the classes of P, B and every approved x_i. Hence the total count is ℵ₀. No conclusion on P versus B, no test of semantic decidability, no assertion for unpriced approvals. Blind assessment saved before reading probe.md and changes.md.

## Counterexample to the ordering claim and repair

Take c=K, tag I. After one head step W(c,I) has the form

    (λt v w.v(c w c t v I)) I v₀ S.

While the operator of the final S is **still an application**, contract c w under all three binders. This is possible for g=1 and for every larger g because c is a literal lambda. It is neither one of the first three head supplies nor work on the tag. Even all five command supplies can run under these binders. Thus the literal restriction in the first part of line 43 is too strong. The later remark on partial bodies points toward the repair.

Use the following in its place. Let m = S c t v. Its deterministic weak head path exposes λw.v L, with L = c w c t v I. On any path consuming the final S, factor the entire operator reduction **just before consumption**. If m →* λw.u, weak head determinism and exact factorization give v L →* u. Include the internal parallel body step u ⇒ u' of the consuming round before substituting for w. Then u' = v b with L →* b. Also u itself has head v. Specializing the external v to λq.P gives λw.P modulo β regardless of all this earlier work. The last S is normal, closed and unchanged. One common substitution therefore witnesses the charged source pair. This avoids inferring a cost from a possible redex in the target.

**Independent check.** CommandsCheck.pending in pending.lean proves this for arbitrary m with the indicated head path, arbitrary spine L, any path to a lambda, the actual body premise of the final parallel round and arbitrary closed P. It specializes all external names to const P, which suffices since the body head is v and the operand S is closed. It gives the exact residual b, not just convertibility. Uses WeakHead.factor and Head.det at the matching base. It does not formalize the price relation, command grammar, list transfer or total count.

## Single spine, g commands and tag reflection

* With w free, every reduct of L is a prefix of the five command supplies with possible reductions of the tag. At each partial application the remaining lambda body has only the neutral w as active head of the new instruction, or the neutral Q(w) guarding each application, except for the single untouched w k t h w. The inserted K in a continuation is normal. Substituting K for its formal copy leaves it in an argument position. The tag is used once, as data, and no supply places it at a head. This argument concerns reducts of L after the factorization above, so it allows premature body work.
* Substitute S for w in the residual b. Complete the remaining suffix by choice of head steps. The first four command supplies have operators with at least two lambdas. They cannot specialize to λw.P since P has no abstraction reduct. The fifth uses I, which cannot be S. In the terminal case Q(S) = S H I I I reduces to I by the first three multi-binder supplies, the final I operand and I(H I H I I I) →* I. Identity cannot be A. Guard removal stops at the literal restored term, including untouched data. This constructs a **free** path from the immediate post-payment tail to W(c',t') or Z(t') with t →* t'. In the four-argument version the last command operand would be v and this exclusion would be missing.
* For g=1 the single K terminates. For g≥2 the command order is K,L_(g−2)(K),…,L₀(K), exactly g commands. Ignoring the price gives Z(t) →* F(Z(t)) under the old binder. A join against v^r y requires the last S of the current W to have fired. Otherwise its operator could still reach a lambda by confluence, unlike the bare v at the other endpoint. Delete the prefix through that paid round, strip v, and advance the left tail to the next command. This gives a new comparison with at least one unit less. Induction uses the new comparison, without imposing a schedule on the original path. At r=1 the result is Z(t') against y.
* Against W(c,u), a join cannot have just one last S consumed, by the same operator test. With neither consumed, compare the operators, expose both lambdas and open w at the same fresh name. The two tails normalize outside the tags to w L_j(K) t v w or C(w,K,t), and the corresponding expression for u. Each is a normal context outside a single inert hole, even for a lambda or divergent tag. A common reduct therefore yields t =β u at that position. With both consumed, remove one paid left prefix, advance the left tail and use the **free** continuation on the right. After r such comparisons either the tags agree or the price falls by at least r at Z(t'),Z(u'). Reducts of unequal tags stay inequivalent.

## Cost directions, delivery and the concrete list

The free-square argument survives common substitutions and internal reduction. A witness for a surviving selected residual composes with the earlier substitution on both components. The same applies to copies, opening a surrounding binder freshly and restriction to a subterm with its surrounding names available. Parallel substitution therefore projects a free round to a free round. Rectangles give the triangle inequality and cost-free advancement of the left starting term. Advancing the right starting term for no added left cost here uses a **free** right path. The orientation matters at both the paid spine and raw delivery.

For the exact five/three installation I find the following ordinary derivation sufficient. The concrete obligation beyond C021 is an endpoint-preserving one-sided reading for an arbitrary whole old p,q at this charge, including unfinished tails. No stronger classifier hypothesis is needed.

1. For a path to the actual endpoint, split each parallel selection by the indexed weak head factorization. A selected head root can be taken first, with residual body and operand selections combined by parallel substitution. The development index decreases and free selections remain free. For postponement, an internal round preserves the operator spine and lambda shape at the next head redex. Take that head step first and project the internal work over it, then split the resulting one round again. Iterate along the later head path and backward over rounds. This bounds the sum of remaining internal charges by the original left cost. There is no cost assertion for the head prefix itself.
2. Strip the inert Ω and outer binder. A five-supply prefix before the old argument fires ends visibly in that argument as the operator's last operand. Just after it fires the operator waits at λz, with the old argument in the first child applied to z. After the fifth supply it is in the tail. Compare smaller endpoint children or the common freshly opened pending body, and keep the original argument unmodified by opening. An item applied to the remaining tail is permitted by the repaired Heights clause. Its operator is a full stage that can never reach a lambda by the repeating head block, even for p itself a lambda. A bare tail letter cannot match the split. A three-supply back generator stopping early has a lambda-reaching operator and must therefore expand to match. The right front is q or v^g times a raw end and the same alternatives hold in all right items. This proves the reading by simultaneous descent on stage and tail endpoints. The unnormalized indices are literal next iterates. No cost on a chain of links is used.
3. In Heights §3 use the actual delivery schedule. Translation supplies boxes with two unused binders and removes them with π. Index projections use π, σ, E and the closed normal tr(Scott numeral), all distinct from S. The handlers use boxes and the same projections. Supplying E and restoring each guarded node can stop before contracting any restored redex. These exclusions survive the still-open program argument and binders. A generic operand with two leading lambdas would not be enough. Iterated next can first be normalized by the same schedule. The g wrappers are exterior to this computation. Unpriced link realization is unchanged, since taking one back on the left and one front on the right yields identical children with the same g wrappers.

Thus for the specified templates the concrete reading is justified at ordinary proof level. It assumes the stipulated literal numerical installation with correct controller outputs. A different decoder merely β-equal to those outputs would still need free delivery. The earlier packet theorem by itself does not establish this charged whole-argument transfer. Neither decoder synthesis nor the transfer was independently compiled here.

## Two minima

A raw comparison advances for free on the right to the delivered word. I and D cannot meet the Ω-headed Z. B is stock. For N_i prepend x_i →* N_i on the unrestricted right. For A S any join to Z must consume the root, since the unconsumed operator is a lambda and Ω cannot be one. After consumption the result is a reduct of P, even after internal work. This uses no free reduction of A S.

Minimize the finite left price of a stock hit over all closed tags and stock P,B,x_i. Using P=F(I), B=F(D) literally or the cheap comparison of x_i to F(x_i) costs at most g−1 extra by triangle. The old reading and g commands return a stock hit at strictly smaller price or impossibility. The cheap join need not end at N_i. Next minimize the price of an unequal-tag collision. A raw alternative contradicts stock avoidance, and the same-command alternative gives equality or a cheaper collision. These are minima over actual finite joins, independent of how any classes were spelled. Congruence gives preservation. The injection and countability of finite syntax settle the total count, without restricting the solution set to these tags.

## Scope and reproducibility

Closest inputs are Inner delay §2 (two open arguments with ordinary round cost), Heights §§2–4 and its tail repair, Charge sets §2 (common specialization), and Free delivery §2 (different free rule). The padded command gives the needed free right restart for this particular semantic charge. The first unproved extension is removing the strict bound. At price g the decrease could be zero. The next falsifier for such an extension would be an admission paying exactly g matching supplies. No extension attempted.

One direct adverse control, one successful Lean run, zero failed Lean attempts. No random seed, bounded miss, build or public change. Base 2d6fe3160a8816a06a16f183d0a870122a509a89 matched HEAD and origin/main. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, clean formal paths. Git 2.50.1 (Apple Git-155), Python 3.12.5, pinned toolchain v4.33.1. Slot exit 0 with warnings as errors, reported axioms propext and Quot.sound.

    cd $REPO
    B=2d6fe3160a8816a06a16f183d0a870122a509a89
    S=swarm
    D=$S/C0/commands-review
    U=$S/C0/two-markers
    I=$SOURCE/notes/inner-delay.md
    git rev-parse HEAD origin/main "$B":formal
    GIT_OPTIONAL_LOCKS=0 git status --porcelain -- formal
    shasum -a 256 "$U"/{spec,probe,changes}.md "$I"
    for f in notes/resolution/{heights,charge-sets,free-delivery}.md reviews/heights.md research/claims/C021.md research/problem.md formal/FrontierResearch.lean formal/FrontierResearch/WeakHead.lean; do git show "$B":"$f" | shasum -a 256; done
    python3.12 -B "$S/lean-slot.py" < "$D/pending.lean"
    # Helper runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/

SHA-256

    3c18c9c0e7d0fad0961895ca385a8d79ceb4d275e9c4103eddec6bb6abe8c447  spec.md
    e0841b7536a3bd24ffc14c9d1d90d4f2c4d4520480dc841db0152e7366b6f36e  probe.md
    3ea8584392319c1745745fa44b4471964727b33da840e97998d46a2b503c3969  changes.md
    7bb978298db278202b362b454ce968a1ca2bbc0d7fc2b3cacd7e58eba9c2ce05  inner-delay.md
    5dd6f4bbe4ba102aae63e49152a19d4776608077fe38c7b25740e4dc4d9bf886  notes/resolution/heights.md
    59e00c9fb918371d24d008814f3cab05ac81c927d449e5b7695e109812a43ed2  notes/resolution/charge-sets.md
    0afff5bb4569db5c1f9e81d5b52e9cf0552561d806a1a75b3042f083672d3ea2  notes/resolution/free-delivery.md
    d375a42079b65ba5ef136d29f0794b753a54d1e2b6f6e7f6588ec0d46344a030  reviews/heights.md
    fe760d1c56d6f3cbc439d0ec49a3fbad112263a33cec8340ea3269314995daee  research/claims/C021.md
    86ff55661fbc492d6f164a1ed59b1f07595a10737e7b1f8ff44fc3801187d02e  research/problem.md
    3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c  formal/FrontierResearch.lean
    71a9830a12c36a0dc8beba55920aae4018e40a431ac22c7d2e1672c20cf93aa1  formal/FrontierResearch/WeakHead.lean
    15cccaa61f2c13e710c958c77a2cfa4e8e4054eef6e4429c7f5487b640266751  checkpoint.md
    7a352434fcf9d393d9a7178320b09463d582c1f640e19b25dbb54023313b3b53  first-verdict.md
    cdca926b3b9923fbaf189b0fd2ff6da3562e66438eef8d2f93e14e2e6bfbd29a  pending.lean
    098d95d28997ad987dce327485463ae4434fc9361ce05e04aad50f18cdc08ceb  pending.log

Released to C0. No retained paths or jobs. Private drafts only. No repository edits or external handoff.
