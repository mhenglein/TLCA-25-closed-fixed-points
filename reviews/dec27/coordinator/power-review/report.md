# R1 power-review | S26-2040/C0 | 27 December 2026

**PASS for both full criteria and the separate normal-pair conclusion.** Independent ordinary review for [#149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8111957829). One general replay lemma checked by Lean. No failed implication in scope. My blind verdict left the form case pending. The third cut in powers.md §4 resolves the precise concern about opening a formerly closed slot. Retain that cut and its reset of ages.

## Quantifiers and conclusions

Fix any closed G and the specified closed normal Q reducing on I to G. Write R(a,b) = P(a) P(b) with the half binder fresh for its own label. Let U(a) = R(a,a). Either of the following hypotheses suffices.

1. For some m ≥ 1, G^m z is β-convertible to a form in statement.md, with arbitrary closed slots.
2. There is an unbounded set of n such that for every reduct of G^n z there exists a further reduct containing no R(a,b) anywhere, for all possibly open tags a,b at once. Conversion to a term avoiding them throughout reduction implies this by Church-Rosser applied to each given reduct.

If any positive power has a reduct without z, substituting any closed fixed X in that reduction gives X =β G^k X =β the same closed result. U supplies existence. Otherwise for **every** pair of closed s,t, U(s) =β U(t) implies s =β t. Congruence gives the converse. Thus the closed λs.U(s) induces one injection of the full closed β quotient into Fix(G). Normal numerals supply the lower bound and finite syntax the upper bound ℵ₀. These alternatives are exclusive and exhaustive under either hypothesis. Neither η nor an observational separator occurs. Divergent labels and divergent solutions are included.

For distinct closed normal labels a,b modulo α, cofinal simultaneous avoidance just of U(a), U(b) for unbounded n depending on that pair separates that pair when no power erases. Hence it separates the chosen family, giving ℵ₀ if the family is infinite. A finite chosen family gives only its lower bound.

## Arrow audit

**Call, age, lift (§§1-2) PASS.** At the root R(a,b) → K(a,b) U(b) and K(a,b) →* Q I →* G without using either label. The right half of the old call supplies the successor. Thus U(s) =β G(U(s)). Outside labels the proper syntax of R has no redex, by normality of D,Q and the bound head x. Within a history mark only the designated successor, never an incidental new occurrence. At coincidence of opposite marks the first tags alone would give s =β t. At proper nesting the inner redex lies wholly in a tag.

For each finite history choose n above every age, including ages of subsequently erased marks. Internal steps vanish on cutting. Outside substitution commutes with the cut since the marked terms are closed except for protected global names. Reproduction reads K(a,b)(G^(n-j-1) z) =β G^(n-j) z. Thus the open cut of an initial U is convertible to G^n z. Empty marking on either real history would imply erasure by confluence. For the reverse direction, actually unfold n−j times at each site, finishing K to G each time. Each free z is now a separate hole with its own terminal successor. Replay only the chosen open steps. No evaluation in a filling is forced, including when it becomes an operator.

**Independent critical check PASS.** The private theorem powerReviewReplay proves, for arbitrary name types A,B, merge f : A → B, m : T A and reduct ren f m →* j, that there is a single k with m →* k and j = ren f k such that for every type C and filling σ : A → T C, sub σ m →* sub σ k. The existential precedes all fillings. Give separate names to the initial free z occurrences and fix the other globals, especially y. Renaming does not change tree shape, so each surviving z corresponds to a separated name, possibly copied. The proof uses Recurrence.unrename, Red.map and Par.subst with reflexive fillings. The Option lift fixes each new binder. The checked theorem covers noninjective merges, open fillings and arbitrary internal reductions of the original open tree. The choice of historical sites, age invariant and mark transport are ordinary arguments, outside this theorem.

**Grammar and boundary (§3) PASS.** Substitution at a visible variable leaves slots alone. Under reduction, a prefix A c can contract only with a double lambda at A, dropping c and leaving the last production under the remaining application. That last production contracts by form substitution. All other steps descend into bodies, operands or slots. If a convertible representative had surplus free names, first take a common reduct with the actual open power. This gives a form with only the designated name possibly free. Substitution then gives forms for all positive multiples of m.

Even allowing special R leaves, a literal call cannot straddle a visible graft. The full root has application left, its prefix would need a single-binder P as a form, and a last-production root would need the visible body x D Q a (x x). The latter cannot be a leaf, and its final x x cannot be a visible form or a call. A root inside a slot or special leaf is allowed. In two presentations, full versus last production is determined by the left child. The ordinary presentation cannot match a special R at a visible root. Descending with fresh binders therefore aligns the slots and excludes free y if the ordinary slots are closed and the second presentation has y only in slots or special leaves.

**Most fragile arrow (§4) PASS.** After the first S cut and lift to A, every T lies in an arbitrary closed slot or strictly in an S tag. The T cut at a fresh large multiple N may introduce free y into either region. W need not be an ordinary form, and reduction of its S leaves need not preserve its presentation. Join W to an ordinary closed-slot form B of G^N y. Start the new S history at W with the edited tags, allowing just global y, and ages zero. Cut at B using r a multiple above the new ages. B_r is convertible to W with initial S leaves replaced by G^r z. This last expression has a form representative with no visible free y and no z in slots. Join B_r to that representative to obtain J with the same restrictions. Lift from B using separate successors at the visible z sites. This actual reduct of B is both an ordinary closed-slot form and J with special leaves. Aligned parsing eliminates free y. Confluence now gives an actual reduct of G^N y losing y. No preservation of a special-leaf presentation along W →* B was used.

**Cofinality, nesting and normal labels (§5) PASS.** First clean the S cut at an allowed n and lift. A T disjoint from S was already present before filling. A T containing S marks had those marks only in tags, so replacing them by free names still leaves a forbidden open R with fresh half binders. Coincidence is excluded. Thus every T is strictly inside S. In particular no S is inside T. Only this last, weaker property must persist. For example, take S = R(U(t),U(t)) with T marks in both tags. Reproduction leaves T copies in K outside the successor as well as inside U(U(t)). It does not put the successor inside T. More generally an outside contraction cannot import an S into a closed T. A T step uses only its own contents. An S reproduction has its new root above the retained tags of its right half, with any other retained T copies off that root. Incidental new syntax receives no mark. On the second cut choose an independently large allowed exponent for the longer T history. Cleaning and lifting would now put every surviving S inside T, impossible. With normal labels no marked call can be properly nested at all. The opposite call is literal and unchanged, so the first cleaning suffices.

## Limits and evidence

Root-cover §§3-4 compare two readings by tests despite edited labels. Here the extra hypotheses permit actual erasure via sequential lifts. C005 uses cofinal absence in closed fixed targets for its seeds. Here the tests apply to unbounded open powers, with no recurrent target assumed. No implication from unrestricted nonuniqueness to a test is established. The first outside-scope question would be whether a nonunique operator can fail both sufficient tests. A candidate would need to defeat the form condition as well as cofinal avoidance. No such search undertaken. Two adverse checks (nested reproduction and slot alignment), one Lean run, zero failed tests. No bounded search or seed. No review of separate formal grammar work.

Base 2d6fe3160a8816a06a16f183d0a870122a509a89 matched HEAD and origin/main. Formal tree 8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7, clean formal paths. Git 2.50.1 (Apple Git-155), Python 3.12.5, pinned toolchain v4.33.1. Slot exit 0 with warnings as errors. Printed dependencies propext and Quot.sound. No build.

    cd $REPO
    B=2d6fe3160a8816a06a16f183d0a870122a509a89
    S=swarm
    D=$S/C0/power-review
    U=$S/C0/proof-colour
    git rev-parse HEAD origin/main "$B":formal
    GIT_OPTIONAL_LOCKS=0 git status --porcelain -- formal
    git show "$B":formal/FrontierResearch/Recurrence.lean | head -65
    git show "$B":notes/resolution/root-cover.md | sed -n '/^## 3/,/^## 5/p'
    shasum -a 256 "$U"/{statement.md,powers.md}
    for f in notes/resolution/root-cover.md research/problem.md research/claims/C005.md formal/FrontierResearch.lean formal/FrontierResearch/Recurrence.lean; do git show "$B":"$f" | shasum -a 256; done
    python3.12 -B "$S/lean-slot.py" < "$D/lift.lean"
    # Helper runs LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/

SHA-256

    6632289454b74e8d4a21474863c766573d7b1c17762601369a7dac2f2814b7da  statement.md
    31a7117f3db141b4537dc423d8d6d28d58f496ae3500f0591ba641a1b6006bbc  powers.md
    72c7926b09ce950322687db9f7a01aad6841fa3c5a38414b6051563e1ac3ae0a  notes/resolution/root-cover.md
    86ff55661fbc492d6f164a1ed59b1f07595a10737e7b1f8ff44fc3801187d02e  research/problem.md
    36567876ed6231237141e9e495cc2eabf35b60cd2cdbb11fc540c6bccdac41e3  research/claims/C005.md
    3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c  formal/FrontierResearch.lean
    e877699cb877e13d7c6ae896b4b506937716c8578a8d5f76d128373c7173db66  formal/FrontierResearch/Recurrence.lean
    87635f6f931178fe52ceff43251ac1b1c3caa756bc80d8fc5a66ffa501027d9f  checkpoint.md
    d1228e6aa471c9f6e8ff7a81cc2413506ef0d7c00c3b00064aee1b17f9516c9d  first-verdict.md
    efcdcff8ebf9190879d1cdf607c00e87fb418c7d05c1a006757cc006b11aa4bb  lift.lean
    fc053cf1bd7d036d83189ebd4c15568e461e8f4f1a518754058bccfacd6050c2  lift.log

Released to C0. No retained paths or jobs. Private files only, no repository changes or public handoff.
