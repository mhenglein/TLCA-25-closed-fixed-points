# C0/rank-check · independent review of §§21-22.9

**Ordinary PASS.** On the supplied definitions, for every closed F, if E(z)=F z has finite width and belongs to any finite level then the total number of closed β-fixed classes of F is ℵ₀. At positive level even one fixed class containing Tₕ = Delay.point h F for unbounded h is excluded. No premise that two different fixed points have already been found is needed. The split in §22.9 also suffices under its stated hypotheses. This does not show that arbitrary F, or arbitrary putative finite nonunique examples, satisfy a width or level test.

I recorded the [independent verdict](../../../../reviews/dec27/coordinator/rank-check/first-verdict.md) before consulting other assessments. No other private reviews or handoffs were used. The result is a reconstruction of the ordinary argument with the supplied internal rank and delayed-call facts. The [Lean replay](../../../../results/dec27/coordinator/rank-check/observations.md#out-1) checks the visit lemmas only.

## Scope of the test

At an empty-stack push i write Cᵢ(z) Dᵢ(z) for the actual inlined application, numbered from zero. The operand is independently live if Cᵢ(z) y cannot erase fresh y. A variable is needed if no reduct omits it. Width counts individually necessary z sites after separately naming the occurrences in any one reduct, taking the supremum. Level zero means E →* z. At level n+1 require open root activity, ranks tending to infinity on the root pushes, and infinitely many live operands of level n. The limit is essential for the cofinite projection step. Unbounded ranks alone do not supply a tail.

For i<j, P(i,j) probes only the operand of the actual i invocation. Replace it by y and require the j visit to be reached before entering that argument and its operand to reduce to y. Hence

    P(i,j)  implies  Dⱼ(z) →* Dᵢ(z).

Indeed the run with y substitutes back to the same deterministic visit with the old operand. The path to y then substitutes to the claimed reduction. This uses the open expression, so the implication is stronger than equality at a chosen fixed point.

**Adverse case.** Write A = λr p.r r p, D = A A z and M(u,v)=A A (λh.h u v). In

    (λx.(λu.(λv.M(u,v)) x) x) D

push 0 supplies D and the next two pushes save copies of it. Probing 0 makes the operands at 1 and 2 both y. Probing 1 alone leaves the operand at 2 equal to D, which has no free y. Thus P(0,1) and P(0,2) hold while P(1,2) fails. The tempting implication from equal or copied operands to P is false. The proposed argument never needs it. In particular failure at (1,2) means the other copy was outside the invocation at 1. This is a local check on the probe convention, with no assertion of a counterexample to the hypotheses. In the empty-stack boundary (λx.x) D, entry gives exactly D as the remaining program. Its suffix must be counted at its own level. Entry on a nonempty stack would instead trap the pending outer argument because D is a zero.

## Visits, sparse returns and width

**§21.1-3.** A marked closed zero can be moved, copied or erased as a whole, and internal work keeps its whole resulting boundary. Merging at a common root does occur. The alternating triangles between a parallel step and its complement give the same selected images as full development, by carrying each original bit through substitution separately. For a subdivision of a development, the same check applies after advancing a stage. Redexes newly present after the first part and surviving the rest develop first in the translated path, then the remaining new redexes of the combined target. The two sets together develop the complement of the old remaining redexes there. Equivalently mark origins on the application nodes and develop the two disjoint sets with their residuals. This is why a chosen residual square transports the selections consistently. No identification of arbitrary paths to the same endpoint is justified.

Take eventual unions and inclusion on the full development chain. A common positive lower bound can be represented at a stage inside the literal intersection, and some one of its finitely many bits must be nonerasable. At the B slots of F B this is precisely independent need by zero projection. Therefore any finite family below the input mark α has at most 2^w different elements for width w. A return Dᵢ →* z puts its whole operand selection Kᵢ below α, nonzero for a live return. Conversely an actual coincidence with an α descendant projects the internal history of that operand to a path to z. External B copies cannot enter a closed operand. This step requires coincidence of positions, not just convertible subterms.

A fixed proof loop moves all late retained operands by its one induced permutation, since the finite prefix residual square ends at an uncontracted application with separate child reductions. Under a repeated delayed class, the almost-disjoint translates of §13.4 and closure by the input-only comparison in §20.1 give a nonzero shift when returns are infinite. Reverse if needed. Equal nonzero selections at two late live returns in one residue force an arithmetic progression, impossible for a return set admitting infinitely many pairwise almost disjoint translates. The main result also follows without this direct-limit argument or the density test, using §§21.4-5 and 22 below.

**§21.4-5 and §22.2.** A retained pair keeps the fresh-probe answer in both directions. Matching the supplied executions does not assume the opened execution can complete. At a loss of the first operator lambda on opening, weak head factorization rules out success on the other side as well. A closed zero used in place of another letter cannot manufacture y. Give independently filled occurrences distinct names first. Identifying those names with one z cannot create a redex and never identifies y. The same reflection thus works for unequal closed zero fillings.

By the dependency rank rule of §5.2 a single contraction deletes only immediate-pop bundles and preserves the dependency edges among survivors. Any loss on an ending path is confined to its initial rank-zero owner. For a fixed finite script use its finite single-step length as a bound. Ranks tending to infinity therefore give a cofinite image of the strictly increasing lift of target visits. Its index is eventually k+u for one integer u. For finitely many aligned openings of X, their active runs specialize to X without entering the free letter. The one actual pair at k<l consequently tests

    P_X(k,l) iff P_E(k+uₐ,l+uₐ)

for every group a past the maximum of the finite thresholds. Distinct shifts imply a positive eventual period of P_E by translating the pair of indices. At push k the operand of X restricts each group to an opening reducing from D_{k+uₐ}. The application itself cannot be a marked zero, since the opened run would have reached its free letter. No other strict ancestor of its operand exists there. A subsequent merger within that operand would also be a merger in X.

For live level-zero children an infinite subset with no forward P pairs would give arbitrary width. Normalize each chosen operand to z before supply. The later head run never uses such an operand as control. Otherwise the bare variable or its head spine would stop the infinite root contractions. Hence these normalizations delete no later visits. Rename each normalized occurrence separately. A later normalization returning an earlier fresh letter would witness the forbidden P by identifying the other names and projecting away the intermediate normalizations. Each new name is needed by independent liveness. Need persists under reductions and splitting of other names. If all the copies of one such name were separately erasable, finite confluence would erase all of them together. Thus the count gives a width lower bound even when a name has many copies. This proof assumes no positive period. With a fixed period a successful link at a multiple of that period transmits returns along a progression, regardless of spacing.

## Higher levels and the uniformity repair

**§22.1 and §22.3-4.** A group is a set of disjoint whole closed zero sites whose replacement by z gives E up to open β. Different groups may nest but may never merge at a common descendant in any continuation. Bring a finite family of openings to actual reducts of E by successive joins, lifting a chosen open path and projecting it for all other groups. Internal work at a marked zero projects to identity. A group cannot vanish since E needs z. At level zero align all openings to z. Two groups would then both occupy the entire root, so the bound is 1.

Need and width pass through every selected live zero operand. A surviving copy of such an operand still needs its distinguished name. An outer erasure of all copies would erase the independent probe. Splitting free variables preserves the zero property because any newly reachable lambda would survive reidentification. Thus the child's width is bounded by the parent's.

Take least level n+1. Infinitely many live operands remain with least level n, since otherwise one smaller level already occurs infinitely often. For n>0 these are active. A first entry on an empty stack would give one of them literally as a suffix of the parent run, carrying all its subsequent live visits. The parent already has the rank limit. It would have level n, a contradiction. A nonempty stack rules out entry by the zero property. Thus at later j the copies from i are intact in Dⱼ=L(z,Dᵢ). If P(i,j) fails, L(z,y) cannot reduce to y.

Fix **one** finite witnessing descent in Dⱼ, taking a live child of the specified next lower level at each stage and finally a path to z. For each earlier i with false P the same descent cannot end inside a copy passed from i. At the top, first empty-stack entry would give L(z,y) →* y. At a later positive level r<n, first entry gives a literal suffix and would make Dᵢ level r, since Dᵢ itself has the required rank limit. Selecting the entire copy fails by the same level inequality. At level zero project the final path through the intact active zeros. A copy cannot reduce to z. This covers multiple copies of one earlier argument even when they follow different paths. It never asserts equality of dependency ranks after inlining.

Consequently the terminal comes from an originally unrenamed occurrence outside **all** earlier selections. Distinguish that occurrence by lifting the path with split names. Its final letter is necessary by liveness propagated outward through the selected zeros. Renaming all still-fresh occurrences in the new operand together preserves that need. Earlier names persist by reidentification. As in the base case, separate erasure of every copy would imply joint erasure. Therefore no infinite forward-P-free subfamily exists at finite width.

**§22.5-6.** The quantifier order in the repair is correct.

- For an eventual period s>0 choose an infinite residue of eligible visits past its threshold. Find a successful i<j there and set t=j−i. Iterating the same two-visit law translates the link by t repeatedly. Thus D_{i+mt} →* Dᵢ for all m≥0. Fix the smaller-level bound b of Dᵢ. More than tb openings put b+1 offsets in one residue modulo t. A sufficiently late k puts all those k+uₐ on the progression. Their restricted groups are nonempty by need and remain separated, contradicting b.
- Without a period, if every eligible i had finitely many later successful j, greedy avoidance of the finite union of previous successor sets would construct an infinite forward-P-free subset. Hence **fix i and b before choosing X or its openings**. For any b+1 openings all shifts equal a common u. Choose a successful j from this one i beyond all the finitely many thresholds plus u. At k=j−u every restricted opening is β-equal to Dᵢ. This contradicts b. No bound uniform over different children and no common stabilization time over all X is required.

## Delays, total count and split

**§22.7-8.** If the whole count were finite, unbounded h would give Tₕ in a single fixed class V. Every fixed representative is a zero by activity and confluence. No representative W in a fixed class is recurrent. Otherwise choose a smallest one. Confluence and recurrence give F W →* W. Projection through W in F W forces a surviving proper reduct of W inside W, by need and exclusion of a bare z at the root. This smaller reduct is recurrent as well, a contradiction. No assertion about a λ-definable test or nonconstancy on all closed inputs is used.

Start with X=F B for B in V, marking B. With any finite positive family of separated openings and all fillings in V, every reduct retains a proper closed zero. Hence the pending Pₕ in §12.1, which has none, is blocked. With d the least left parallel cost to a join, nonrecurrence gives d(X,Δᵗ X)=t. A cheaper join forces a later development back to an earlier one, and iteration and cofinality would give recurrence. Thus d(F Tₕ,Δᵗ X)−t is nonincreasing and bounded below by −d(X,F Tₕ). At stabilization t set l=d(F Tₕ,Δᵗ X). The cost equivalence and mandatory h-round prefix of the supplied delay give

    X →* Δᵗ X →* S=Δˡ(F Tₕ),
    d(Tₕ,Δ^(t+n) X) ≥ h+l+n   for all n≥0.

Choose h>max_U d(U,X) over the finitely many old marked subterms U before picking t. At S each old descendant W is a reduct of Δᵗ U. The new marked family consists of the Δˡ Tₕ copies. If a surviving pair ever merges, their sites at S must be nested or identical. The inner site opened to a variable in the outer one must admit a reduction to that variable, by tracking the actual surviving lineage through copies. Disjoint closed zeros cannot enter each other. When W surrounds the new site this gives W →* Δˡ Tₕ. In the opposite nesting, full development of the transparent gap reaches its variable after some n. Development commutes with the zero filling, giving Δ^(l+n) Tₕ = Δⁿ W. Either way

    Δ^(t+n) U →* Δ^(l+n) Tₕ
    d(Tₕ,Δ^(t+n) X) ≤ l+n+d(U,X) < h+l+n.

This excludes future merger even if the cost of making a gap transparent is arbitrarily large. Adding the new group contradicts the finite bound by induction. At level zero F z →* z already fixes all closed arguments. The proof does not classify the other fixed points, require them to be delayed calls, or quotient by observational equality. Every extra closed β-class is allowed. Countability of finite syntax gives the upper bound.

**§22.9.** If P(z,z) =β F z openly, F z is active and P(x,A) meets the test for a closed zero A, project need of x through A. Identifying letters preserves the resulting diagonal need by lifting any supposed erasure. For any other closed zero B, projection and replay preserve exterior x occurrences and individual erasures. At positive level the root run cannot enter A on a pending stack, nor at empty stack since that would lose x. It has identical outside visits and ranks after replacement. Liveness transfers by the same zero projection and the level transfers recursively in the children. Align all diagonal openings to actual reducts of P(z,z), then lift each separately to the two letters. Keep just the x positions. The other positions have fillings in V and may be replaced up to β by the same B in V. This yields separated openings of P(x,B) contradicting its finite bound. No uniform bound over all possible V is needed.

## Evidence and limits

One ordinary reconstruction with the copied-operand and empty-stack challenges above. One unmodified Lean stdin replay, PASS, no failed jobs. No new implementation, builds, search, seed or bounded numerical inference. The closest supplied result, §13.4, excludes positive-density returns via incompatible translates. Here the fresh-name argument and the one fixed child in §22.6 allow arbitrarily sparse visits and nested finite levels. The earlier uniformity objection in §22.5 is discharged. No failed implication remains in the assigned ordinary route.

Reuse.lean lines 348-506, 617-728 and 781-913 use actual inlined root visits. Geometry.Reuse.pair transports tests across two matched endpoints of a single plan, allowing intermediate deletions. Match.reflect handles failure to reach the second visit under the probe. restore requires zero fillings, with all nonprobe images locked against the probe. Test.advance requires a return at the first visit, and progression assumes all visits and a tail shift implication at the chosen distance. The stronger open child reduction uses the substitution calculation inside transmit before its final composition with the first return. The fourteen printed declarations use at most propext, Classical.choice and Quot.sound. These checks do not prove the rank tail or finite-width induction. The first unmechanized bridge from this replay is the cofinite lift from the intrinsic rank limit for finite scripts. An exact next falsifier for that bridge would be a fixed finite script deleting root visits of arbitrarily high initial rank. The ordinary dependency projection precludes it. The library delay prefix and calibrated cost facts were checked as stated in the supplied §§12-13, without independent replay of their external sources.

Base and origin/main matched. Formal tree `8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7` clean, Lean v4.33.1. From $REPO

```sh
S=swarm
D=$S/C0/rank-check
U=related/geometry/scalar
git rev-parse HEAD origin/main HEAD:formal
GIT_OPTIONAL_LOCKS=0 git status --porcelain -- formal
shasum -a 256 "$U/report.md" "$U/Reuse.lean"
sed -n '1038,1238p' "$U/report.md"
sed -n '134,151p;262,269p;383,394p;608,624p;649,751p;820,828p;1001,1010p' "$U/report.md"
python3.12 -B "$S/lean-slot.py" < "$U/Reuse.lean" > "$D/reuse.log" 2>&1
# Helper executes LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin in formal/
```

SHA-256

```
ab7d1adc409daa5463a84434aab6795c6fa3f2d736e5e3284f5c9cc02a8f63e6  scalar/report.md
9ca7d7c5746dee1dd83cad204f309a1c2e3cb4e9973b601a1aa20c4d42c26b37  scalar/Reuse.lean
25e925aeb3bb2d68eba27c6e6682144ac211a01c7d76273a0ada1bee3aa32ba1  checkpoint.md
bc9b3fd0e8d70b4fc828b376ef5b671c07dbca37722ada6490179cfba6f776c9  first-verdict.md
87cdce9e0a04d374a6271e75ed472cb9c981711f659e63d19287a911b0342fd4  reuse.log
```

Released rank-check to C0. No retained paths or jobs. Private evidence only, no repository or external writes. Repository-wide checks and reproduce.py NOT RUN.
