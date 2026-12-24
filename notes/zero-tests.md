# How many positions can an observer rule out?

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820228422) · [Symmetry](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820423140) · [What needs the collision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820507260) · [All syntax](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820575878) · [Review and checks](../reviews/zero-tests.md)

Here is one operational question about a fixed point A. Someone takes a reduct of Fⁿ z with z free and fills its z's with copies of a closed zero of class A. You see the **whole filled term**, the exact filler, F and n. How many positions must you name to be sure of including at least one original site? You can use arbitrary information about the syntax, even noncomputable information. You do not get the choice of source reduct.

For the [guarded swap](background-calls.md#a-one-level-cover-of-size-nine) the answer in a specified reduct cone is exactly 2ⁿ. Its earlier calculation counted paths chosen before seeing the finished term and gave at least 9ⁿ. Here we use a different measure. There is a matching upper and lower bound, and each of the 2ⁿ sites can be the **only** one that came from z.

For general F with a zero value and a hypothetical finite fixed count above one, there must be a fixed zero A and an integer p ≥ 1 with at least 2^⌊n/p⌋ disjoint possibilities. This holds in **any** chosen reduct cone of Fⁿ z with a common literal filler sufficiently far along in A. We give linear costs for synchronizing the whole family. In a second version with different reducts of the same filler allowed at the sites, **every** sufficiently advanced reduct of A has the ambiguity. These are necessary conditions in finite λβ. We also give a uniform restriction on tests of outputs on arbitrary zeros, and a reason the tests cannot supply a complete invariant of fixed classes. [TLCA 25](../research/problem.md) remains open.

## 1. A simultaneous comparison with costs

Equality means β unless we specify syntax. A cone is a term and all its reducts. A zero is a term having no abstraction reduct. Applications of a one-variable expression E mean substitution, so E⁰ z is z itself. Bindings are renamed to avoid capture.

Fix a closed zero A, a one-variable E with E(A)=A and suppose every Eⁿ z needs z, meaning no reduct loses it. Let m≥2, d≥1 and r≥0. Take a finite expression T on m free names. Suppose for each j that

    T(A,…,A) = A,                Eʳ(Tⱼ(z)) = E^(r+d) z,                         (1)

where Tⱼ fills the jth name by z and all others by A. The second equation must hold at free z. The names may occur many times, even under binders. We require no law for two simultaneous changes.

Write n=r+s+kd with 0≤s<d and k≥0. Denote complete development by D. This contracts the redexes already present, inside first. Write ⇒ⁱ for i rounds of parallel β, allowing idle steps.

**Theorem.** There is a constant c≥1 depending only on these data. Set h=c(k+1), N=mᵏ. Choose any b≥0, A⇒ᵇR and Eⁿ z⇒ᵇW. Then there is an open template on N distinct names with these properties.

1. Put the **same literal B=D^(b+h) A** at all names. The resulting closed term L is reachable from R within b+2h rounds. Put the free z instead at any one name, leaving the others filled by B. Each such opening is reachable from W within b+2h rounds. Each name has at least one occurrence.
2. One can replace B by **any** further reduct, still using one spelling everywhere, if no bound is required on the additional work. In particular the example can be made inside any desired cone of the filler, by increasing b before the construction.
3. L reaches D^(b+2h) A within 2h rounds. In every reduct reached from this last term in j more rounds there remain N disjoint nonempty groups of sites. Each site is filled by a closed reduct of B. Replacing all sites of any **one** group by z now gives an actual reduct of W, reachable in at most b+4h+j rounds. Here the different sites can have different spellings.

Thus among the terms in the question at least N positions can be required, even for a single specified literal B. The same lower bound holds for a collection of paths if a hit anywhere on one path counts, because all the sites are incomparable in the term tree. The bound applies to the common filled term even if one knows W, R and all N candidate histories, with only the correct history withheld. This is not a claim about the number of distinct β-classes of the source terms, which are all the same.

### The comparison used in the proof

A join of cost i has both arms of at most i parallel rounds to **one** term. Such comparisons compose by adding costs, by the parallel diamond rectangle on the middle term. Identical substitution preserves a cost. Substitution of compared arguments into the same context uses the maximum of their costs, even with duplication. We can compare finitely many β-equations at some common finite cost by confluence. All of these statements allow free variables.

For u⇒v the [triangle](../formal/FrontierResearch/FastestPoint/Development.lean) gives v⇒D u. Applying this also to the new step gives D u⇒D v. A path u⇒ⁱv gives v⇒ⁱDⁱ u by induction. In the induction step u⇒w⇒ⁱv, first reach Dⁱ w from v and then develop w⇒D u through i applications of D. Hence for a join of u and v of cost h,

    v ⇒^(2h) Dʰ u,               u ⇒^(2h) Dʰ v.

If v⇒ᵇv′, then v′⇒ᵇDᵇ v⇒^(2h)D^(b+h) u. This uses the triangle on the paid paths, not a length estimate for arbitrary conversions. See [Lean checks](../experiments/captured-arguments/zeros_lean.py), including `advance`, `Meet.cone` and `Meet.back`.

### Growing at the leaves

Start the open tree V₀ at E^(r+s) x. At each step replace **every free leaf name** by a fresh T, using the same new names across its copies. The addresses are words of length k on m letters. Different words use different variables. Write Vₖ[*] for all names filled by A and Vₖ[w] for the opening of word w at z. We have joins of cost at most c(k+1) between Vₖ[*] and A, and between every Vₖ[w] and Eⁿ z.

Indeed the finitely many initial comparisons are immediate from fixedness or identity. At a new level compare Vₖ₊₁[wj] with Vₖ[w] after substituting Tⱼ(z) for z. At the other old leaves compare each fresh T(A,…,A) with A in parallel, at one fixed cost in total. Lift the induction comparison with that substitution. This gives Eⁿ(Tⱼ(z)). Apply (1) under E^(n−r) at one more fixed cost. The all-A case needs only the first comparison and induction. Take c large enough for the bases and both fixed costs combined. In particular this proof does not have a separate linear charge for *each* of the other branches. The [word calculation](../experiments/captured-arguments/zeros_lean.py) checks this step on actual terms, written with the newest letter first.

Take D^(b+h) Vₖ as the template. Complete development commutes with filling variables by terms that are not literal lambdas, developing each filling as well. This follows by induction on the exterior. No new redex across a variable boundary is present at the start of that round. To iterate, use zeros and plain variables, which retain the required property. See [the substitution proof](../formal/FrontierResearch/JoinCost/Expose.lean). The two applications of the triangle give assertion 1 on the very same developed open template, with all the indicated fillings. If a name were lost the corresponding reduct of Eⁿ z would have lost z. Reducing the other copies further gives assertion 2.

For assertion 3 the reverse comparison gives Vₖ[*]⇒^(2h)Dʰ A. Apply D^(b+h) to this path. Project the resulting steps and the j additional rounds through the marked B terms. A contraction cannot use a marked reduct of a zero as a binder. In a parallel step project the premises first, keeping the marks disjoint, then perform any selected exterior root. Internal steps of marked subterms can be skipped on the opening, exterior steps can copy or erase marked subterms. This is the [zero substitution calculation](../formal/FrontierResearch/OpenLabels/Fill.lean) on the same concrete step for each group. An application inside a different group proceeds normally. The opening of each group therefore takes at most one parallel round per whole round. A whole group cannot disappear because the opened term has to retain z. This proves the theorem.

## 2. From fixed count to a uniform bound

Suppose F has a zero value and the fixed count is finite and above one. Then F z has no weak head normal form. A binder would persist at the zero-producing input. A variable head gives infinitely many fixed classes by [C002](../research/claims/C002.md). Hence all outputs of F are zeros, by the infinite open head computation. Every Fⁿ z needs z. A reduct losing z would give the same value at the two fixed points.

Take the [bare calls](last-arguments.md#1-reading-a-collision) with distinct **normal** tags. Some two collide in a class A. No marked call can then contain an opposite mark, even inside a tag. With p positive and at least every generation on the two paths, take their common reduct and put F^(p−i) x or F^(p−i) y at each respective mark of generation i. The two separate edits with the other input A give Fᵖ x and Fᵖ y **openly**, and at all-A the result is A. This is [the two-reading argument](background-calls.md#1-where-the-two-open-readings-come-from). It gives (1) at E=F, m=2, d=p, r=0. In particular **one p works for all n** in the opening bound.

Further, if one has (1) with d=1 for every m, allowing r and c to depend on m, then the lower bound beats every fixed exponential in n. Given any fixed base choose m larger. For n≥r there are at least m^(n−r) groups. For each chosen m the estimate of §1 costs linearly many rounds. We have not bounded c over m. Even so, for every function g(n) tending to infinity and every fixed base, the estimate for that base eventually holds in **every** reduct of D^⌈n g(n)⌉ A. This last assertion uses b=0 and the persistence in assertion 3.

## 3. Tests of actual zeros

There is a related consequence for observations of Fⁿ Z for arbitrary closed zeros Z. It is useful to separate what needs a collision from what follows merely by unfolding a fixed point.

**The syntax tested.** At a raw closed zero take all *maximal proper* subterms that are closed zeros in their own right. A subterm using an enclosing binder is not closed. Keep all the surrounding syntax, leaving a separate hole per position. Call this tree S. A test has any set of states. At a state q and tree S allow any collection of alternatives. Each alternative lists demands to apply specified states to specified holes of S. A state is just a name for a rule, not an oracle on the hidden filling. No alternatives means rejection. An empty list of demands is immediate success at this tree. For each demanded state evaluate the whole procedure again at the corresponding closed zero.

Use the least admission relation on states and β-classes of closed zeros. The rule for admitting q at X needs a representative of X such that at **every** reduct, the tree permits an alternative whose demands are all admitted. The choice may depend on the reduct. Proofs may branch infinitely and must be well founded. In particular a proof comes with smaller proofs for every demand of the chosen alternative at every reduct of that representative. The definition is on classes, but each tree is inspected on literal syntax. We may impose no effectiveness restriction on the rule table. In a deterministic test there is at most one alternative at any tree and state.

**Changing a zero.** Take a term with some distinct closed zeros at marked sites, now opened to separate free letters. At an application context including a site, closedness of the fragment is unchanged by changing its fillings to other closed terms. For a closed fragment its property of being a zero is unchanged when **all changed fillings are zeros**. Indeed either binder computation projects to the open term then replays with the other zeros. The binder itself cannot come from a zero. This also works for a fragment consisting of one marked site.

If the whole term is a closed zero and every marked site is proper, the surrounding tree S is therefore identical across these fillings. Every site lies in or at one of its proper zero holes, so the tests cannot inspect the altered syntax before demanding a hole. At each corresponding hole we again have a common expression with some zero arguments. When using this observation after reduction we compare the holes **at that endpoint**. For example (λx.x x) Z → Z Z can change the number of holes. We never transport a rule selected before the step to the new tree.

### All complete histories already agree

Suppose F takes zeros to zeros and F z ≠ z openly. Consider any two infinite sequences Xᵢ,Yᵢ of closed zeros with Xᵢ=F Xᵢ₊₁ and Yᵢ=F Yᵢ₊₁. Then for every common context H giving zeros, H(X₀) and H(Y₀) agree on **all** the tests just defined, including nondeterministic ones.

First note that F z cannot reach a lambda by substitution. F z cannot reach z by assumption. No reduction from H(F z) can give the entire free z. Keep the F z boundary, initially at each use of the input in H. Since it cannot supply a binder all z positions remain inside such boundaries, and a whole z would require F z →* z.

Induct on a proof at H(X₀), allowing both sequences and H to vary. Join H(F X₁) to the witnessing cone, then project through X₁ to obtain a reduct M(z) of H(F z). The actual term in the cone has independently reduced X₁ copies in M. The spelling M(Y₁) still represents H(Y₀). At any further reduct of it, project back to an exterior M′ and replay the same exterior steps on the X side, with its current fillings. This gives a reduct in the witnessing cone. No exterior M′ can be just the variable by the preceding paragraph. The raw surrounding trees therefore agree. Choose the same alternative as on the X side. At a corresponding hole the two actual fillings have classes H′(X₁) and H′(Y₁) for a common context H′, since internal changes have preserved the inserted classes. H′ can omit or repeat its input. Apply induction to each smaller proof, starting at the next index. This proves admission at H(Y₀), and the converse follows by exchange. We used a join from the chosen representative, not a forward unfolding from an arbitrary spelling of a fixed point.

This result includes fixed points and periodic cycles of zeros even when there are infinitely many. So disagreement on fixed zeros alone is too weak a target for these tests.

### Finite count gives one power for all deterministic tests

Under the hypotheses of §2, for every closed zero Z and context H giving a zero,

    if H(Fⁿ Z) passes q, then H(X) passes q at every X on a complete
    backward history of zeros, provided 2^⌊n/p⌋ > b(q).                     (2)

For deterministic tests take b(q)=1 for every state. For the more general version put a positive integer b(q) at each state. For any given tree at q, an alternative costs the maximum of 1 and the b's of the states in its demands. Require the **sum** of the costs of the alternatives to be at most b(q), separately at each tree. This counts the choices along one line of descent, not the number of demands made in parallel. In particular **n=p suffices for every deterministic test of every depth**, at every Z and H.

Here is the transfer used in (2). Consider a common open term M and a central assignment of closed zeros. Give it N other assignments of closed zeros, called edits, each differing from the central one only on its own disjoint set of names. Assume the central term is a closed zero. If all the edits pass q and N>b(q), then the centre passes q. Induct on the maximum height of their N well-founded proofs, using ordinal heights if necessary.

For each edit join to its witnessing cone and project through the zero insertions. Join all the resulting reducts of the same open M, preserving the actual cones by replay of the exterior steps with their existing fillings. At this common open reduct use the central assignment. If this or any later exterior can become a single letter, at least one of the edits has not changed that letter. The central term is then in the very same class as that edited term and passes q. This case proves the conclusion for the class. We do not require the rule to work on that very spelling.

Otherwise each reduct on the central side projects to an exterior with only proper sites. Replay it on all N edited sides. We get one surrounding tree for all of them. Each edit chooses an alternative, so some alternative has more edits choosing it than its cost. For every demand of that alternative use just those edits at the corresponding hole. The centre and the edits are again given by a common context of zeros with disjoint changes, allowing copies or absent letters. Each chosen proof has decreased, so the new finite maximum is smaller. Induction supplies the demand. This proves the transfer, including when there are no demands.

To apply it, use the tree Vₖ of §1 with the parameters of §2. Fill all positions by A, then change one name at a time to Z, all its occurrences together. This gives 2^⌊n/p⌋ disjoint edits. Inside H they all give the class H(Fⁿ Z). The centre gives H(A). Pass from A to X by the complete-history argument. More generally (1) gives the same transfer with mᵏ in place of 2^⌊n/p⌋ and with A in place of X even without any history assumptions. This application uses the β equations alone.

## 4. Exact bounds and a counterexample

Use the guarded transposition of [Background calls §7](background-calls.md#a-one-level-cover-of-size-nine). Write I=λi.i and [x]=λk.k x I with k fresh. Define

    P = λd a b.b (λy h.a (λx g.g h d d [y] [x])),
    R(x,y) = P P [x] [y],
    D₀ = λd.R(d d,d d),        A = D₀ D₀,        F = λx.R(x,A).

Here D₀ is a term, unrelated to development. Eleven head steps take R(x,y) to R(y,x) at free inputs. Thus R gives zeros and A=F A by its first step to R(A,A). The template R has (1) with m=2, d=1, r=0 and E=F. All the deterministic transfers from any F Z on a zero Z hold at A, and hence on every fixed point. Yet the delayed solutions have infinite range by [Finite sites](finite-sites.md). Each reduct of the open swap has exactly one x at bounded depth. In particular even the positive assertion on **all inputs of one application** in §3 does not complete the missing implication to β equality.

Here is a stronger check on this example. At **every** reduct of R(X,Y) with zero arguments there are exactly two maximal proper closed zero subterms. They are the two arguments up to order and reduction. To verify this, project through X,Y. The [finite check](../experiments/captured-arguments/zeros_check.py) exhausts the graph of R(x,y) on distinct free names. It has 54 vertices and 86 individual contractions counted by source and redex, including under binders. Each contains one x and one y. At all 704 occurrences of other proper subterms with no free variables except possibly x,y, the weak head path reaches a binder in at most four steps. Those paths still work after substitution. A proper fragment using some outer binder remains open relative to that binder after the substitution. This proves the assertion, allowing arbitrary reductions inside the two inserted terms. The small enumeration is part of this proof for the specific swap.

**Exact position count.** Use the cone beginning at Wₙ=R(Wₙ₋₁,A), W₀=z, a reduct of Fⁿ z. In a reduct of Wₙ there is just one z, by projection through the inert operands (treat z as a new inert constant for this argument). Fill it by any closed zero. To locate the old z in the resulting term, go down n levels through maximal proper closed zeros. At each visited parent with exactly two such holes retain both choices. Stop a branch if it has any other number. The particular path to z always survives by the preceding check at each level. It ends at the very root of the substituted term. At most 2ⁿ positions suffice, even though an irrelevant branch could have a rather different structure.

Conversely, take the full binary R tree of height n with literal A at every leaf. It is a reduct of A. Opening **any** single leaf to z gives a reduct of Wₙ. Use the transposition to choose the next side and expand the unused A argument into the all-A subtree. Apply this recursively along the chosen path. Thus exactly 2ⁿ can be needed at this cone. Each leaf is a separate possibility even with no choice of spelling at the other leaves. There is no algorithmic assumption in inspecting zero status for the upper bound.

**Exact choice threshold.** Take Z=Ω=(λx.x x)(λx.x x). Use state q₀ demanding the literal tree Ω without any holes, with no further demands. At qᵢ₊₁ require exactly two holes and choose one of them for qᵢ. The costs are b(qᵢ)=2ⁱ. Then Fⁿ Ω passes qₙ. Use the Wₙ spelling with Ω at z, the two-hole calculation and induction. But A fails qₙ for every n. Join any supposed witnessing cone to R(A,A). Every term on the latter side still has the two holes, both of class A. This excludes q₀ and forces a smaller success at A at every other stage. Hence the strict threshold in (2) cannot be changed to a weak inequality just from the two readings at p=1.

This example has the full binary symmetry and an exact exponential bound at every power, with infinitely many β-distinct fixed points indistinguishable by these tests. The next question is whether finite count would force **higher branching even after allowing nested readings**, as proposed in [the separate investigation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820672687).
