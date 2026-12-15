# Arguments that are passed forever without inspection

15 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723412859) · [Cancellation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723476866) · [Stack test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723517017) · [Strengthening](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723558754) · [Review](../reviews/long-arguments.md)

Call two closed terms related, writing P ∼ Q, if one can pass between them by finitely many steps of the following kinds.

* Convert by β.
* In a finite context replace a closed positive-period point of a closed operator of **finite fixed count** by any other such point of the same operator. Periods can differ. Operators can change between steps.

All steps preserve closure. This is a congruence on closed terms, allowing contexts under binders. We can use the same replacement in any finite number of holes. We make no decidability assumption. By the [tree and rate theorem](divergent-cost.md#5-consequences-of-finite-count), related terms have the same Berarducci tree in every context and the same limiting rates on corresponding divergent segments. In particular different closed normal forms are unrelated.

**Cancellation.** Fix any closed R. Put

    D = λd z w.d d z w,                Z(P) = D D P R.

Then **Z(P) ∼ Z(Q) if and only if P ∼ Q**. The forward implication also works for β-equality with β-equality as conclusion. At a single operator of finite count we get an actual closed extractor on the two proposed points. If Z(P), Z(Q) are periodic, there is B with B Z(P) =β P and B Z(Q) =β Q.

The machine never dispatches P or R. All Z(P) have the same infinite control trace and bounded stack height. In §3 one can even arrange the independent fillings of [A137](finite-sections.md) simultaneously for all relevant observers. Yet no two Z(P) with P from different normal forms can be periodic at a common operator of finite count. This still holds after wrapping the two inputs in arbitrarily many more layers of Z. Below we also treat unbounded recursive levels and give a separate test for constancy on a whole image of an iterate. These are ordinary proofs. [TLCA 25](../research/problem.md) is open.

## 1. A configuration preserved by conversion

Use the [closure machine](pointed-tests.md#1-the-cost-of-an-observation) with no sharing of work. An application pushes its operand. A binder consumes a pending argument. A bound variable costs a visit for each link followed. A completed push runs from the application through the corresponding pop, including both endpoints. Its length L counts visits. Its height h is the maximum increase over the stack height just before the push. Call the latter absolute height the **level of the slot**, numbering the first push zero.

At a push read the operator A, operand B and the already pending list C₁,…,Cₖ from top to bottom. Inline each finite environment. Starting at a root term T the calculation so far gives

    T →* A B C₁ … Cₖ.

Indeed a pop is one head step, a push or lookup leaves the assembled term unchanged. Reading a closure never evaluates its contents. After descent to another segment this calculation starts at the selected closure.

**Survival.** Across a fixed conversion of b single steps, every completed push with L > 2·4ᵇ survives. Its slot level agrees exactly, its height changes by at most b and its length changes by at most a factor 4ᵇ. **The entries A, B and all Cᵢ agree individually up to β.**

Recall [local replay](divergent-cost.md#completed-intervals). One contraction deletes visits to its own application and binder consecutively and visits to the bound variable. Between retained visits at most three visits are deleted, and a deleted push has length two. For a surviving interval the final pop is retained, giving the factor four. Thus the given threshold prevents deletion at any stage, also when reversing steps. A frame pending at a retained visit cannot be deleted, since a deleted push has no intervening visit before its pop.

For the assertion about syntax, inline the environments on both sides at each corresponding visit. An unchanged closure outside a substitution can contain copies of the contracted redex, which can be contracted in each copy. In the body the removed binding is now substituted literally. A lookup of that binding enters the operand with its old environment, just as the inserted copy does by freshness. These are precisely the application, binder and lookup cases of the replay. They preserve corresponding inlined values up to β by finite substitution. At a surviving application this applies separately to its two children, since it is not the contracted root. Pending operands were stored at earlier corresponding pushes. The proof also works with free variables. For a descent at a display or a permanent frame keep the same fresh names and the same visit comparison, as in the [tree proof](divergent-cost.md#1-the-machine-and-its-observations). One does not charge a new conversion of expanded environments at each descent.

## 2. Bounded levels and cancellation

For a divergent segment with a specified slot level, consider the following property of an arbitrary set L of closed terms.

> There are completed pushes of arbitrarily large length at this slot level with operand in L.

Initially take the root segment of closed terms. If L is closed under ∼ and the segment misses at least one finite limiting rate, the property is invariant under ∼. A rate means a limit of log(length)/h on intervals with h tending to infinity. In particular a bounded stack misses every rate.

For β use §1. For one generating replacement write the two sides as H[X], H[Y] with X,Y periodic for F. Run H on the ordinary infinite unrolling of F, with successive copies of F at generations 0,1,… . A finite prefix is read in H[Fⁿ v] once n exceeds every generation used, with arbitrary terminal v. By [§§4–5 of the divergent computation proof](divergent-cost.md#4-passing-to-an-arbitrary-periodic-solution) the corresponding segment is infinite. If it visited unbounded generations both sides would have every finite rate. Fix N above all generations used and divisible by both periods. The entire segment of H[Fᴺ v] runs identically with v free or filled. At any given push the entries in §1 are finite contexts in v, since inlining the environment at finite time is finite. Thus at X and Y the operands are related. The slot levels and durations are identical. Return to H[X], H[Y] by the two fixed conversions. Arbitrarily large lengths still tend to infinity.

The missing rate persists along a finite chain. Now in Z(P) each round pushes w, z, and the second d in that order, with the literal R, P, D in the initial round. After j previous rounds the operator follows j aliases to D. Each of the three pops binds the next variable. Thus the height never exceeds three and the push at slot level one always carries exactly P after inlining. Its length is j+4. Apply the invariant with L the ∼-class of P. This proves cancellation, with the reverse implication by congruence. For conversion alone use §1 with the β-class of P.

For two periodic points Z(P), Z(Q) of a single F use the common cut with H the hole. Choose **one** ordinary push at level one long enough to survive conversion on both sides. Such lengths are unbounded by transfer from Z(P). Abstract its operand in the free terminal v to get B. The two values are β P and β Q respectively. In particular the test need not decide whether an arbitrary closed term belongs to the congruence.

## 3. Passing the independent filling test

Take J of [A137 §5](finite-sections.md#5-ten-positions-and-arbitrary-closed-fillings). With the payload inserted, J(z) retains exactly one free occurrence of z in every reduct, yet J(t) has one β-class on all closed fillings t. This uses the [list classifier](../research/claims/C021.md) with one block containing all closed terms. Put

    R(z) = Ω (J(z)),       R = R(I),       E(z) = D D P R(z).

Here I = λs.s and Ω = (λs.s s)(λs.s s). Every reduct of R(z) retains the one occurrence, and replacing it with any closed term still gives R up to β. R(z) has no abstraction reduct.

In D D P v with v fresh, no reduct loses v. Otherwise §1 would give, in a v-free term, an operand β-equal to v from a sufficiently long setup push at level zero. This contradicts confluence. Reductions with R(z) in place of v lift to reductions with v free plus internal reductions of the surviving copies. A copy cannot supply a binder. Thus E needs z, and independently replacing every free occurrence in any reduct by arbitrary closed terms always gives Z(P) up to β.

The same witness works after **every** closed observer H that is nonconstant on closed inputs. The marked E(z) cannot expose a binder, by its endless head computation. If every mark disappeared in a reduct of H E(z), the same reduction outside the marks would erase any input, forcing H constant. At least one remains and contains the needed variable. Independent fillings still work in each surviving mark. The argument applies to simultaneous observers of tuples by marking all inputs and requiring the observer to be nonconstant on tuples. This supplies the needed-variable and independent-filling conclusions, without asserting that any ambient F has finite count.

For instance take P = λa b.a and Q = λa b.b. The classes are distinct by §2. Even with the same R and identical visits they cannot be periodic together at any F of finite fixed count. In an arbitrary enclosing computation, first entry into a marked Z leaves every earlier pending frame untouched forever and adds no permanent one. Up to that entry the exterior run is identical, including any choices of descent. After entry any permanent descent must go to an earlier operand, so the same reasoning repeats. Thus even the tree, rates and costs to the observed constructors or permanent pushes in all contexts agree here.

## 4. What happens when all rates are present?

Drop the slot restriction. For **every** set L closed under ∼, the existence of arbitrarily long completed pushes with operand in L is invariant under ∼, even if all rates occur. The same holds for arbitrarily tall such pushes, and the sets of limiting rates measured only on pushes with operand in L agree. This works on corresponding segments after any fixed finite choices of descent. If there are rigid names in scope, fix any common assignment of closed terms to them **when reading operands**, leaving the actual machine runs unchanged.

The bounded-generation proof in §2 works with these choices. Enlarge N to include the finite earlier prefixes to the selected visits. The same choices are available by [transfer at permanent pushes](divergent-cost.md#4-passing-to-an-arbitrary-periodic-solution). Open operand contexts in v become closed on the given assignment and terminal filling. The length and height estimates preserve finite limits at unbounded height.

Suppose the ordinary segment visits unbounded generations in a generating replacement for F. If L is nonempty choose any closed P in L. We show that *every* periodic input has arbitrarily tall such pushes, with all finite limiting rates.

Modify the [tree gates](divergent-cost.md#2-adding-known-excursions-to-the-recursion) at **every** node. Replace u N by

    u K N P,                 K = λa b.a.

Keep the recursion Dₜ Dₜ I with Dₜ = λd u.[F y][y := d d T(u)], using this new decoration. T is an application tree with m ≥ 2 leaves u and maximum left depth r. At generation j the state is the j-fold iterate of T on I, β-equal to I. Each gate evaluates that state on K, applies K to N and P, then dispatches N. Erasing gates and advancing one setup proves fixedness as before. The outer push stores literally P. It returns before entry into N. Its height is 3+rj, and its length is within fixed factors of mʲ. The other two enclosing pushes differ by a bounded number of visits and levels. All internal pushes still satisfy log(length) = h log(m)/r + O(1).

In any open interval of positive rates choose two distinct rates with convertible decorated solutions S, S′, by density and finite count. Transfer arbitrarily tall outer gates from S to S′ through this fixed conversion. By §1 each matched operand is β P. The [two-way interval argument](divergent-cost.md#3-what-a-single-collision-forces-in-an-infinite-segment) applies unchanged. A tall interval inside a gate on the other side would have the wrong rate. A setup has bounded height. The matched ordinary push cannot contain arbitrarily tall gates either, since those would transfer back inside the original gate with the wrong rate. Consequently the corresponding ordinary excursions have all their visits at one bounded set of generations or outside the unrolling. Deleting gate work preserves the limiting rate.

Here the **stored operand** needs an extra check. Choose n separately for each interval, beyond the finite history to its end and divisible by the period of the intended input Y. Read the ordinary operand in H[Fⁿ v] as B(v), keeping the rigid names. Then B(S′) =β P. To see this, at each matched ordinary visit compare the stored environments. Each template closure in generation j, after substituting its state, loses its wrappers by β. The closed recursive continuation there is Dₜ Dₜ applied to the next state and is β S′, as is every finite further unrolling filled by S′. Here T is the tree for S′. Thus corresponding pieces of syntax agree up to β after applying corresponding bindings. A push stores such a piece, a pop extends the bindings by these two pieces, and a lookup retrieves an earlier pair. Induction over the finite history proves the assertion, including at a descent. It does not require a bound on the depths in the past of an unevaluated closure.

At H[Fⁿ Y] the operand is B(Y), related to P after the specified assignment since S′ and Y are periodic. Pull the intervals back to **one** cut N divisible by the period of Y and above the bound on their visits and earlier choices, taking n ≥ N throughout. As in [the cut argument](divergent-cost.md#4-passing-to-an-arbitrary-periodic-solution), every visit of each interval is exterior. The interval survives literally, since conversion inside a terminal cannot delete its last internal visit between two exterior endpoints. Corresponding operands agree by β. Finally use the fixed conversion to H[Y]. This gives the stated rates in L by closure of the limit set and density.

This proof gives no fixed slot level in the unbounded case. Nor can one simply write B(Y) =β P from bounded generations of visits. We do get this exact conclusion **after the common assignment** for normalizable P by the tree theorem, or at any P with a recurrent or nongenerating representative by [C013](../research/claims/C013.md) applied to B after the assignment. For the first assertion, a finite tree of a normal form is realized by a finite reduction to that form, inducting on its variable heads, arguments and binders.

## 5. A test on the entire stack

Say a closed component passes the direct [C013](../research/claims/C013.md) test if it has a recurrent representative or one missing some closed term from all its reducts. Each representative is chosen separately. Let F have finite fixed count, let X belong to D₂(F), and let H be closed. Here D₁ is the intersection of the images of all finite iterates, and D₂ requires a predecessor in D₁ at each finite depth. All periodic points qualify.

**Theorem.** Suppose H X admits completed pushes of arbitrarily large length in the root segment such that **all** entries A,B,C₁,…,Cₖ of §1 pass the direct test. Then for some n and every closed Y,

    H(Fⁿ Y) =β H X.

In particular at H = I the entire fixed set is one class. The number of pending entries may grow. They must pass simultaneously at the chosen pushes.

The first proof for periodic X missing one rate used §2. One sufficiently long good push transfers to H[Fᴺ X]. In H[Fᴺ v] it gives an open spine of finitely many components, each passing the test at X. Apply C013 to each component as an observer, taking a maximum of the finitely many depths.

Here is the stronger proof. If the conclusion fails then H varies on every image, since X belongs to every image. By [A137 §2](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear) there is an open E(z) needing z with E(t) =β H X for all closed t. Put t = Ω U for the persistent [C007](../research/claims/C007.md) generator U. Transfer one sufficiently long qualifying push to E(t) by §1. It precedes any entry into t. Indeed the push storing U at entry is permanent. At every later push U would be a pending component, and U fails the direct test by C007. One must check this frame, since the Ω loop itself has unbounded lookup chains in this machine.

Thus the same prefix works in E(z), giving a spine of open components. At least one component needs z. Otherwise take a z-free reduct in each, producing a z-free reduct of E. A component needing z fails the direct test when filled with t. Every reduct lifts through the marked copies of this zero, with at least one copy still present. The surviving U reducts can generate every closed term. To exclude recurrence at an arbitrary equivalent representative V, join it to the marked term. Advance all surviving U copies until each forces all future reducts above the size of V. Further steps can copy and erase marks but cannot erase all of them. This contradicts recurrence. Thus no sufficiently long qualifying push exists under variation, proving the theorem.

### An example beyond the direct test

Use the literal normal half W of C007, so U = W W. Put

    A = λd n k w.k (d d (n I) k w) (w w),
    N₀ = Ω,        Nⱼ₊₁ = Nⱼ I,        Xⱼ = A A Nⱼ K W.

The head calculation exposes W W before discarding it, and goes to Xⱼ₊₁. In the unshared machine the next call has a longer chain of aliases for d. At its innermost setup push the operator and operand inline to A and A. The pending entries inline to Nⱼ, K, W at round j starting at X₀. These are normal or reduce only to themselves. Length j+2 is unbounded. Hence any finite-count operator having X₀ periodic has a constant iterate.

Every representative of X₀ generates every closed term. By §1 a sufficiently late setup survives conversion to that representative. Head reduction reaches the corresponding spine. Its entries reduce to the indicated terms by confluence, so it reaches an Xⱼ and can expose U. No representative V is recurrent. Choose j so Nⱼ is larger than V. Every reduct of Xⱼ still contains Nⱼ. Indeed start with the counter v free. No reduct loses v, since a later surviving setup has a pending entry β-equal to v applied to some number of copies of I. This normal form contains v. Substitute Nⱼ, an inert term with only self-steps, and lift reductions back to this open calculation. Join V to Xⱼ. Every later reduct is too large to return to V.

So this example passes neither direct hypothesis on the whole term. The stronger A137 obstruction already rules it out, as it must by the proof. The new use of long calls in §§2–3 also works where that obstruction alone leaves the pair intact.

## 6. Boundary

Neither ∼ nor the set of operands seen at arbitrarily long calls is asserted computable. A finite list of closed fixed classes would allow classification by positive search on promised fixed inputs. The extractor B in §2 need not land in that list. In particular cancellation says nothing decisive when P and Q are themselves proposed periodic points of the same F. Can the extraction be made to **preserve fixedness** without assuming a closed decoder, even when the same closed terms recur at every layer? The [unrestricted question](../research/problem.md) remains open.
