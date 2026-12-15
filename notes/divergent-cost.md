# What a divergent computation reveals about the fixed count

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723024845) · [Intervals](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723061898) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723130184) · [Growth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7723163438) · [Review](../reviews/divergent-cost.md)

**Theorem.** If a closed F has finitely many fixed classes modulo β, any two closed positive-period points have the same Berarducci tree in every context. At every corresponding divergent computation in the tree, the sets of limiting exponential growth rates of completed stack excursions are identical. Both conclusions apply to solvable and unsolvable points.

In §6 the whole tree is bottom and every argument pushed is eventually consumed. No ordinary finite observation or [sequential cost up to a display](pointed-tests.md) distinguishes the examples. Yet **no operator of finite fixed count can have even two of them as periodic points**. The test also applies where the points themselves never expose a lambda. This is an ordinary proof. The [original problem](../research/problem.md) is open.

## 1. The machine and its observations

Use the [closure machine and visit costs](pointed-tests.md#1-the-cost-of-an-observation). At an application push the argument closure and enter the operator. A lambda pops a pending argument and binds its variable to the closure, or displays a binder if the stack is empty. A bound lookup jumps to its closure. A rigid variable displays a head with its list of pending arguments. Count each syntax visit once, including lookups. A segment starts with an empty stack at the initial term or a selected closure. At a display one can enter the binder body with a fresh name or select an argument, beginning a new segment.

Consider an **infinite** segment with no display. A push is permanent if the machine never pops that particular frame. These pushes have a definite order from the bottom of the stack up. They may be absent, finite in number or infinite in number. We can also start a new segment at the operand closure of any such push. This takes the closure as stored at its finite push time. Permanence is a mathematical condition, without any decision procedure being assumed.

This describes the [Berarducci tree](hidden-demand.md#5-one-depth-for-a-tree-with-applications) using the definition of [Kurz, Petrişan, Severi and de Vries, equation (3.8)](https://lmcs.episciences.org/865/pdf#page=10). In a divergent segment each permanent frame gives an application whose operator has no abstraction reduct. Its right child is the stored closure. The next frame gives the next application down the left side. After finitely many such frames, the remaining head gives bottom. With infinitely many frames this is an infinite application spine. Indeed after inlining environments, the computation at a push is weak head evaluation of the operator with the operand pending. An abstraction reduct would give a pop by weak head factorization. Conversely a reduct exposing an application with a binderless operator is accessible by a head prefix followed by separate reductions on its two sides. The earlier operator is binderless too by confluence, so the pending argument is permanent. Repeat on the operator, leaving the earlier operands pending. A terminating rigid head with arguments gives an ordinary application spine ending at the variable.

The assertions below are for the initial segment and after every finite sequence of the indicated descents. This includes selecting an operand of a particular permanent frame. One may also ignore finitely many initial steps of an infinite run when taking limits below, since each individual completed interval is finite.

### Completed intervals

An excursion starts with a push and ends with its matching pop, including both visits. Only completed excursions count. Write L for the number of visits in this interval and h for the largest stack height above the height just before that push. For a divergent segment take the set of finite limits of

    log(L) / h                   along excursions with h → ∞.             (1)

It is a closed subset of [0,∞), by diagonal selection. It may be empty. A finite initial part of the run meets only finitely many such intervals if they must start before the cutoff.

**Conversion.** One contraction deletes visits to the contracted application followed immediately by its binder and visits to the substituted variable. [Local replay](pointed-tests.md#1-the-cost-of-an-observation) works on infinite computations too. No more than three consecutive visits disappear. It matches displays and allows descent into corresponding closures, since inlining a binding respects the environments of the arguments. In particular it matches all permanent pushes and their operands. Every deleted push was popped immediately.

* A retained push is completed on one side exactly when completed on the other, with the matching pop retained. Deleting adjacent peaks reduces the height of a surviving interval by at most one. The length changes by at most a factor four, since the final pop survives. Inclusion between surviving intervals is preserved in both directions.
* Between matched visits the minimum stack height is unchanged, measured from just before each of the two visits and including both of those heights. Only adjacent peaks and steps that do not move the stack were deleted. This detects the continued presence of a particular stack slot, even if it could be replaced by another at the same height.
* Along a conversion of b single steps, in either direction, every excursion taller than b therefore has a matching interval with height difference at most b and length ratio within 4ᵇ. The two runs have equal sets (1). This applies also along paths selected by the permanent pushes. If all contractions are in a designated region, visits to static positions outside it correspond exactly and in order, with the same heights. No time bound on the intervening computation is required.

## 2. Adding known excursions to the recursion

Fix a finite application tree T whose m ≥ 2 leaves are all the same variable u. Let r ≥ 1 be the largest number of left edges on a path to a leaf. Its rate is α = log(m)/r. Use [the decoration of every syntax node](pointed-tests.md#2-a-fixed-point-that-slows-every-node), changing just the update. Concretely, write [v] = u v, [λv.M] = u (λv.[M]), [M N] = u ([M] [N]), with fresh u. For y fresh for F use

    D = λd u.[F y][y := d d T(u)],           S_T = D D I,      I = λs.s.

Here T(u) is the literal application tree with those leaves. Since T(I) reduces to I, one unfolding followed by erasing the identity applications gives S_T →* F S_T. These are finite ordinary terms.

Use any fixed context H. Compare the machine at H[S_T] with the following ordinary run, independent of T. In each hole start with the infinite unrolling of F y, continuing at y with another copy, and so on. This just means reading a new finite template when required. Give the root application and F generation zero, the next application and F generation one, etc. An environment jump may go back to a lower generation. Context visits lie outside all generations. Every finite run prefix is reproduced by H[Fⁿ v] with arbitrary terminal v once n is large enough, including prefixes ending at pushes with chosen operands.

In the decorated run each original visit in generation j starts with a gate applying the current identity state to that node. The state is obtained by j iterations of T from I, implemented by closure bindings. The substituted y has its own gate just before the next recursive setup. All gate and setup pushes return. Erasing this work recovers the ordinary run, with the same stack at every original visit up to correspondence of the closures. Indeed the identity state on its operand returns to the operand with the original pending arguments. The setup d d T(u) pushes twice and consumes two binders. Earlier d bindings can cost a chain of lookups but do not change the stack. Thus a finite or infinite segment, every permanent frame, and each chosen descent correspond. This simulation compares operations without converting any infinite syntax.

**Shape of a gate.** The gate at generation j is a completed excursion of height 1+rj. Its length is within constant factors of mʲ. Every push inside a gate starts a completed interval satisfying

    log(L) = α h + O_T(1).                                                (2)

For detail let aⱼ count the visits from the gate application through the last lookup that dispatches its operand. Then a₀ = 4 and aⱼ₊₁ = 1 + m aⱼ. After the application and u lookup, traverse the m−1 application nodes of the tree and the m calls of the previous state, each costing aⱼ−1 without the application node. Each state consumes one pending argument. The pop ending the gate precedes its last lookup by one visit. The maximum height counts pending arguments down a left path, returning to the previous height when a right child is entered.

An internal push comes from an application node in one of these trees. Its operator is a fixed nonempty subtree on states of an earlier generation i. With l leaves and largest left depth s, its interval has height 1+s+ri. Its duration including the push and through the matching pop is l aᵢ−1, by counting the l−1 applications and omitting the last lookup. This proves (2) uniformly over the finitely many subtree forms, including a single leaf.

## 3. What a single collision forces in an infinite segment

Suppose S_T =β S_V for two trees with different rates α and β′. Follow any common ordinary path through displays and permanent arguments to an infinite segment. If this segment visits unbounded generations, there are ordinary completed excursions of arbitrarily large height with

    log(L) = α h + O(1)

and with **all their visits at bounded generations** or in the context. The bound is one finite number for these excursions. The same holds for β′. There is no bound on the generations visited between the excursions.

To prove this, the unbounded visits give whole gates in the T run of arbitrarily large height. Transfer these intervals to the V run by a fixed conversion between the closed terms, in the given context, using §1. In a single segment and at any given positions the transfer is along that same conversion. Their heights change by a bounded amount and their lengths by at most a constant factor. The transferred intervals cannot be inside a V gate or be whole V gates once sufficiently tall, by (2) and the different rates. Nor are they recursive setup intervals, whose height is at most two. Thus they start with ordinary pushes. Their matching pops are ordinary as well, since all the added work has balanced stack effect.

Conversely **every V gate inside such an interval has bounded height**. Otherwise transferring those subintervals back would give intervals of unbounded height and rate β′ inside T gates, contradicting (2). For this reverse transfer take the very same chain of contractions backwards. A tall subinterval and its enclosing interval both survive along that chain. This proves one bound for all the contained gates.

Delete the added work, obtaining an ordinary push and its matching pop. Each ordinary visited node from the unrolling has a preceding gate in this interval, except possibly the first push. If that push belongs to a template, its operator has a gate at that very generation inside the interval. So all generations visited there are bounded. A setup inside is complete and immediately followed by the next gated root. Its lookup chain is therefore bounded too. Every extra visit is paid for by at most constant overhead per ordinary visit, since the heights and generations in question are bounded. Removing the extra work changes the maximum height by at most a constant. This proves both assertions about the ordinary interval. The proof for β′ uses the other direction.

In particular in each infinite segment some fixed finite set of levels, counting H as an additional level, is visited infinitely often. This is immediate if the visited generations are bounded. In the other case the excursions just found have infinitely many distinct starting pushes.

## 4. Passing to an arbitrary periodic solution

Keep this one collision. We prove agreement with the ordinary run for every periodic point X of period d, with no bound on d. In particular we do not require that F itself have a binderless fixed point.

Consider first a root segment. Compare H[Fᴺ X] and H[Fⁿ X] for multiples n ≥ N of d. They are related by finite conversions only in the terminal regions of the shorter unrolling. By §1 all **exterior** visits in the shorter run, including all their stack heights, correspond exactly to the same visits in the longer run. The minimum height between any two such visits agrees as well. The comparison applies to finite prefixes of an infinite run. Work done in the terminal regions may be arbitrary.

If the ordinary run displays a constructor, the finite path to it occurs already for all sufficiently large N, so also after conversion to H[X]. Suppose instead the ordinary run is infinite. Choose N a multiple of d high enough that infinitely many visits are exterior by §3. Every finite prefix of its exterior visits occurs as the initial exterior visits in H[Fᴺ X]. Indeed choose n large enough to reproduce that much of the ordinary run literally, then compare back to N. Thus H[Fᴺ X] is infinite and its entire sequence of exterior visits is the ordinary one. There can be no extra visits after infinitely many. The minima between corresponding exterior visits are equal.

To match permanent pushes, take a later exterior visit after a given permanent push on either side. Its slot, numbered from the bottom, exists at the corresponding visit on both sides. Between that visit and each later exterior visit the stack stays at least that high. By equality of minima the same holds on the other side. Since these visits continue forever, the corresponding frame is permanent too. This works in either direction. Earlier permanent slots cannot be replaced by new frames at the same height without lowering the minimum. This proves equality of the entire ordered lists of permanent slots. Passing from N to zero by conversion preserves those lists.

For descent, the chosen ordinary frame is created at a finite visit. Enlarge N if necessary so that this visit and the finite prefix to it are exterior. It remains the specified permanent frame by the argument above. Its operand closure is now available with finite syntax up to the terminal substitution. The same reasoning applies to a selected argument of a rigid head or a binder body. More explicitly, after finitely many descents, choose a common multiple of d above the levels used in the finite prefixes to all the selected visits. Conversion inside its terminals preserves each of those exterior visits when the depth is increased, with its descent into the corresponding closure. In the new segment compare all exterior visits just as at the root. The new bound from §3 can require another increase of N. This induction proves agreement at every finite address. It gives no single uniform depth for all addresses.

The proof also transfers each collection of excursions of §3 to X. Choose N above the bound on their generations and the previous finite choices. All visits inside each such interval are exterior. Enlarge n separately to reach any given interval and compare back. Matched endpoints are the same push and pop by §1. Interior terminal visits cannot be inserted when comparing back at N in this situation, as we explain next.

Indeed a visit inside a region undergoing a contraction can disappear only if followed, after at most three deletions, by a retained visit inside the region. This is the local part of the comparison, and the exterior pop cannot be that retained visit. The absence of any interior visit to a terminal is therefore preserved both ways at every step. The excursions in H[Fᴺ X] have exactly the ordinary lengths and heights. Finally pass to H[X] by one fixed finite conversion for this N. The rate in (1) is preserved.

## 5. Consequences of finite count

The possible rates α are dense in [0,∞). For any r ≥ 1 begin with a left-associated product of r+1 leaves. Replacing its rightmost leaf by a right-associated product allows every m ≥ r+1 without increasing the maximum left depth. To approximate a positive number a, take r large and m near exp(ar). For zero use m = r+1.

Under finite count we have a collision at different rates, so §4 gives the tree conclusion. Now consider a particular corresponding divergent segment.

* If its ordinary generations are bounded, cut the unrolling beyond them and beyond the finitely many earlier selected prefixes. Every visit of this segment is then independent of the terminal filling. For any periodic point take the cut depth a multiple of its period. Its rate set is exactly the one in the ordinary segment by conversion.
* If the generations are unbounded, every open rate interval contains two distinct rates whose S terms agree, by finiteness and density. Each such collision supplies both rates in every periodic solution, by §§3–4. The rate sets are closed, so they are all of [0,∞).

This proves both conclusions of the theorem. In fact one collision at distinct rates suffices for the Berarducci tree conclusion. Failure of that conclusion makes any sequence at distinct rates pairwise inequivalent. For failure of equality of rate sets, either no two distinct rates collide or an open interval missing from one solution suffices. In the latter case the ordinary generations must be unbounded in that segment, so a collision inside the interval is impossible. These implications require no decision of divergence or of being a permanent frame.

### Time along a path with permanent arguments

One can include the finite work of reaching a selected permanent push in the [sequential comparison](pointed-tests.md#4-what-a-finite-list-forces). Stop on that very push and descend into its argument. In the local comparison the push survives and therefore takes the last charge, just as a displayed head would. For finitely many prescribed choices on a path choose N above the finite prefixes leading to them. Section 4 ensures the selected pushes in H[Fᴺ X] are permanent when X is periodic and N is a sufficiently large multiple of its period. The available finite trace for the weighted calculation is now the ordinary path up to each chosen visit. There is no need to assert permanence at the Ω filling. The canonical simulation with the updates λs.u⁽ᵐ⁾s of [the earlier proof](pointed-tests.md#3-the-weights-of-the-successive-calls) still has only balanced added pushes. It therefore preserves these descents too. The two conversion inequalities apply blockwise as before, since the terminal is unvisited in the finite prefixes. Log convexity gives the same uniform multiplicative bound between periodic terms for these costs.

## 6. Distinct points when every push returns

Take a right-associated tree Tₘ on m ≥ 2 copies of u and put

    Dₘ = λd z u.u (d d z Tₘ(u)),          Zₘ = Dₘ Dₘ P I.

For now P is any fixed closed term. The run first sets up the call, then executes successive identity gates of generations 0,1,…, each followed by the next call. No gate or setup leaves an argument pending, and there is no display. The setup intervals have height at most three. Every other completed interval is a gate or inside one. By (2) the rate set is the singleton {log m}. Thus different m give inequivalent classes, and by §5 any F having two of them even as periodic points has infinitely many fixed classes. For example the identity fixes all of them. We are excluding arbitrary proposed finite counts containing such a pair.

All these terms have bottom Berarducci tree. In any enclosing calculation a first entry into one of them leaves every pending external argument untouched forever, with no permanent frame added. The outside observations, even after selecting such an argument, are independent of m. The sequential costs up to a display or a selected permanent push are identical. For ordinary finite head views the minimum parallel times agree as well, by [projection at Ω](visible-recursion.md#5-recovering-exact-times-at-a-finite-depth). Indeed replacing a term by Ω still gives the view, since a successful path never needs to enter that term.

To meet the [C008 tuple test](../research/claims/C008.md), take P = Ω U with U the [C007 generator](../research/claims/C007.md). Every reduct of P retains a reduct of U, can generate every closed term and can be advanced so that all further reducts have size above any given bound. Treat P first as a free variable. All binders in the template are used, a property preserved by contraction. Thus every reduct still contains that variable. Since P cannot supply a binder, the same replay on actual syntax retains a reduct of P.

Consider any observer giving different classes on two tuples of the Zₘ. In every reduction of its value on **any** such tuple at least one input mark remains. Otherwise the same path works independently of all inputs since they are zeros. Thus every reduct contains a reduct of P. Any representative reaches such a reduct by confluence and can generate all closed terms. To exclude recurrence at a proposed representative W, advance one such reduct further. In the actual marked term advance **all** the surviving P marks inside the surviving inputs to force size beyond that of W. Later steps can copy and erase individual marks. At least one input mark must remain, and within each surviving input the calculation with P free must keep at least one of its marks. Thus W cannot be reached again. This applies to simultaneous and repeated input positions without a bound on the arity.

## 7. Limit

The proof looks at genuine divergent computations, but sets of limiting rates discard the order and much of the syntax. For example changing P in the last construction has no effect on a single visit of its initial machine run. The argument gives no general test of equality of hidden arguments. The power of F fixing an entire tree independently of its input in [the earlier unsolvable case](hidden-demand.md#5-one-depth-for-a-tree-with-applications) and the present agreement at all periodic points have different quantifiers. Neither is a bound on the number of terms with that tree. Can one force equality or generate new solutions when two candidate solutions differ only inside arguments that repeatedly reappear and are never inspected? The [unrestricted count](../research/problem.md) remains open.
