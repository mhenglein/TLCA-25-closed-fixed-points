# Finite fixed sets at every power

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751872780) · [Example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751906167) · [Tuples](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7751958278) · [Periodic part](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752001176) · [Review](../reviews/finite-powers.md)

Can two anchors be separated nonuniformly on **every** power promise even though [bounded computable menus](variable-returns.md#4-a-limit-on-promise-classifiers) fail? Yes on names. For any n ≥ 1 there is a computable permutation of the closed β-classes with n fixed classes, all orbits periodic and a computable finite list covering the fixed points of each positive power. In fact each proper length occurs at most once. Repetitions in the lists are essential in a strong quantitative sense when n > 1.

For actual closed applications we obtain a restriction on the [asymptotic cost of unfolding](positive-rate.md#1-rate-and-return-time). A finite fixed set must contain a **zero-rate** class whenever the periodic classes form a precomplete numbering. This includes all operators with every orbit eventually repeating and also their [C010](../research/claims/C010.md) lifts, without any bound on periods. We do not know whether precompleteness holds for a general finite example. These are ordinary arguments in untyped λβ including nonnormal inputs. [Q001](../research/problem.md) remains open.

## 1. Choosing periods by connected components

Use [A006](../research/approaches/A006.md#a-concrete-shift). Names are n distinct anchors and (e,k) for natural numbers e,k. The shift S fixes anchors and increments k. Run program e on e. If it outputs a name, draw a single column instruction. At **all** heights k impose the corresponding relation

    (e,k) = a                     for anchor output a,
    (e,k) = (j,k+l)               for output (j,l).

Impose two further rules, then take equivalence closure.

* Collapse any directed cycle of columns with positive total offset to the first anchor at all heights.
* Within column e identify heights modulo dₑ = 2^(e+1).

This last rule differs from [A114](universal-shift.md#1-the-target). Here the instruction to j always works, even for dⱼ greater than dₑ. In particular when checking finitely many heights, one needs all the pairs of residues attained along the entire instruction. One source period need not be enough.

The equivalence is computably enumerable (c.e.) and respects S. To totalize any partial computation on names, use at height zero a program that ignores its argument and executes that computation on the given input. This makes the numbering [precomplete](equivariant-numberings.md#1-setting). Each column is a finite rotation, so all points are periodic. Thus S is bijective, since on two periodic inputs equal images imply equality by taking a common multiple, and each point has a predecessor.

**Exact periods.** In the undirected graph of column instructions, include the anchors as terminal vertices. Two connected vertices have forward paths meeting, since this holds for each edge and is transitive along paths of a partial function. Thus one component cannot contain distinct anchors, or both an anchor and a directed cycle. Components reaching anchors or undergoing the positive-cycle collapse each contribute just the prescribed anchor. The additional identifications within columns never connect these anchors. In any other component take its least column index e.

Each column in the component has the same image as every other one there. This holds across one edge since all target residues are attained, and passes along finite paths. Thus the component is a single cycle of length dividing dₑ. For equality of lengths choose offsets cᵢ with cₑ = 0 and cᵢ = l + cⱼ on an instruction from i to j of weight l. Indeed an undirected simple circuit, including two parallel edges or a loop, must be a directed cycle by outdegree at most one. Each has zero total weight in this component. Thus signed sums are path independent. The phase k+cᵢ modulo dₑ respects every identification since dₑ divides each dᵢ. It distinguishes all dₑ heights at e.

For p > 0 write v₂(p) for its exponent of two. If E is the set of surviving least indices, then

    |Fix(Sᵖ)| = n + ∑ {2^(e+1) | e ∈ E, e < v₂(p)}.                       (1)

Here the sum is zero if the index set is empty. A computable spanning list consists of the anchors and **all** columns e < v₂(p) with each of their dₑ heights. Every entry is promised and every promised class occurs. It is unnecessary to know E. Infinitely many columns with divergent programs are in different surviving components, since their forward paths cannot meet. The construction also works with any strictly increasing computable divisibility chain of moduli starting above one, using dₑ dividing p as the covering test.

By the [isomorphism theorem for nontrivial precomplete c.e. numberings](../sources/README.md#computable-maps-of-β-classes) this action transfers to closed terms on codes. A bijective closed combinator would act as the identity by [A034](../research/approaches/A034.md#5-why-a-missed-input-exists). Sections 2–4 address restrictions on a **periodic subsystem** even with other inputs allowed.

## 2. Just the periodic part

Let G be computable on a precomplete numbering with c.e. equality. Assume at least one fixed point. Number its periodic classes by certificates of positive returns. Invalid finite proofs can give a chosen fixed point. A promised periodic point can be converted back to a name by search. Call this numbering P.

P is precomplete iff there is a computable retraction **on names**, respecting equality, from the original space to P. A retraction gives totalization by composing with the original totalizer. For the converse use waiting names in P, one for each original name i. Look for a period certificate at i or equality to some j < i. Return the certified name or the waiting name at j respectively. If i is periodic this gives the right answer by induction. Otherwise every name of its class descends to the waiting name of its least representative, proving equality preservation even there. This is the [A006 extension argument](../research/approaches/A006.md#extending-a-partial-assignment).

If every trajectory eventually repeats, find m ≥ 0 and r > 0 with Gᵐ⁺ʳ x = Gᵐ x. Advance x by any multiple of r at least m. This gives the required retraction. Two choices agree since both exponents are multiples of the eventual period and both are past the entry time. Thus equality of inputs suffices even with unrelated certificates. The hypothesis on P is more general. C010 gives a computable bijection of periodic parts in both directions preserving all returns, while a missed input for that injection never repeats. For example lift the identity, with its precomplete periodic part. No closed retraction is implied.

Assume P precomplete for the rest of this section. Take distinct fixed A,B and p ≥ 1. A separator is a partial computable function on the original names total and invariant on Fix(Gᵖ), with different outputs at A and B. A spanning list for p is finite, consists of members of Fix(Gᵖ) and covers it up to equality. Suppose spanning lists are computable from p.

### Three different demands on the lists

* **Menus.** If in addition to fixed representatives of all anchors we are given k more names whose forward cycles together with the anchors cover the promise, a menu of k+1 procedures suffices. Give B color one and all other anchors color zero. Start all extra generators at zero. Enumerate meetings of the named cycles, propagating color one to entire connected components of B. At most k changes are possible. Candidate j waits for j changes (j = 0,…,k) and then uses the current table. On its input, find a named cycle by searching for equality after some forward steps. The last table reached is consistent and gives a separator. In §1 this needs v₂(p)+1 candidates.
* **Giving an index of some successful program for every p**, free of any prescribed menu, has exactly the strength of computing a binary diagonally noncomputable function (DNC). For necessity, from e make a waiting name in P. If program e on e returns 0 or 1, instruct the name to equal A or B respectively. Compute some positive return p on the name by search. An oracle selecting a successful program allows us to compare its answers on this name and A. Return 1 on agreement, 0 otherwise. This differs from the diagonal whenever it is defined. Conversely choose a binary coloring of **all** names respecting equality, with prescribed opposite colors at A,B. This is a nonempty effectively closed class, so binary DNC suffices by the [binary tree argument](inert-extensions.md#4-what-it-costs-to-cover-a-computable-list). Restrict the coloring to each finite list and hardwire that table in an ordinary program searching for a match on the promise.
* **Exact class counts** p ↦ |Fix(Gᵖ)| have the degree of the halting set. An oracle for halting decides equality in each list. Conversely choose a common return for any two names in P. Locate the names in that list and enumerate equalities within the list until the computed partition has the announced number of classes. This decides equality throughout P. To decide halting use a P-name that becomes A on halting of the given computation and B if the name is ever seen equal to A first. Break ties in favor of halting. The second instruction would contradict A ≠ B. So this name equals A exactly on halting.

The lower bounds for selection and counts hold even on any computable sequence of powers containing a multiple of each integer. Use the next such multiple in the searches. In the dyadic example any unbounded computable subsequence of powers of two suffices, and (1) gives the degree of E too, by the successive differences of the counts. The DNC lower bound needs no spanning lists.

In fact any algorithm **finishing** its menu for each p and guaranteeing a successful entry must have lengths tending to infinity along divisibility, with a computable threshold. Given k, form k waiting names in P. Compute a common positive return r. Search for a multiple p of r at which the algorithm gives at most k procedures. If found, let waiting name i oppose procedure i using A,B as in the [bounded menu proof](variable-returns.md#4-a-limit-on-promise-classifiers). No procedure could succeed there. Thus every multiple of the computed r requires more than k entries for this algorithm. This argument also applies when some entries diverge. It uses termination of the menu builder to recognize a short list.

## 3. Why efficient coverage can fail

Here we need no separators. If P is precomplete, for every fixed finite k and every computable procedure taking r ≥ 1 to k periodic points, there is an r at which **all k points return at r**. Indeed form k waiting names in P. Compute a common positive return r on them, then have each return its corresponding proposed point at r. One can require r to be a multiple of any prescribed positive integer. Where every orbit eventually repeats one can use arbitrary starting points instead and conclude that all eventual periods divide r, by the retraction of §2.

Suppose there are finitely many fixed points, of number n. All proper periods are powers of two, with at most b cycles of each length, for some fixed b ≥ 1. Assume the lengths are unbounded. **No computable spanning lists on an infinite computable subsequence of dyadic powers can have length bounded by a constant times the actual number of classes.** This conclusion applies to §1. It concerns a quantitative limit that survives even if the permutation is realized just on the periodic part of an operator.

For a contradiction let C ≥ 1 be an integer bounding that factor. At a selected power p with list length L > Cn, the largest period d represented satisfies

    L ≤ C(n + 2bd),             d ≤ L.

The lower bound on d follows by summing the geometric series of possible proper cycle lengths through d. Find lists with arbitrarily large L by search. To contradict the tuple assertion for a requested r take one with L > 2Cn and L/(4bC) > 2r. Let q be the largest power of two strictly below L/(4bC). Then

    r < q < d ≤ L ≤ 8bCq.

At most 8bC cycles in the list can have length above q, since each contributes more than q distinct listed points. Search for 8bC entries, with repetitions, such that each listed term either returns at q or lies on one of the selected cycles. This uses just positive proofs and must succeed. At least one selected term has period greater than q and so fails to return at r. The procedure produces the forbidden tuple. This proof needs no list for q.

In §1 there is a related obstruction. The set E in (1) is immune. An infinite c.e. subset would give, for any r, a column e in the subset of length above r. Its bottom fails to return at r. Hence this infinite set of actual least indices contains no infinite c.e. subset. It is co-c.e. since a column loses minimality or survival on finite evidence.

## 4. A cost restriction in pure β

Keep just precompleteness of P. For each p in an infinite c.e. set of primes let a computable procedure supply k points returning at p. Then **arbitrarily large p on the list give only G-fixed points in that tuple**. For an arbitrary cutoff and input r, take a listed prime p exceeding both. Apply §3. Every member of the tuple at the resulting prime returns both at r and p. Their gcd is one, so every member is fixed. The conclusion has computable witnesses by proof search.

One can even take k computable families of terms at each p, each acting by application to an arbitrary extra closed argument X, provided all answers are promised and Fix(Gᵖ) is finite for the listed primes. At a fixed p each family then has just one value by the range theorem. Indeed if the image were finite with two different values, searching against a hardwired list of its distinct classes would give a nonconstant total computable invariant on closed inputs. A waiting input returning an argument with the opposite answer refutes this. Evaluate each family on I for the tuple test. An unbounded number of families per prime is not covered.

Now suppose G itself is a closed λ-term. Use the computable singleton

    Vₚ = λv.Gᵖ(v v),          Xₚ = Vₚ Vₚ.

One head step gives Gᵖ Xₚ. Thus at arbitrarily large primes **the actual Xₚ is G-fixed**. By the [one-sided parallel cost bound](binary-spellings.md#1-rate-on-a-periodic-class) at such a class,

    ρ_G(Xₚ) = inf { d(Xₚ,Gʲ Xₚ) / j | j > 0 } ≤ 1/p.

Here d counts parallel β-rounds on the first side of a join, with unrestricted reduction on the second. The rate is independent of representative by the two fixed costs of changing representative, amortized along repetitions. Only the single displayed contraction is charged. No subtraction of a delay in a parallel branch is involved. The infimum over the fixed classes is therefore zero. At finite fixed count some fixed class has rate zero. This extends the [bounded-period consequence](positive-rate.md#1-rate-and-return-time). For any positive m the same argument applies to Gᵐ since its periodic part is the same with effectively interconvertible certificates. It need not give a new class at any m.

**Limits.** The computable lists in §1 cover all promised inputs, including any without normal forms after transport. The [representation by closed syntax](represented-actions.md#1-the-representation) can implement this action on a union of whole components. Its particular ambient operator has infinitely many further fixed classes. None of the conclusions implement the permutation as the full periodic part of a closed operator, or show that every finite count above one would have a precomplete periodic part. Can one force or exclude this latter condition from the closed fixed-point equations?
