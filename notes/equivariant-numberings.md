# When matching the periodic points matches the whole action

14 December 2026 · [A113](../research/approaches/A113.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7697742767) · [Review](../reviews/A113.md)

**Result for closed terms.** Suppose two closed operators are injective on closed β-classes and each misses at least one class. A computable bijection between their periodic classes respecting the two actions extends to a computable conjugacy on **all** closed β-classes. If each has only finitely many periodic classes, it suffices that their numbers of cycles of each length agree. The conjugacy acts on syntax. Even between two closed operators, it may be impossible to implement it by a closed term.

These are ordinary proofs. We first give the result for numberings, then apply it to [C010](../research/claims/C010.md) and the direct limit of an arbitrary operator.

## 1. Setting

A space here is a set with names in ℕ, every name denoting a point and every point having a name. Equality of points on names is computably enumerable (c.e.). Precompleteness means that for every partial computable function on names some total computable function agrees with it as points wherever it is defined. Use this on diagonal program evaluation once and for all. We can then prepare a name whose program waits for an instruction to denote a specified point. The name is available immediately. After an instruction the point has the specified value. The name itself never changes.

This is the [A019 use of the recursion theorem](../research/approaches/A019.md#a-general-waiting-argument). A single program on an index r can use all the waiting names in its instructions, including its own, by computing them from a proposed index for the program and then taking a program fixed point. No inequality oracle is available. There is no restriction on what a waiting name denotes if it never receives an instruction.

In particular closed syntax modulo β with any standard computable coding is such a space. See [the checked sources on precompleteness](../sources/README.md#computable-maps-of-β-classes). The extension argument below is based on [Shavrukov, Theorem 2.6, after Lachlan](https://eprints.illc.uva.nl/id/eprint/1336/1/ML-1993-12.text.pdf#page=14), which extends a partial isomorphism of precomplete positive equivalences. Our extra requirement is to intertwine specified injections, including all their iterates. No claim of priority.

A computable injection T means an action on points represented by a total computable map on names, injective on points. It is proper when some point is missed. Two points meet if some nonnegative iterates agree, allowing different times. The equivalence classes for meeting are components. Periodic points satisfy Tᵏ x = x for some k > 0. A component containing one is just a cycle by injectivity. Any computable action on a precomplete space has a fixed point. Give a waiting name the instruction to denote the image of itself. If T is proper, a missed point never repeats, by cancelling a common power.

A computable conjugacy is a bijection on points given by a computable map on names, taking each T-step to the corresponding step for the other action. The inverse is computable by searching for a preimage using c.e. equality. On a c.e. subdomain we require the algorithm only on names of its members. A c.e. graph of pairs of names suffices by search, using equality to saturate the graph.

## 2. Extension theorem

Let T on M and U on N be computable injections on c.e. precomplete spaces, either both proper or both onto. Suppose we are given a computable conjugacy between c.e. subdomains A and B, both unions of whole components and each containing all periodic points on its side. Require that either both complements be empty or both nonempty. Then this conjugacy extends to the entire spaces.

In particular prescribed matching of periodic parts suffices when both actions are proper. In the onto case additionally check that they agree on existence of a nonperiodic point. The distinctions are necessary for any conjugacy. When the complements are empty we are done. Otherwise choose a point outside A and one outside B. For proper injections also choose a missed point on each side. These choices need not be computable from the action indices.

### Records and instructions

Pair every literal name on the left with a waiting name on the right, and every literal name on the right with a waiting name on the left, alternating the sides. Call each pair a record. There is a separate waiting program for each record, and the names in each record are permanent. A literal name means only that the construction issues no instructions **for that occurrence**. It may happen to be the very syntax of a waiting name elsewhere.

At any finite stage there are finitely many records so far. Some are retired and describe pairs in the prescribed graph. Partition the others into groups. Each group has one of its records as root, say (a,b), with its own waiting program still unused. Every record (x,y) in the group has a recorded offset j with

    x = Tʲ a,          y = Uʲ b.                                      (1)

In the proper case j ≥ 0. In the onto case allow negative offsets. The inverses are computable by search in this case. A new record starts as its own group with offset zero. All equalities in (1) will follow from instructions already given and positive evidence, whatever instructions the unused programs might later receive.

On the original records, enumerate fairly the following facts.

* A coordinate is in the specified subdomain of its side.
* Two coordinates on one side agree after specified nonnegative numbers of steps, including comparisons of a record with itself.

Membership evidence includes a pair from the prescribed graph. These facts can be enumerated by bounded proof and computation checks on the unchanged names. Introduce more records throughout. This schedule does not depend on a root surviving until all the evidence about it is found. We describe the left-side cases. Exchange T,M,A with U,N,B for right-side evidence.

### Retire a group

Membership of one coordinate implies membership of the root coordinate by (1) and closure under whole components. If the root's left coordinate a is its waiting name, instruct it to denote the chosen point outside A. This is impossible by the evidence. If a is literal, obtain its prescribed partner by search and issue that instruction to the waiting b. Retire the whole group. Equation (1) and conjugacy give the prescribed graph at each member. Negative offsets in the onto case cause no problem since the subdomains are unions of components.

A comparison with a retired record certifies such membership for the active group, by meeting on the indicated side. Use the same instruction. With both records already retired nothing remains to do. A comparison within one active group either has equal total offsets on that side, so holds on both, or certifies a period of its root by injectivity. In the second case the root belongs to the prescribed subdomain. Search for the corresponding graph entry and apply the retirement rule.

### Merge two active groups

For two different active groups translate the equality of iterates to the roots by (1), cancel a common power and order the roots to write

    a₁ = Tᵈ a₂,             d ≥ 0.                                    (2)

Here the roots are (a₁,b₁) and (a₂,b₂). We must make b₁ = Uᵈ b₂.

* If a₁ is literal, instruct the waiting b₁ to denote Uᵈ b₂. Keep root 2. Add d to every offset of group 1.
* If a₁ is waiting and d > 0 in the proper case, instruct it to denote a missed point. This contradicts (2).
* If both left coordinates are waiting, instruct one to denote a fixed point and the other a point outside A. These points cannot meet. This also gives a contradiction.
* In the remaining case a₁ is waiting, a₂ literal, and either d = 0 or both actions are onto. Instruct b₂ to denote U^(−d) b₁. Keep root 1. Subtract d from the offsets of group 2.

The last case retains the waiting name a₁ even though it has a certified relation to a literal name. Its program has issued no answer. All earlier relations remain true if this program later receives an instruction. This is the step where restricting the proper case to nonnegative offsets matters.

### Why the schedule works

Give each answer by recording the command in the common schedule. The waiting program for a record runs this schedule until its own command, then returns the indicated name. In a contradiction case record all the indicated answers and stop the schedule. At a first such event, the earlier commands and finite certificates imply the evidence used at this event, while the indicated answers refute it. So there is no such event. All auxiliary searches terminate, since they are made only for witnessed membership, a consequence of that membership, or inversion of a surjection. These assertions follow successively over the finite stages. Waiting for an instruction in a different program is never part of a stage.

Thus every enumerated equality of iterates transfers across its two records. For a merger this follows already from the new offsets, even if the surviving group later changes again. Every equality on either side is eventually examined. With exponents zero we have a well-defined injection in both directions. Introducing every literal name on both sides gives totality, surjectivity and computable representatives. To see equivariance compare a record with a record whose literal coordinate is the successor on that side. The one-step equality transfers. Finally membership in A or B is always processed, or the record has already entered the prescribed graph. This proves extension.

## 3. What this does and does not preserve

For two proper injective **closed terms** the first assertion of this note now follows. Periodicity is c.e. and invariant under meeting. With finitely many periodic points, a bijection of cycles of the same lengths is computable on their names by fixing a finite list and searching for equality. In general a bijection of abstract sets of cycles need not come with the needed algorithm.

As a test, use [C010](../research/claims/C010.md) to lift a constant to a proper closed injection T having just one periodic class. The lift uses the partition theorem. Then T and T² have the very same periodic set and action, so are computably conjugate. They are different actions, since at a missed point D one has T D ≠ T² D. No closed combinator implements any conjugacy between them. Indeed a bijective combinator on closed β-classes is the identity by [A034 §5](../research/approaches/A034.md#5-why-a-missed-input-exists).

Even **representability of the action** can be lost while keeping the periodic action literally unchanged. Start with any computable proper injection T on closed β-classes. Choose D outside the image. Among Tⁿ D with n > 0 take as many different points as there are nonperiodic members of {I,Ω}. Map those chosen points bijectively onto these nonperiodic members and fix every periodic point. This is a c.e. partial isomorphism of the underlying equality relations. Both complements are nonempty by the infinite unrepeated orbit of D. Apply Shavrukov's Theorem 2.6, with no condition on iteration, to extend it to a computable class permutation J. Then

    V = J T J⁻¹

is proper, with the same periodic set and action as T. Its image contains both I and Ω, since any periodic point is in the image anyway. No proper injective closed term has this property by A034 §5. Thus conjugation on names can preserve even the locations of all periodic points while invalidating application by a single term.

## 4. Allowing arbitrary forward maps

For any closed F take the quotient B_F by

    x ∼ y   iff   Fⁿ x =β Fⁿ y for some common n ≥ 0.

This is an equivalence by advancing two witnesses to the larger time. It is c.e. and precomplete since it contains β. Write T[x] = [F x]. This is an injection on B_F, since an equality after applying T has a witness one step later for the two original arguments.

The periodic action on B_F is computably conjugate to that on actual periodic β-classes of F. Distinct periodic points cannot become equal at a common later time, by advancing to a multiple of their periods. Conversely a certificate Tᵖ[x] = [x] with p > 0 gives

    F^(n+p) x =β Fⁿ x

at some n. Advance x by a multiple of p at least n. This gives an actual periodic point representing [x]. The conversion and period certificates can be found by search, and the representative is unique as a β-class.

Let B_F^± be the direct limit obtained by allowing integer times. Names are pairs (x,k) of closed syntax and an integer, with

    (x,k) ≡ (y,l)   iff   F^(k+m) x =β F^(l+m) y

for some m ≥ 0 with both exponents nonnegative. Advancing the common m preserves equality. Translation acts bijectively. The map [x] ↦ (x,0) embeds B_F and translation extends T. Every point eventually reaches this embedded copy. In particular periodic points are already there, with exactly the action just described. No precompleteness of the direct limit is assumed.

**Classification.** For F and G the following conditions are equivalent.

1. Their B quotients are computably conjugate.
2. Their direct limits are computably conjugate.
3. Their actual periodic parts are computably conjugate, they agree on existence of a nonrepeating input, and either both induced injections on the B quotients are onto or both are proper.

The implication 3 to 1 is §2 since repetition is exactly periodicity on the B quotient. The implication 1 to 2 extends the conjugacy by retaining the integer time. From 2 one obtains the periodic conjugacy by shifting any periodic representative into the embedded copy and correcting its phase around the cycle. Presence of nonperiodic points is preserved since every point enters the copy eventually.

For the remaining necessity, there is an intrinsic test.

**The direct limit is precomplete exactly when T is onto.** If T is onto, search for a representative at time zero for each limit name. This always succeeds, so the precompleteness of B_F transfers. If T misses b, suppose the limit precomplete. Use a waiting name (v,k) whose program reads its own syntax and chooses n > max(0,−k). Command it to denote (b,−n), using b also for a representative. Translating the resulting equality by n gives

    b = T^(n+k)[v]    in B_F,

contrary to the missed point. The dependence of n on the actual integer in the name is essential.

More generally precompleteness passes to any c.e. space reached by a computable surjection on points from a precomplete space. On a defined answer in the target search for a preimage, totalize this partial computation in the source and apply the surjection. This proves necessity under isomorphism and excludes even a computable surjection from an onto case to a proper case, without a condition on translations. This proves the equivalence.

For example F = λx.x I is onto since λu.y maps to y. It has a nonrepeating orbit starting at Ω, whose iterates have successively more final I arguments. The induced injection on B_F is onto. Take G to be the [C010 lift](../research/claims/C010.md) of F. Projection gives a computable periodic conjugacy, with inverse by search for the unique periodic lift. G is injective and misses Ω, so B_G is just closed β-classes and its injection is proper. Both actions have nonrepeating inputs. Even after adjoining all negative times they fail to be computably conjugate.

## 5. Consequence for the count

By C010 every attainable fixed count can be sought among proper closed injections. In this class the periodic action up to computable conjugacy determines the **whole action up to computable conjugacy**. For instance, the [A006 shift](../research/approaches/A006.md#a-concrete-shift) is proper by taking height zero in a divergent column. Its only periodic points are the anchors. Indeed any positive repetition away from the anchors would require unequal numbers of steps to a meeting in the column graph, traversing a positive-weight cycle. Such components were collapsed. Consequently this shift is computably conjugate to some closed application exactly if a closed operator with the indicated number of fixed classes **and no proper cycles** exists. For necessity use the conjugacy. For sufficiency first apply C010 and then §2.

This is stronger than asking only for the count. A finite example could have other periods. In particular a pair of distinct proposed anchors for a computable map of codes and even an isomorphism of the underlying numberings leave the application step open. Which periodic actions admit any representative given by a closed term? [Q001](../research/questions/Q001.md) remains open.
