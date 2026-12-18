# Changing just one inert argument at a time

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7829091193) · [Evidence](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7829371618) · [Review](../reviews/inert-fibres.md)

Can identifying two inert labels put all fixed points into one class, leaving just two answers in pure β? Even **one change in genuine reducts of any pair of outputs** allows as many β-solutions as possible. Conversely, under a finite count, a difference made of such changes from the common tagged solution must recur in unboundedly many disjoint places. There is a stronger restriction on how the changes can act together (§4).

We use closed finite λ-terms modulo β, including terms with no normal form. A theory is a congruence on closed terms containing β. Write Ω = (λx.x x)(λx.x x) and b(i) = Ω ī with Church numerals. Each b(i) can reduce only to itself. Distinct b(i) are β-inequivalent by Church–Rosser. All results here are ordinary proofs. [TLCA 25](../research/problem.md) remains open.

## 1. One operator for every finite table

There is one closed injection F with these properties.

* Given **any** finite nonempty sequence of choices between b(i) and b(j), i ≠ j at each position, assign a closed input Xᵥ to each binary vector v. There is one template with precisely one hole per position. For **every** v the term F Xᵥ reduces to this template with the corresponding choices in the holes. Inputs can be repeated or divergent. The reducts agree literally outside the holes up to binder names.
* For every closed R there is a closed W such that

      W t = F (W (R t)),
      W t = W u   iff   Rⁿ t = Rⁿ u for some n ≥ 0.                         (1)

  In particular all closed classes inject into the fixed points, and there are disjoint cycles of every positive length. In **every** theory identifying a single pair b(i), b(j) with i ≠ j, the entire action becomes constant and its periodic set has one class.

Thus neither a bound of one on the number of edits per pair nor arbitrary simultaneous finite tables suffice for finiteness. The number of fixed classes in this example is countably infinite, both overall and in the sole fibre of fixed classes over the indicated quotient.

### The list

Use the literal [A123 list C](finite-without-return.md#2-normal-generators) with Church pairs ⟨u,v⟩ = λs.s u v, right nested. Write

    L(X) = C(⟨0,X⟩),              F = λx.L(x).

Here C and L denote inlined expressions. Vertices are β-classes of closed payloads. Give each table m in an effective enumeration its own numeral. For each v print **once** the edge

    ⟨0,Xᵥ⟩   —   ⟨1,m,dᵥ⟩,                                                 (2)

where dᵥ is the tuple of choices in v, a single term for one bit. No filler edges are needed. A given auxiliary vertex occurs only once. Indeed projections recover m and every entry. Different tags also separate ordinary and auxiliary vertices. The graph consists of disjoint stars and isolated vertices. In particular any connected ordinary vertices are equal. The [A123 score](finite-without-return.md#reading-a-finished-forest) proves injectivity of F. Each edge connects equal C values.

The same construction can simultaneously handle any given computably enumerable list of true β-inequations p ≠ q. Add tables allowing the listed pairs in any position, with new numbers for the tables. The graph reasoning still applies. Equality in the resulting theories and (1) still follow. For general p,q the holes in the forward reductions below may contain reducts of their entries.

### A single simultaneous reduction pattern

Let k be the last level for table m. At levels 0 through k follow just the original payload down, with **one front expansion** at each level, normalizing indices. The root at level h receives the first printed term E(h̄) and the original payload enters the unique child. At each of the finitely many levels h choose in advance a common reduct of E(h̄) and its specified ordinary endpoint. Use this spelling in the final tree. All side tails are the unchanged terminal generators. Put ⟨1,m,dᵥ⟩ as the deepest old payload.

To obtain this very tree from F Xᵥ, start with ⟨0,Xᵥ⟩. At the level printing (2) for v take **one back expansion instead**. The old ordinary payload stays at that root, where it reaches the chosen spelling. The child now has second print D(h̄), β-equal to ⟨1,m,dᵥ⟩. This packet can reduce only to itself, so D(h̄) actually reaches it. Continue with front expansions. This proves the claim about all the reducts, without needing a conversion that expands a marked occurrence backwards. For other table entries p,q take a common reduct of the second print and the packet at each chosen edge. Reduction of a literal packet only reduces entries. By finite confluence choose one common further reduct per position and choice across all vectors.

For example one bit suffices to equate F X and F Y under b(i) = b(j) for *every* X,Y. The unique output in the quotient is fixed. No assertion about a reduction deleting a free variable is needed.

### A uniform infinite variant

Include also a new packet number m for each program in an enumeration of partial computable functions from naturals to codes of closed terms. For each input i returning a valid code X emit the edge between ⟨0,X⟩ and ⟨1,m,b(i)⟩ once, dovetailing with the preceding tables. Since the latter supply infinitely many edges the combined stream is total. All packets are still leaves. One ordinary closed program

    B m z = C(⟨1,m,z⟩)

therefore satisfies B m̄ b(i) = F X whenever m on i returns X. It need not recover i from b(i). This says nothing about computing a code of an arbitrary argument.

## 2. Which classes really survive in β?

Use the [ordered projection for arbitrary unfinished reductions](ordered-links.md#2-actual-joins-including-unfinished-reductions). In any common reduct of L(X), L(Y), the two old payloads must occupy the same position in the matched expansions. Indeed their classes agree by injectivity. A first split requires an edge whose two ends can be connected using only later edges, impossible in this forest with no repeated edges. The projection gives a common reduct of the two old payloads **inside** the original common reduct. Since they are literal pairs, it contains a common reduct of X,Y as a strict subterm.

Take

    D = λd t.L(d d (R t)),          W = D D.

Then W t reduces to L(W (R t)). This gives the first equation of (1) and the reverse implication of the second by iteration. For necessity take any common reduct V of W t and W u. If neither outer application has been contracted, its last argument gives t = u. If one has been contracted, V is an abstraction and both have been contracted. Indeed D D first exposes λt with a body that starts with λa, the binder of C. Reductions under the binders cannot remove either binder. Any work inside D or under λt before the two head contractions is replayed after them by substitution, including work inside both copies of D. Thus V is a common reduct of L(W (R t)) and L(W (R u)). By the preceding projection there is a strictly smaller common reduct of W (R t) and W (R u). Induction on size gives (1). No bound on completed stages of the printers or normalization of R,t,u was used.

Use R = I for the fixed point injection. For cycles of length r choose R cyclically advancing one of r projections in the first field of a pair and preserving its second field. On the pairs of projections with arbitrary closed terms R is bijective. Hence W is injective there and F acts by reversing that cycle. The result is a closed injection of all classes into pairwise disjoint cycles of length r. Countability supplies the upper bound.

## 3. What finite count forces in the other direction

From here F is **arbitrary**. Assume it has finitely many fixed classes. Take the common tagged fixed class U below. Suppose another fixed class V differs from U, but the two agree in the least theory T identifying p = b(i) and q = b(j), i ≠ j. This includes the proposed construction with just one class of fixed points in T.

For every positive k, every spelling of U and every r ≥ 0, there is a reduct P of that spelling with k disjoint groups of literal p or q occurrences. At the occurrences of one group swap p and q simultaneously. Then

1. changing **any one** group gives V,
2. changing **any subset** gives a class in the actual range of Fʳ,
3. every further reduct still admits such groups.

Nothing says the mixed results are fixed. For any cofinal reduction sequence the conclusions hold from some stage on, with the threshold allowed to depend on k and r.

**Proof.** Agreement in T is witnessed by reducts differing at disjoint p,q positions. Indeed a marked p or q is closed, never supplies a binder and makes only identity steps internally. In a forward reduction keep all descendants of marks under copying, discard erased ones and replay all external steps with the other filling. To compose two such comparisons take a common reduct of the two middle terms, replay on both outsides and compare. Two positions occupied by p or q are either equal or disjoint since neither strictly contains either one. Drop the positions where two changes cancel. This gives transitivity and the relation clearly respects application, contains β and identifies the prescribed pair. Conversely such a witness suffices by congruence.

Use [Paired inputs §1](paired-inputs.md#1-keeping-the-input-free) at k tags. For clarity the same U works for all k. In that construction

    Vₐ = λv p f.f (v v a R Q),       Zₐ = Vₐ Vₐ,       Sₐ = Zₐ a R Q,

where R,Q are closed normal terms with R x Q = F x openly. The Sₐ at closed normal tags a are fixed. One class U is obtained at infinitely many distinct normal tags by finiteness. Choose k such tags. Take a common reduct and track each initial seed Zₐ, passing to its one successor at each seed contraction. At other contractions use copying and erasure as above. A surviving seed has normal halves. Thus the terminal groups from the k traces are pairwise disjoint. Choose n strictly above every generation used. In terminal group h replace a seed of generation g by

    λp f.f (Fⁿ⁻ᵍ⁻¹ zₕ).

The resulting template M has value U at the all-U tuple and value Fⁿ zₕ when only zₕ is free. Indeed on the corresponding trace this replacement respects succession by β, and restoring other groups with U restores the original seeds up to β.

Use the two representatives from the T comparison in every slot of M and apply Fʳ afterwards. Group the changes by slot, including every occurrence of that slot. This family has properties 1 and 2 since both U and V are fixed. Its all-U instance is β-equal to any given representative of U. Take a common reduct and transport the groups by the same replay argument. No entire group can vanish as U differs from V. The argument applies again to any continuation. This proves all three assertions.

## 4. A test on actual outputs only

Here is a test against **every** finite count for a proposed F with the tagged centre U and second solution V of §3. Try to assign real scores to the β-classes in the range of Fʳ with different values on U and V. Use any fixed r ≥ 0. For a reduct P of U form the Boolean cube obtained by independently swapping each literal p or q. Suppose arbitrarily far along a cofinal sequence we can read the scores by a polynomial of uniformly bounded degree in these bits, and the readings on the vertices **in the range** are uniformly bounded. Coefficients and the polynomial itself can depend on P. No rule is required outside the range.

**This is impossible.** In particular when the range lies in a family with a bounded additive score one needs to check how many independently variable positions can occur together in each summand. Unboundedly many summands are harmless for the degree. Alternatively a polynomial rule of bounded degree separating the pair, without the boundedness hypothesis, forces unbounded scores even on the part of the range in that one T-class.

For the proof normalize U,V to 0,1. In the special cube of §3 tie the variables of each group together and put unused variables to zero. This gives a polynomial on k bits of degree at most d, the proposed bound. Reduce all positive powers of individual bits to first powers. It is 0 at the origin, 1 at all k unit vectors, and bounded by B everywhere on this cube by property 2. Averaging over subsets of size j gives a polynomial f(j) of degree at most d. Indeed for a monomial of size l the mean is

    j(j−1)…(j−l+1) / [k(k−1)…(k−l+1)].

Take d ≥ 1 and k = d m with m an arbitrarily large integer. Then g(x) = f(m x) has values bounded by B at 0,1,…,d. In the fixed interpolation basis on these d+1 points this uniformly bounds its derivative on [0,1]. But g(0) = 0 and g(1/m) = 1. This contradicts the mean value theorem.

The same proof rules out uniformly bounded polynomials giving values within any fixed error less than 1/2 at U and V, without accuracy elsewhere. In particular a uniformly bounded number of adaptive queries to the changed positions cannot decide even these two classes on every late cube. This also follows directly by making every query on the unchanged input and then changing a group missed by all queries.

### Two limitations

The argument is about **readings** of a common reduct, with its positions fixed. A search for β-conversions can inspect arbitrarily many positions. A finite set of possible answers by itself gives no degree bound. Even the Boolean function returning 1 on every nonempty set of changes has degree k on k bits and behaves as required on the origin and the singletons.

If the **whole** T-class of U is finite modulo β, some positive power of F acts idempotently on it. This follows from the finite transformation on that invariant class. The image can contain nontrivial cycles of F. Even if all mixed assignments eventually reach U or V, the resulting two-valued function could have unbounded degree. Nor does constant action modulo T on all closed inputs give a finite fibre. Sections 1–2 give an explicit counterexample. If both finite fibre and constant action in T hold, F has finite β-range and is constant by the [range theorem](equivariant-numberings.md#1-setting) applied to the disjoint enumerable preimages of the finitely many outputs.

The outstanding question is whether the unbounded joint dependence required in §4 can be maintained by a fixedness test on **all** terms while excluding further solutions. Neither the counterexample nor the restriction supplies that exclusion.

## Checks

[The controls](../experiments/inert-fibres/trace.py) and [recorded output](../results/inert-fibres/trace.json) use the following commands from the repository.

```sh
python3.12 -B experiments/inert-fibres/trace.py | diff - results/inert-fibres/trace.json
export ELAN_HOME="/Users/marcushenglein/Documents/ChatGPT/Research/TLCA/.tools/elan"
export PATH="$ELAN_HOME/bin:$PATH" LEAN_NUM_THREADS=1
cd formal
python3.12 -B ../experiments/inert-fibres/trace.py --stdin | lake env lean --stdin
```

Lean checks (1) for the specific syntactic driver D, assuming the two properties of the inlined body L. The first is that it starts with a binder. The second is reflection to a strictly smaller common reduct. It uses exact weak head factorization, with no normalization hypothesis. The axiom report for `exactTime` lists `propext` and `Quot.sound`. The printed graph, projection and score arguments are ordinary proofs. The Python controls test the common path on symbolic endpoints for 276 tables, stabilization for all 3,413 maps on one through five elements and interpolation coefficients by exact rational arithmetic. They do not test general λ-convertibility.
