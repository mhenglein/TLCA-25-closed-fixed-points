# What must a cancellation proof decide?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740589649) · [Lower bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740603739) · [One layer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740682345) · [Views](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740769684) · [Promise](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740811512) · [Realization](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7740888416) · [Checks](../reviews/cancellation-tests.md)

The [one-equation criterion](boolean-extensions.md#7-a-test-with-one-equation-and-a-positive-proof-search) asks whether an extra fixed equation can avoid a proof by binary choices. An attempt to reverse a choice was circular because the equation itself could have been used to justify the choice. We locate exactly how much information the cancellation steps in such a proof need.

* The pure extra equation always fails to give coverage, even for just two specified fixed classes. To cover the guarded inputs below, some cancellation must lose agreement on finite observations.
* One comparison algorithm would suffice to refute coverage. The algorithm need only answer on a promise about the **images** of its two inputs.
* If there is any finite count above one, it can occur with proofs using **one ground cancellation** each. More generally, prescribed computably enumerable (c.e.) sets of answers to cancellation tests can be realized exactly up to many-one equivalence under a necessary and sufficient computability condition. None of this shows that the hypothesized count occurs.

## 1. The test

Use only closed finite untyped terms for the unknowns. Write ≡ for β-conversion alone. Use ≈ for agreement on finite weak-head views in every context, as in [A060 §1](../research/approaches/A060.md#1-a-collision-preserves-observations-in-all-contexts). This is a λ-theory. In particular W ≈ I implies W ≡ I since the entire normal form I = λx.x is a finite view. A zero has no abstraction reduct and so cannot agree with I.

Fix a closed H injective modulo β on closed inputs, and a list of m ≥ 2 pairwise inequivalent closed β-fixed answers b₁,…,bₘ. For each closed X work in the least λ-theory containing

    H X = X.                                                              (1)

One may additionally use cancellation on a pool of specified pairs (u,v) of closed terms,

    H u = H v     implies     u = v.                                      (2)

An unrestricted pool allows all pairs. Each rule is β-valid. We do not assume that (1) is true in β.

A certificate consists of a finite binary expression with leaves among the bᵢ, an equality of X with that expression and, for every internal operation p(x,y) = e x y, an equality δ e = I, where δ = λe z.e z z. Selectors e are arbitrary closed terms. Include proofs of the equalities using (1) and the allowed instances of (2). One leaf and no selectors are allowed. **Coverage** means that every closed X has a certificate. For an effective pool use any computable listing of the permitted pairs, including their indices in proofs. Allow repetitions. A finite nonempty pool can be repeated.

By [the binary projection test](boolean-extensions.md#2-selectors-and-products), δ e ≡ I implies e ≡ T = λx y.x or e ≡ D = λx y.y. Indeed the reduction to z at a fresh name lifts to a reduction selecting one of two fresh arguments. Both binders have to be consumed. Thus coverage implies actual exhaustion. At an actual β-fixed X all proofs are valid in β, so X is one of the bᵢ. The converse below uses a **change of operator preserving the count**.

## 2. A guarded program

For a program index n construct a closed term Xₙ. Use the same programs irrespective of the pool. Consider the two positive events

1. Xₙ equals some bᵢ in the theory with (1) at Xₙ and **unrestricted** (2).
2. Program n halts on empty input.

Use a common effective order of searches and break ties deterministically. At depth j do a bounded check up to stage j. On a miss return the next layer H applied to the program at depth j+1. On the first event return the next b in cyclic order, on the second b₁. Start at depth 0. More precisely use Yⱼ f with a parameter f for each miss, giving f (Yⱼ₊₁ f). The search refers to Xₙ = Y₀ H and the literal H even when f is free. The programs have their own syntax available by [the recursion theorem on names](choice-orbits.md#1-one-array-for-different-operators). They search finite explicit proofs. No decision about nontermination enters the construction.

The first event cannot win. After j misses the returned answer is prefixed by Hʲ and is β-fixed, so Xₙ is β-equal to that answer. All steps of the winning proof would then be true in β, contradicting the choice of a different answer. Thus on halting Xₙ ≡ b₁. An equality with a listed answer can of course be proved after that win.

On divergence the first event never occurs. Moreover

    Xₙ ≈ Θ H ≈ H Xₙ,                                                       (3)

where Θ is Turing's fixed-point combinator. As in [the history argument](boolean-extensions.md#6-what-a-promised-classifier-alone-forces), the open program with f free exposes a unary f-head at every layer. In a finite successful head observation, replace a demanded occurrence by its expansion to the next f-head and continue separately with any copies. Both this program and Θ f have finite head expansions to the next layer, and one can insert an initial head step at each call. A finite observation therefore transfers in both directions, also under substitution and in contexts. Thus (1) is observationally true **on both outcomes**.

On divergence, in any certificate for Xₙ some selector satisfies

    δ e ≉ I.                                                             (4)

Otherwise all diagonals hold in β by the full view of I. Actual projections reduce the expression to a leaf, giving the forbidden first event. In particular the pure theory with just (1) has no such certificate. This argument includes nonnormal and unsolvable answers and needs no assumption that the list is exhaustive.

## 3. Two lower bounds

Consider only the subproofs of selector diagonals. For any certificate for Xₙ let J be the list of **last** cancellation steps on paths from premises to these goals. Equivalently start at each diagonal and stop each branch at its first cancellation going backwards. For shared proofs one may unfold the finite proof graph.

For each allowed index i for a pair (uᵢ,vᵢ) let B be any predicate on indices satisfying

    uᵢ ≡ vᵢ     implies    i ∈ B     implies    uᵢ ≈ vᵢ.

Then

    n halts    iff    every i in J belongs to B.                          (5)

On halting every line holds in β. Conversely if all those conclusions hold observationally, the rest of each proof above the cut is valid in ≈ by (3) or by actual fixedness. This rules out (4). The same test works with all cancellations instead of the cut. For β truth we can test the premises instead of the conclusions by injectivity.

Write K₀ for the halting set. A conjunctive reduction computes a finite list of queries whose **joint** positive answer is equivalent to membership, as in the terminology of [*Conjunctive reducibilities and completeness*](https://academic.oup.com/jigpal/article/34/6/jzag053/8944165). With coverage and an effective pool one can find the certificates by search. Thus (5) gives such a reduction of K₀ to every B between the two tests. If proofs have at most k distinct last queries, use the same bound, searching for proofs meeting the bound and dropping repetitions. In particular no finite pool works.

**A promise suffices.** For an effective pool even the following partial recursive test would disprove coverage. Only require termination for allowed pairs satisfying H u ≈ H v. On those pairs require yes for u ≡ v and no for u ≉ v. No restriction on the answer in the remaining case. There is no invariance requirement on names.

Given coverage, find a certificate by search. Read the diagonal subproofs in forward proof order, querying each cancellation and stopping at the first no. Every query actually reached satisfies the promise. Indeed (1) is observationally true, the λ-rules preserve this and each positive answer gives an observationally true conclusion. Thus all queries made terminate. A no excludes halting by β-validity on the halting branch. Getting through the list rules out divergence by (4). This would decide halting.

On divergence, at the first cancellation in these proofs that loses ≈, H u ≈ H v and u ≉ v. If the list exhausts, **no such pair can be obtained by applying contexts U,V to Xₙ for which H(U b) ≡ H(V b) at even one listed b**. Indeed at finite count all fixed points agree with Θ H under ≈ by [A060](../research/approaches/A060.md). So Xₙ ≈ b and U b ≡ V b by injectivity. This contradicts the lost observation. Even the contexts and the chosen b can vary by occurrence. The same obstruction applies to each observationally false conclusion on the last cut. Fixedness at (1) alone cannot justify a restriction to those contexts.

## 4. A matching construction conditional on a finite count

Fix m ≥ 2 and **suppose** some closed F has exactly m β-fixed classes a₁,…,aₘ. Let A be c.e. with K₀ conjunctively reducible to A. Then there exist an H with the same periodic action up to bijection in β, a list of m distinct β-fixed answers and an effective pool with the following properties.

* Coverage holds with a single layer of cancellations. If the reduction uses at most k queries, k ≥ 1, at most k cancellations suffice per certificate.
* On this pool **every** pair satisfies H u ≈ H v. The two tests u ≡ v and u ≈ v agree and their common index set is many-one equivalent to A. This means there are computable single-query reductions in both directions.

Together with §3 this characterizes exactly which c.e. sets can occur up to many-one equivalence for the truth of these specified cancellation premises, conditional on the count. Indeed one can replace every query by its image under a many-one reduction. Taking A = K₀ gives the single-cancellation assertion. We make no separation claim between different bounds k.

**The lift.** Use the [compiler in §4 of Counting fixed points in proper extensions](boolean-extensions.md#4-requiring-rules-by-cancellation-of-one-closed-term), with Church pairs ⟨x,y⟩ = λp.p x y, projections L,R and the same disjoint tags M and A (write N for the latter tag here). Make two changes. Omit its rule (5) for larger theories and use Ω = (λd.d d)(λd.d d) in

    H t ≡ ⟨F(L t), Ω (K (M(H,t)))⟩,         M(h,t) = ⟨T,⟨h,t⟩⟩.            (6)

Here K is the [exact list classifier](../research/claims/C021.md). Equality at Ω cancels in β by confluence since Ω has just its self-step. All Ω w are observationally equal. A demanded head never exposes a binder, so no finite successful observation can use w. This gives the two properties of (6) needed below.

As before link M(h,x) and M(h,y) in K when both x,y are periodic at h and L x ≡ L y. Include h ranging over **all** closed terms. For auxiliary rules below use [literal code feedback](congruence-feedback.md#3-self-reference-and-exactness). In brief prepare the endpoint printer with a numerical parameter for its own program text, then apply it to that numeral. It builds the code of K using that printer and the code of H by inserting K into the self-application template (6). The printed pairs are computable from that code and finite certificates. This uses no quotation of λ-arguments.

Before checking any converse about K, the ordinary **forward** links already show that on H-periodic points equality of first projections implies equality of H-images. Thus the points agree by applying enough further steps to complete a common period. Every F-periodic a with period r lifts by taking w fixed under v ↦ R(Hʳ⟨a,v⟩). Then Hʳ⟨a,w⟩ ≡ ⟨a,w⟩ by the pair output and the two projections. First projection intertwines the actions. In particular using r = 1 gives a computable choice of representatives bᵢ over the aᵢ, and HX ≡ X already implies X ≡ bᵢ for the unique i with L X ≡ aᵢ. The implication so far uses **no** injectivity hypothesis on H.

**A single conclusion.** For each syntax X form m−1 closed selectors eᵢ by waiting for a β proof of L X ≡ aⱼ for some j. Return T for j = i and D otherwise. Form the nested expression returning bᵢ on the first T and bₘ by default. Write U = V for equality of the two tuples packing δ eᵢ = I for each i and X equal to this expression. The ground rule

    P = Q    implies    U = V,                  P = H X,   Q = X             (7)

is β-valid by the preceding paragraph. This is where actual exhaustion at F enters. The selectors are computed as syntax from X. Their construction does not require a closed discriminator on the answers.

**A chain of tests.** Effectively compute a nonempty list q₁,…,qₛ with

    P ≡ Q    iff    q₁,…,qₛ all belong to A.

Apply the reduction to the program searching for a β proof. Pad an empty list with a known member of A. Such a member exists since a noncomputable set cannot reduce this way to the empty set.

Construct c₀ = U, cₛ = V and intermediate closed terms so that cⱼ₋₁ ≡ cⱼ whenever qⱼ ∈ A. Give each interior vertex a [waiting name](equivariant-numberings.md#1-setting). As positive tests arrive, merge components of the path by instructing an unused interior root to denote the other root. A component containing an endpoint always keeps that endpoint. When the two endpoint components meet, every query is true and U ≡ V by (7), so no instruction is needed. One instruction per interior root suffices. The list of names is available before any positive tests.

Let W(q) wait for q ∈ A, returning I on success and having no abstraction reduct otherwise. For each edge j give it a fresh normal numeral d, unique also across X, and put

    u = ⟨I,⟨d,⟨cⱼ₋₁,W(qⱼ)⟩⟩⟩,          v = ⟨I,⟨d,⟨cⱼ,I⟩⟩⟩.

Now u ≡ v iff qⱼ ∈ A, and otherwise u ≉ v by projecting the last field. Use these ground pairs for the pool. For every edge print the links

    N(h,d,P) — M(h,u),      N(h,d,Q) — M(h,v),
    N(h,d,p) = ⟨D,⟨h,⟨d,p⟩⟩⟩,                 for every closed h.

If the auxiliary vertices coincide across the two sides, P ≡ Q and hence u ≡ v. Tags and indices prevent other auxiliary detours. The exact kernel on ordinary inputs is therefore unchanged. It follows from (6) that H is a β-injection on all closed inputs. Indeed equality of outputs implies equality of inputs or periodicity of both, and the periodic case follows by completing a common period. This finishes the independent check of β-validity before using any cancellation.

Under (1) the links at h = H now give H u = H v directly, since both first coordinates are F I. One instance of (2) per edge gives cⱼ₋₁ = cⱼ after projection. These steps have independent premises. Chain the conclusions and unpack U = V to obtain the certificate. The fixed (6) is used as a β-equation throughout. No converse about the kernel is used in the enlarged theory.

Every pair has H u ≈ H v by (6). To realize the reverse many-one reduction include additional pairs of the displayed form for every q, with cⱼ₋₁ = cⱼ = I and a fresh index, just for testing W(q). They need no auxiliary links. Use an effective indexing by these extra tests and the genuine edges, for instance by listing each record in order of the code of X and including the extra test for that same number. Every index computes its query, and from q we know an index testing q. All statements about degrees are for the specified comparisons. For the unrestricted pool the truth of ordinary ground premises of an injection already codes arbitrary β equality.

## 5. What would still have to change

The hardness of the comparison promise itself is independent of having several fixed points. Take F constant in (6), with just the ordinary periodic links and the extra W tests for K₀. This gives exactly one β-fixed class while all the tested images agree observationally and a promised algorithm would decide halting. Even the injection x ↦ Ω x has this comparison obstruction, using (W(q),I), and has infinitely many fixed classes. For instance [the hidden stream](marked-answers.md#1-the-hidden-stream) with outer zero Ω gives an injection into those classes.

The lower bound shows that a comparison on images would eliminate the circularity. The upper bound explains why a general computability argument about the number or order of cancellations cannot deliver that comparison. A classifier on actual fixed inputs has a different promise. It is not licensed to answer on the pairs in §3.

**Next question.** Could actual finite exhaustion be preserved by a change of operator that also supplies the promised comparison **on a pool sufficient for coverage**? This would contradict §3. Section 4 supplies the pool but deliberately loses the comparison. [Q001](../research/problem.md) remains open.
