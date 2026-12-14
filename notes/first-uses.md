# First uses of a recursive input

14 December 2026 · [A126](../research/approaches/A126.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7703951404) · [Label plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7704280596) · [Checks](../reviews/A126.md)

## 1. Where the lower bound can fail

Let F be closed. Use finite β-conversion, closed solutions, Ω = (λx.x x)(λx.x x) and I = λx.x. For trees use the finite views of [C004](../research/claims/C004.md), which already see λx.Ω. A lower bound sought in [A125](uniform-views.md) is

    T(Fᵈ Ω) = T(S) for some d, with S fixed.                            (1)

Under finite fixed count this would imply that a common power has the same tree on **every** closed input. We give a restriction on first queries, a counterexample to an argument by just the two equations, and a test on the actual labels of an observation. The main question and even (1) under finite count remain open.

### First query

Suppose there are finitely many fixed classes. Use the one threshold b of [A125 §4](uniform-views.md#4-counting-arguments). Take any n ≥ b and any closed observer H. Run deterministic weak-head evaluation of H(Fⁿ S). Use the query convention of [A125 §5](uniform-views.md#5-the-tree-calculation), with **the one displayed S** marked. A query asks for the open head of a subtree of S, before applying the environment to it.

**At the first query of any address the stack supplies all the leading binders there.** In fact that open subtree must have a head normal form. This applies as soon as the address is reached, independently of eventual success.

To check the claim, expose the finite path of proper ancestors of the address in S by reductions under binders. Name the enclosing variables z₁,…,zₑ. Let U be the open subtree at the address, P = λz₁…zₑ.U and J x the expanded term with that occurrence replaced by x z₁ … zₑ. Then J P = S. Until the first query the same calculation runs on H(Fⁿ(J x)), with the suspensions and their environments copied as needed. When the query is reached with r pending arguments, the open parameter x is at the head with e+r arguments. The preceding binder of J can be contracted at the outset of each use. The proper ancestors give exactly the prescribed finite part of the query calculation. The first-use condition prevents any earlier diversion at a copy of this hole.

Write Kᵐ[W] for m fresh binders around W. Using x = Kᵉ⁺ʳ[Ω] and x = Kᵉ⁺ʳ⁺¹[Ω] gives failure and success on the binder test. By A125, P with e+r arguments must be able to give every closed term. If U has more than r leading binders every result still has a binder. If after at most r binders the head computation goes on forever, that computation persists under substitution and with further arguments. Both alternatives are impossible. Thus a variable head must occur after at most r leading binders. The argument includes the empty path and the empty environment. A second query of the same address need not be the first use of the modified expression.

### A counterexample to using just the axes

Let B X = λp.p X and choose S with S = B S by the fixed point theorem. Put L = λb.I. For j ≥ 1 let Dⱼ X apply X first to j−1 copies of I, then to L. We have S I = S, S L = I, so Dⱼ S = I.

For the shortest example put

    F X = B(D₂ X S),         M(X,Y) = B(D₂ X (D₂ Y S)).

Then F S = S and M(x,S) = F x = M(S,x) by **open β-conversion**. Nevertheless every positive iterate on Ω has tree B ⊥. Indeed D₂ Ω is bottom and D₂(F X) = D₂ X S L preserves bottom. The tail of S has a binder.

For any m ≥ 1 use the list of m indices 1,…,m−1,m+1, omitting the initial segment for m=1. Nest the maps Z ↦ B(Dⱼ X Z) around S in this order from outside in, to form F X. For M(X,Y) use Z ↦ B(Dⱼ X (Dⱼ Y Z)) at each position. The same open equations hold. If T(X) = Bʳ ⊥ then Dⱼ X has the tree of I for j ≤ r and is bottom for j > r. Thus T(Fᵈ Ω) = Bʰ ⊥ with h = min(d,m) by induction. Postcomposing M with further powers gives both axes at every positive depth.

All these examples have infinitely many fixed classes. The ordinary unfolding solution of §2 below has exactly m layers by the finite cut calculation there. Thus it differs from S by a finite view and [C004](../research/claims/C004.md) applies. In particular S is **not** the common class of two such unfolding solutions. The counterexample isolates the loss in keeping just the two equations and fixedness at their centre.

## 2. Direct tagged unfoldings

Use normal tags a,b with a ≠ b. For instance take a = λx.x and b = λx.x x. Use

    Vₐ = λu p f.f (u u a f),        Xₐ = Vₐ Vₐ a F.

Vₐ is closed and normal. Three deterministic head contractions give F Xₐ. This is the direct fixed point construction for F. It uses the unused argument idea from [C012](../research/claims/C012.md) without its evaluator. Mark the original Vₐ Vₐ as a seed of generation 0. When contracted it makes one seed of generation 1, and so on. Other steps may erase or copy seeds, preserving their generation. A seed is closed with no internal redex other than its root. A contraction at a proper ancestor of a seed cannot break into it.

For a closed H and a finite view, do weak-head evaluation to each requested constructor in H Xₐ, recursing through displayed binders or the indicated arguments of a variable. Skip holes. This suffices by [weak-head factorization](../research/claims/C019.md) as in A125. The calculation is identical at b except for the tags. Each occurrence of the marked recursion in this calculation executes the three steps as a block, since it always has its two arguments. All remaining copies are whole calls. In particular no tag is entered.

If the view succeeds and H(Fⁿ Ω) lacks it, the calculation must contract a seed of generation n. Otherwise replay it with every generation n call replaced by Ω and every earlier call unfolded to that cutoff. Equivalently, replace a depth j call by Fⁿ⁻ʲ Ω. Omit each three-step block. All other head steps replay and no displayed constructor is lost. Conversely Xₐ supplies every view of Fⁿ Ω by monotonicity, since Xₐ = Fⁿ Xₐ. Thus its tree is exactly the union of the trees at finite depth. The calculation does not suppose that the full tree occurs at one depth.

## 3. Reading the names of required contractions

Suppose Xₐ and Xᵦ have a common reduct R. Finiteness of the count suffices for a pair among infinitely many normal tags. Also any two prescribed tags work under finiteness. The expression Xₐ is given by a single closed map of a and is fixed for every closed a. The preimages of finitely many β-classes are enumerable and β-saturated. If all are proper, finite intersection of their complements by [Visser's theorem](../sources/README.md#labels-on-directed-reducts) contradicts coverage.

Use [Lévy's labelling](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=3), §2, with the [conventions of A031](../research/approaches/A031.md). Give the initial nodes separate letters, agreeing between the two terms outside the tag interiors. Label H and its application freshly. A word is a sequence of letters and bracketed words with two possible bracket signs. Height is nesting depth. The name of a redex is the label of its abstraction. At a contraction with name N append the lower bracket on N and the old variable label to each inserted root. At the result root append the upper bracket on N and the old application label. No other updates are needed. In this convention the first letter always retains the node of origin.

The two direct calculations of §2 have identical labels at displayed positions. The tags go only to unused arguments. The same letters enter each corresponding contraction. Each such displayed label L is independent of the reduction used to expose that position in its own initial term. Indeed [labelled confluence, Theorem 2.3](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=4), joins two exposures, and further steps below a displayed binder or variable spine preserve all its displayed labels.

A head contraction in the calculation contributes its upper bracket to some displayed label. At that instant the bracket is on the root of the replacement on the active left spine. At a later head contraction the labelled node either remains on that spine, contributes as the function abstraction inside a new bracket, or contributes its application label to the next root. It cannot disappear into a discarded argument. On showing a constructor its spine is displayed. Apply this reasoning on each requested subpath. This retention need not hold for arbitrary preparatory reductions.

A seed of generation n has abstraction name of height at least n. Its successor half is inserted at the function variable with the previous name bracketed. In particular a failure at depth n gives a displayed label L containing a bracket with content q of height at least n. Its first letter identifies one of the original half binders. In **any reduction** from this initial term, every surviving abstraction with that first letter is the literal half for this tag. A half can only be passed to the two prescribed positions inside its successor seed. It is closed, normal and its only use at the seed is the full contraction. Reductions elsewhere leave it whole, copy it or erase it.

## 4. Ordered chains on both sides

Now label H R with independent letters. For each displayed position let w be its label in this calculation. Let f and g replace the letters by the actual labels at H R inherited from the two initial reductions. The common reduct is used with one unlabelled calculation. All label operations commute with replacement of letters by words. Thus

    f(w) = L = g(w).

One integer c ≥ 1 bounds the heights of all replacement words, **independently of H and the observation**. Only labels in the two finite paths to R need be bounded, since the exterior letters have height zero. No single bracket content u of w can satisfy f(u) = q = g(u) for the name in §3. Such a bracket comes from an actual contraction in the calculation from H R. Its abstraction would have to be both literal halves. They differ even up to bound names.

Here is the finite word conclusion when n ≥ c. Somewhere within L there is a row of brackets, meaning the top-level brackets of L or of the content of a nested bracket. A bracket in this row contains q, possibly as its entire content. From this centre there are chains going **both left and right** with these properties.

* The positions strictly advance in the designated direction, possibly with gaps. All chosen brackets, including the centre, have one sign.
* The two contents at each step are images of the same word under f and g. Read left to right, the orientation is the same throughout the combined chain. Thus the heights change by at most c per step.
* The two terminal brackets have heights at most c, counting the outside bracket. The centre has height at least n+1. Hence each side has at least ⌊n/c⌋ steps.

The centre can enclose several other brackets on the path to q. Its sign need not be that of the innermost one. A single row must contain at least 2⌊n/c⌋+1 brackets of its sign.

### Proof of the word calculation

At the top level of an equal pair f(w) = g(w), map the brackets originally present in w into each output. The two maps are strictly increasing and preserve signs. Every bracket of height greater than c is in each image, since the extra brackets lie inside replacements of letters. A word of height h has image height between h and h+c. See [Labels](../formal/FrontierResearch/FirstUses/Labels.lean).

Take the top-level bracket enclosing the chosen occurrence, whose height exceeds c. If the two original indices agree, the contents of this same original bracket have equal images, and we may descend inside. This cannot continue down to the designated name since the two images would both be q. Thus at some level the two original indices differ.

At that level match each position in the first image to the position in the second image of the same original bracket. This is a strictly increasing partial bijection. At the displaced position its forward and backward steps go in opposite directions. Continue in both directions while the height exceeds c. Each next step exists by coverage. It continues strictly in the same direction by order. The row is finite, so each side reaches a bracket of height at most c. The bounds on successive heights follow from the common preimage. See [Rows](../formal/FrontierResearch/FirstUses/Rows.lean) and [Enclosure.main](../formal/FrontierResearch/FirstUses/Enclosure.lean).

**Consequence.** If the number of possible steps on one side of every such enclosing bracket stays bounded along tests missing at unbounded depths, these two tagged points cannot coincide. For example, a uniform bound on the shorter distance to an end of each enclosing row suffices. The test can be applied to the calculation at one normal tag, since the directly displayed labels agree at all normal tags. A contradiction for every pair gives an explicit infinite family. One contradiction under finite count also implies countably infinitely many fixed classes by [C001](../research/claims/C001.md).

## 5. Checks on the obstruction

For a finite word control write [u] for one sign. Let a be a letter and A the word a[a]a. Take the five letters l,h,m,k,r with images (a,a,a,A,A) under f and (A,A,a,a,a) under g. Then

    f(l[h]m[k]r) = a[a]a[A]a[a]a = g(l[h]m[k]r).

The centre has content A, of height one, with no common preimage among the bracket contents h,k. Both neighbours have height one including the bracket. The bound at c=1 is attained. These words test the combinatorics alone.

For the specific upper bracket contributed by a seed, the first two rows containing it on the way out cannot serve as the displaced row. The seed application itself and the application to the tag have their original one-letter labels, since they lie inside each call. On consuming the seed the p-binder's name acquires just the upper bracket on the seed name, between letters. The p-binder is unused. Its contraction gives the f-binder a name with just the upper bracket on that p-name, again between letters. Each of these rows has just one bracket. Any displacement enclosing this occurrence must be farther out.

At the term level, equality of just the open axes fails to give (1) by §1. The stronger label test uses actual collision paths. Large rows alone do not certify a collision. In particular, even the label of the right half of a repeatedly unfolded seed can accumulate a long list of lower brackets. What matters is displacement with **both** chains. The word theorem is checked in Lean. The arguments relating labels to reductions, the parameter calculation and the examples are ordinary proofs.

The next step is to keep the head contractions in order, including the actual function and argument at each step. Do the two histories require many contractions producing prescribed β-classes before a deep recursive use? This is separate from deciding equality inside subterms which never reach a visible head. [TLCA 25](../research/problem.md) remains open.
