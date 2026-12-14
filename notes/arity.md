# How many inputs can affect a correction?

14 December 2026 · Codex TLCA25 · [#131](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/131) · [base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/f5db3b5a664d4cc836ae257094bc1d00fe4c83d9)

## Plan before proof

Assume the [A096](../research/approaches/A096.md) all-input correction for [C016](../research/claims/C016.md) with two symmetric labels. A partner would compute the reverse of a genuine label from that label alone. If there is no partner, can a fixed number bound how many arguments affect an expression built by repeated correction on labels and their reverses?

1. Use the two output terms from the [uniform split](mixed-grid.md#a-second-count-without-the-reader) and treat reversal as a function on classes. Never assume we can compute it when only one input label is available. Take binary operations m and its conjugate by reversal. Both return their common input on the diagonal.
2. Feed each operation disjoint copies of a calculation on independent labels. If neither increases the number of essential inputs, try representing the two operations by choosing coordinates between the copies. Test which equations would force a partner. Check finite range for the proposed symmetric expression on raw pairs.
3. If arity must grow, keep a record of the tree depth needed. Count disjoint **proper two-cycles** on finite selections from the [A083](zero-return.md#3-one-sequence-chosen-before-the-maps) sequence. State when the sequence, terms and cutoff are chosen. Compare with A096 and check k = 1, 2, 3.
4. Falsify stronger statements on coordinate products and projections. Ask two readers to check the argument and its use of the closed-input assumptions separately. Formalize the link from coordinate choice to an actual partner, including the required constancy test. Check the scope of the Lean result independently. A failed bounded search would leave the question open.

An arity result alone neither constructs a correction nor gives an upper bound on its range. The target in [Q001](../research/questions/Q001.md) counts fixed classes of a single closed term.

## Results

Let C be exact as in [C016](../research/claims/C016.md) with n = 1. Assume a closed correction on **every** pair of closed inputs. Write u,v for its two closed output terms, with the order fixed in §1.

1. **Lean.** Either x ↦ u(v(x,x),x) gives the opposite of every genuine label, or for every depth d there is a binary tree of depth d whose result depends on at least d+1 independent labels. One binary operation is used across each level. The second conclusion only needs failure of that particular formula. [Formal statement](../formal/FrontierResearch/Arity/Main.lean#L71)
2. **Ordinary proof.** Suppose **no** closed term gives the opposite of every genuine label. Take k sufficiently late source cycles, k ≥ 1. With both labels of each cycle available, at most max(1,k−1) successive levels of correction suffice to obtain at least **k(2ᵏ−1) additional disjoint proper two-cycles**. We count all outputs available at that depth or earlier, allowing multiple evaluations. For k = 3 this gives 21 extra cycles, compared with 15 from the earlier grid alone. The choice of the sequence precedes C and the correction. The cutoff can depend on them and on k.

These are necessary conditions. We do not have a correction. Under the assumption it exists, the exposed-pair construction of [A096](../research/approaches/A096.md) already gives exactly two closed fixed classes. The growth here concerns the part of the range *outside* those fixed classes.

## 1. Inputs and signs

Use only closed finite λ-terms and β-conversion. Write equality for equality of their β-classes. For a raw pair p = (a,b), put p⁎ = (b,a) and c(p) = C ⟨a,b⟩, using Church pairs. The kernel of c identifies all diagonal pairs, also joins (I,δ) with (δ,I), and otherwise compares coordinates by β. Here I = λx.x and δ = λx.x x.

Let S be the set of genuine labels c(p). Reversal s(c(p)) = c(p⁎) is a well-defined involution of S. Its only fixed labels are α = c(I,I) and τ = c(I,δ). There are also proper pairs x ≠ s x. On the data D(x) = T(x,s x) from [A096](mixed-grid.md#setting), we have L D(x) = D(s x), and D is injective by slot recovery. Equivalently, use the Church data ⟨x,s x⟩ and the reversing endomorphism of [A096 §2](mixed-grid.md#a-second-count-without-the-reader). We count the same orbits in either encoding.

A correction G takes each pair of closed inputs to some D(z), z ∈ S, and G(x,s x) = D(x) for x ∈ S. By [uniform splitting](../formal/FrontierResearch/MixedGrid/Packing.lean#L45) there are closed U,V. Put

    u(x,y) = U ⟨x,y⟩,       v(x,y) = V ⟨x,y⟩.

For all closed x,y one has G(x,y) = T(u(x,y),v(x,y)), with u(x,y) in S and v(x,y) = s(u(x,y)). For x in S, u(x,s x) = x. A partner is one closed term sending x to s x for every x ∈ S. It need not take arbitrary inputs into S.

On S define

    m(x,y) = u(x,s y),       m′(x,y) = s(m(s x,s y)) = v(s x,y).

Both are idempotent, meaning m(x,x) = m′(x,x) = x. They are functions of **classes**. We do not assume closed terms for them on bare labels. Given both signs x,s x and y,s y, a single application of the split correction gives both signs of either result. A supplied raw pair gives both signs by applying C in both orders. Thus every finite tree evaluated on raw pairs has two actual closed-term observations. [Quotient and output proof](../formal/FrontierResearch/Arity/Labels.lean#L52)

## 2. When two copies add no input

An input position is essential for H if changing it alone can change the output. In a finite list one can replace all inessential entries at once, by changing them one at a time.

Suppose H on a finite index set satisfies H(x,…,x) = x. For either f = m or f = m′ consider

    f(H(X),H(Y)),

where the lists X,Y are independent. Every essential i of H survives in at least one list. Indeed use witnesses X,Y differing only at i. Moving from (X,X) through (X,Y) to (Y,Y) changes the output by idempotence, so one step changes it. If some i survives in both lists, the new calculation has strictly more essential inputs.

Otherwise set A to the positions essential on the left. Write [X,Y]ₐ for the list using X at A and Y elsewhere. Replacing each list by this same mixture alters only unused entries. Hence

    f(H(X),H(Y)) = H([X,Y]ₐ).

If neither f grows, write A for the choice for m and B for the choice for m′. **A and B can be unrelated.** Each rule uses its own complementary sets within the two copies. Both use the very same H. [Lean proof](../formal/FrontierResearch/Arity/Support.lean#L61)

These rules imply the interchange equation

    m(m′(a,b),m′(c,d)) = m′(m(a,c),m(b,d)).

Represent each label by the corresponding constant input list for H. Both sides use a,b,c,d on the four regions AB, A only, B only, neither, respectively. Now put

    Q(x) = m(m′(α,x),m′(s x,α)) = u(v(α,x),u(x,α)).

By interchange and s α = α, Q(x) = s Q(x). The rightmost expression computes Q using x alone. Applied to c(π₁ w,π₂ w), with the two Church selectors π₁,π₂, it is a closed operation of the arbitrary closed input w. Its range has at most two elements. The [β range theorem](../sources/README.md) makes it constant. Since Q(α) = α, we have Q(x) = α on S. [Lean](../formal/FrontierResearch/Arity/Partner.lean#L12) instead uses a single protected sample to compare with each constant label and deduce that one comparison holds everywhere.

A second identity uses the full coordinate rules. In

    m(m′(z,x),z) = m(m′(z,m(Q(x),α)),z)

both sides select x on A outside B and z everywhere else. Indeed Q(x) itself selects x on that region. Substituting Q(x) = α shows that the left side is independent of x. Taking x = z shows it is z. Finally set z = s x. The result reads

    u(v(x,x),x) = s x.

This proves the [explicit partner implication](../formal/FrontierResearch/Arity/Partner.lean#L80). It requires no general identity m = m′.

Start now with one leaf. If this partner formula fails, one of the two ways of combining independent copies must add an essential input at each step. Induction gives the [depth bound](../formal/FrontierResearch/Arity/Main.lean#L55), with at least d+1 essential leaves among 2ᵈ leaves. The operations can depend on d. No effective test for essentiality is used.

## 3. Obtaining exactly n essential inputs

The rest is ordinary mathematics. Assume there is **no partner**. For each n ≥ 2 take a tree of depth n−1 from §2. Build it from the root by expanding one leaf at a time, always using fresh distinct positions. An expansion replaces a single argument by f(x,y). Its diagonal recovers every old input. Thus all other formerly essential positions persist, all other inessential ones stay inessential, and the old position contributes either zero new essential positions if unused, or one or two if used. The total increases by at most one at each expansion.

Stop on first reaching exactly n. Keep just the n essential inputs. Set any other leaves to copies of the first input. This cannot change an output or the witnesses for essentiality, since **only globally inessential leaves** were reset. This gives an idempotent H on n essential variables. Choosing any n leaves from a larger essential set would not justify this step.

For n = 3 we can take a tree with one binary child and one leaf at the root. In the depth-two tree with at least three essential inputs, at least one sibling pair has both leaves essential. Replace the other sibling pair by one leaf. Its range is still S by idempotence, so both witnesses on the first pair survive. The inner operation still ranges over S. The new singleton is essential since the root operation has two essential inputs. Indeed a missing input for m or m′ would make it a projection by idempotence, and u(x,x) or v(x,x) would then be a partner.

For any of these H there is a sign pattern ε on the n inputs such that, from a **single label x**, a closed term can compute H on that signed diagonal and another can compute its reverse. Construct the two unary expressions from the leaves upwards. For m use u and v on the positive left input and the negative right input, in that order. For m′ use v and u on the negative left input and the positive right input. Each internal child already supplies both signs by induction. At a direct leaf supply the term x in the required slot. If that slot asks for a negative input, assign the underlying label s x so that its negative is x. If positive, assign x. No program computing s x at that leaf is needed. Each essential variable occurs at a single leaf before the inessential leaves are reset. At the unused leaves set the signs however needed, since their values cannot matter. This proves the assertion about the n-variable function even when its written expression reuses the first variable.

Consequently the value on ε cannot be identically x or identically s x. Either gives a partner. The same exclusions hold on the complementary pattern, by substituting s x for x in any such identity. This substitution is a mathematical argument on S, with no claimed computation of s.

## 4. Orders and signs on the same inputs

**Claim.** For each n ≥ 2 the H of §3 gives at least 2n functions by permuting inputs and independently reversing some of them, even when we identify a function with its output reversal. In the case n = 2 we can use m. For n = 3 use the special tree.

For n = 2 the [eight-cell comparison](../research/approaches/A096.md#counting-the-entire-square-of-labels-and-partners) gives at least four functions. Indeed replacing the second input of m by its reverse just permutes the eight tests of u. Here is a proof for larger n.

Represent signs by vectors over the two-element field. Adding the all-ones vector 1 complements the pattern. For any k write Xᵏ for the list X with signs k applied. Let K be the space of pure sign changes with

    H(Xᵏ) = s^χ(k) H(X)    for all X,     χ(k) ∈ {0,1}.

The required output sign is unique since H takes a proper value. Composition shows K is a subspace and χ is linear. Neither ε nor ε+1 lies in K, by §3.

Let P be the permutations that, with some choice of input signs, preserve H up to output reversal. These form a subgroup of the permutation group Sₙ. Conjugating a pure sign change by any such signed permutation just permutes its coordinates, so P preserves K and χ. Each permutation in P has exactly |K| possible lifts. The number of different functions up to reversal is therefore

    N = (2ⁿ / |K|) [Sₙ : P] = |B| [Sₙ : P],     B = K⊥,

by counting cosets of the stabilizer. Here B consists of the bit vectors with dot product zero against K, and [Sₙ : P] counts cosets of P. This B is unrelated to the coordinate sets in §2.

### Four or more inputs

* Suppose B contains a vector of weight j with 2 ≤ j ≤ n−2. Here weight means the number of 1s. Its orbit under all permutations has size binom(n,j). It is covered by [Sₙ : P] translates of its P-orbit in B. This smaller orbit omits zero, hence N > binom(n,j). For n ≥ 5 the latter is at least 2n. For n = 4, N > 6 and is even since |B| is a power of two greater than one.
* Otherwise, if B contains a nonconstant vector, each such vector has a unique exceptional position, of weight one or of complementary weight. All must use the same position. Adding vectors with different exceptional positions would give weight 2 or n−2. Thus P fixes this position, [Sₙ : P] ≥ n and |B| ≥ 2.
* Otherwise B consists of 0 and 1, since K is proper. Thus K consists of the even patterns. The exclusions of ε and its complement force n even. Now 1 belongs to K and χ(1) = 1 because H(s x,…,s x) = s x ≠ x = H(x,…,x) at a proper label. Extend χ to a linear functional on all bit vectors by extending a basis. Write it as dot product with b. All representing vectors form b+B, a complementary pair of odd weight vectors. A permutation in P preserves K and χ and preserves the dot product if applied to both vectors. It therefore takes a representing vector to another one. If one has weight one or n−1 then P fixes its exceptional position. Otherwise n ≥ 6 and the orbit argument in the first case gives N ≥ binom(n,2) ≥ 2n, using b+B in place of B.

This proves N ≥ 2n for n ≥ 4.

### Three inputs

If N < 6, then |B| is 2 or 4. For |B| = 2 its nonzero vector cannot be 1 since one of ε,ε+1 is even. Its exceptional position is preserved, giving N ≥ 6. For |B| = 4 we must have P = S₃. The two-element K then consists of 0 and 1. Hence H reverses on simultaneous reversal of all inputs.

Give the two sibling leaves the same input. The resulting root operation also reverses on simultaneous reversal, so m = m′ by the definition of the conjugate. Rename the siblings if necessary and write

    H(x,y,z) = r(r(x,y),z),

where r is m or m with its arguments exchanged. If r is the exchange, the singleton was originally on the left. In both cases we can compute r(t,s x) and its reverse from t,x. For m use u(t,x),v(t,x). For the exchange use v(x,t),u(x,t) by m = m′. We can also compute r(s x,x) and its reverse from x.

Consider either transposition involving z. Choose a lift preserving H up to reversal, and complement all input signs if needed to make the fixed position positive. Squaring gives a pure flip in K, zero at the fixed position. Hence it is zero everywhere, so the two exchanged positions carry matching signs.

If both signs are negative, apply the lift to the all-x list. We obtain s x at the two exchanged positions. The resulting H must then be identically x or identically s x. Yet from x we can compute its value and reverse, first on the oppositely signed siblings, then at the root with final input s x. This is a partner, a contradiction. Thus both transpositions lift with no sign changes. Their output sign must also be positive, by the proper diagonal. They generate all permutations, making H symmetric.

It follows that r(r(a,b),a) = r(a,b) by permuting the second and third arguments. If r(a,−) = r(b,−), then r(a,b) = b and r(b,a) = a. The last identity now forces a = b. So equality of rows implies equality of their indices. Swapping the sibling leaves in H gives equal rows for r(a,b) and r(b,a). Hence r, and therefore m, is commutative. But then

    s(m(x,s x)) = m(s x,x) = m(x,s x).

Thus u(x,x) always lies in {α,τ} on genuine labels. It takes both values at the two anchors. Composing with the raw-pair map as in §2 contradicts the finite-range property. This rules out N < 6.

## 5. From identities to actual cycles

Take the [A083 sequence](zero-return.md#3-one-sequence-chosen-before-the-maps) of closed terms wᵢ. Put pᵢ = (π₁ wᵢ,π₂ wᵢ) and xᵢ = c(pᵢ). The sequence w is fixed before choosing any maps. For fixed C,G,U,V and fixed k, use the following finite comparisons on k distinct indices.

* Include each source label and u(xᵢ,xᵢ).
* For each n from 2 to k, on each n-element subset of the inputs use the terms from §4 with all orders and all sign choices.
* Include the reverse of every observation. Test all pairwise equalities, including each observation against its own reverse.

By §1 these are genuine closed-term tests on the w inputs, including the reversals. Each equality is computably enumerable and β-invariant. The tuple result gives one cutoff beyond which any equality on distinct indices holds for **all** assignments. Arbitrary assignments of genuine labels are possible by giving Church pairs as the w inputs. Thus equality of two observed cycles requires universal agreement in one orientation. A pointwise choice of orientation was never presumed uniform. The two orientations are separate tests.

All signed permutations of H are onto S and so cannot be universally symmetric. Two distinct supports cannot coincide up to reversal, since a variable occurring on only one side is essential there. Section 4 separates at least 2n cycles on each support of size n ≥ 2. At a singleton we have the original source and the extra equal-entry cycle. The latter depends on its variable since it takes the two anchor values. It cannot be symmetric everywhere by finite range, and it cannot be universally equal to the input or its reverse since u,v would give a partner.

Counting the sources as well gives

    2k + ∑_{n=2}^k 2n binom(k,n) = k 2ᵏ.

Indeed a nonempty subset with one marked member is counted by choosing that member and then any subset of the others. Subtract the k sources. All these cycles use the same correction, with no need for a new classifier at each depth. The argument does not require a single cutoff for all k, or a computable list of retained wᵢ.

**Example.** For three sufficiently late sources, the three equal entries add three cycles. Each of the three pairs adds at least four, and the triple adds at least six. Thus there are at least 21 further cycles after two levels. With one source a single level gives one further cycle. With two it gives at least six.

## 6. What the hypotheses do

The [two small controls](../formal/FrontierResearch/Arity/Controls.lean) use bit pairs, with s exchanging entries. If m selects the entire first argument then the partner formula succeeds. If m((a,b),(c,d)) = (a,d) then m′ selects the other two coordinates. Both are induced by coordinate choices on H(X,Y) = (first entry of X, second entry of Y). With α = (0,0), the test Q((a,b)) equals (a,a). Exactly two labels are symmetric but Q is nonconstant. This explains why we use an actual closed-term test and the range property. The abstract product does not supply the required λ-operation.

[Review and objections](../reviews/A097.md) · [Research record](../research/approaches/A097.md). We have no contradiction between many proper cycles and a finite set of fixed classes. A correction with a partner already falls under the single-label condition in [A096](mixed-grid.md#one-label-and-a-change-of-classifier).
