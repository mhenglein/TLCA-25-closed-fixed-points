# Pointwise settlement with only finitely many agreements

14 December 2026 · [A135](../research/approaches/A135.md) · [Initial scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7707674432) · [Revised route](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7707974464) · [Review](../reviews/A135.md)

## 1. Two different existence questions

Use β on all closed terms, including terms with no normal form. Fix an exact [C016](../research/claims/C016.md) classifier C with n transpositions. Write D for the range of P, consisting of the data Z(a,b) = T(c(a,b),c(b,a)). L reverses slots, F(Q) x = L (Q x). Use [A118](finite-interpolation.md#1-result) terminology. A run qᵢ eventually passes the following three tests for each closed t at **x = t qᵢ**.

    qᵢ x ∈ D,        qᵢ (P x) = P x,        qᵢ (L (qᵢ x)) = L (qᵢ x).

A run **settles** if at every ordinary closed x the terms qᵢ x eventually have one β-class. Replacing qᵢ with F(qᵢ) in this settlement condition is equivalent by the first test on constant templates and the involution on D. A representative is one closed H with H x = F(qᵢ) x arbitrarily late for each closed x.

[A122](ordinary-limits.md#5-prescribing-a-binary-sequence) already shows that if a settled run exists then some settled run has no representative. We strengthen this to a bound on agreement even on arbitrary subsets. It is possible to prescribe the bound directly from a program number.

**Theorem.** Number closed programs h₀,h₁,… as below and put E x = λa b c.c x. If any settled run exists then one exists with all the following properties.

* For each i there are at most i distinct classes E x with hᵢ (E x) = F(qⱼ) (E x) arbitrarily late in j. More precisely each such E x has a name of index strictly below i. Thus no representative exists. The copy E is fixed independently of C and q.
* The run stabilizes the searchable predicates on the written maps. The fixed classes of expressions t qⱼ modulo eventual β are exactly the n+1 distinct constant classes of A118.
* If there is a retraction onto D we can have every qⱼ a retraction. Then each F(qⱼ) separately has exactly n+1 fixed classes on all ordinary closed terms. The same retraction repeated at every stage gives a **different** run which has a representative.

See [Limit.make, criterion and retracts](../formal/FrontierResearch/InterpolationKernel/Limit.lean). The first two properties together with settlement are thus equivalent to the existence of a settled run. In fact the finite agreement bound alone can be imposed before thinning even starting from an unsettled run, retaining the self-tests. A118 identifies existence of any run with finite coverage.

At n = 1 the two classes in the second assertion are Z(I,I) and Z(I,δ), with δ = λx.x x. Slot recovery and exactness separate diagonal from transposition. The assertion counts expressions, and the last assertion requires the extra premise specified there. We have no exact C with n ≥ 1 for which we know even finite coverage. **Existence of some representable run** remains equivalent to a closed retraction by [A118 recovery](../formal/FrontierResearch/FiniteInterpolation/Main.lean). The [original problem](../research/problem.md) remains open.

Section 5 gives an unconditional version for a different image. Section 6 strengthens the ordinary result to partial algorithms and slow changes.

## 2. A row protected by the least name

Use the [closed enumeration](../formal/FrontierResearch/ZeroReturn/Sequence.lean) hᵢ = prog i, covering terms up to β. Let μ(X) be the least k with hₖ = X. We will never have to compute μ. Let s range over finite lists of rows. Concretely use binary trees with leaf z, reading successive pairs down the right spine as a list and the left entries as its rows. The same convention gives cells within a row. Use the closed literal ⌜s⌝ of such a tree. Conversion of literals implies identical trees by case inspection and projection.

Use a [C021](../research/claims/C021.md) classifier J with just the links

    ⟨hₖ,⌜s⌝⟩  —  ⟨hₖ,⌜s ++ t⌝⟩             for length(s) = k+1 and arbitrary t.

[Print.build](../formal/FrontierResearch/InterpolationKernel/Print.lean) supplies the actual closed enumerators. At a tree d take its left child as s, rebuilding it from its two children to ensure a nonempty list even when the left child is z. Take the right child as t and compute k as the length of the tail of s. This prints every required link. Put

    J(X,s) = J ⟨X,⌜s⌝⟩.

For k = μ(X), equality J(X,s) = J(X,t) implies identical k-th rows, numbered from zero with missing rows read as z. Indeed the predicate on raw inputs of being equal to a displayed pair with first entry X and the specified row is β-invariant. Each printed link meeting that predicate uses a name j ≥ k, so it retains the row. Apply list reflection. Conversely at X one can append any tail to a list of length k+1 using the link for that least name. This argument concerns all finite chains, with no shape assumption on intermediate terms. See [Read.rowEq](../formal/FrontierResearch/InterpolationKernel/Read.lean).

For a Boolean matrix M write G(M,k) for rows 0 through k, row r holding cells 0 through r. True is z and false is the pair of two leaves. In an arbitrary tree a cell reads true exactly at z. If matrices Mⱼ converge cell by cell to M, then

    J(X,G(Mⱼ,j)) = J(X,G(M,k))     eventually, for k = μ(X).

Only the finitely many cells through row k matter, by the append property. See [Matrix.stabilizes](../formal/FrontierResearch/InterpolationKernel/Matrix.lean).

## 3. The diagonal

Let d be a computable operation on closed syntax preserving and reflecting β. No closed inverse is needed. For k,i let S(k,i) mean that for some finite tree s with cell (k,i) true,

    hᵢ hₖ = d(J(hₖ,s)).

This is a positive search. At stage j set Mⱼ(k,i) to false exactly if one of the first j+1 candidate certificates works, each candidate supplying both a tree and a conversion history. Hence Mⱼ converges to M with M(k,i) true exactly if S(k,i) fails. The finite term fⱼ = λX.J(X,G(Mⱼ,j)) uses just a literal list. There is no need to decide any limiting bit in this construction.

For **every** X, k = μ(X) and i ≤ k,

    hᵢ X ≠ d(J(X,G(M,k))).                                                 (1)

Suppose equality held. If S(k,i) is false then the k,i cell is true and the assumed equality at X = hₖ certifies S(k,i). If S(k,i) holds then take any witnessing tree. By reflection through d and §2 its k-th row agrees with row k of G(M,k). But the witnessing cell is true and the matrix cell is false. This proves (1). See [Diagonal.rejects](../formal/FrontierResearch/InterpolationKernel/Diagonal.lean). The Lean implication works for an arbitrary β-preserving and reflecting d. Computability is used for the ordinary claim about the stage sequence.

## 4. Transferring the bound to the actual tests

Take d(u) = Z(I,u). Recovery of the first slot suffices to reflect β. In the raw relation on (I,u),(I,v) the diagonal case forces u = I = v. The special block case forces u and v to be the same partner of I, since each other witness is distinct from I. The ordinary case gives u = v directly.

Put K = λx y.x and use the [maps](../formal/FrontierResearch/InterpolationKernel/Gate.lean)

    Wⱼ y = y (λw.K) y (λs.Z(fⱼ y,I)).

Every Wⱼ fixes every slot by one unfolding. On E x the result is Z(fⱼ (E x),I). The copy is injective by applying three identities. Every Wⱼ y settles as j varies, by §2 and congruence, even for y with no head normal form. It matters that fⱼ is applied to the entire y, outside the scope of any use of s.

Given an old run r take Qⱼ = rₐ₍ⱼ₎ ∘ Wⱼ. To choose a(j), fix j and a template t. Test the old run at both

    r ↦ t (r ∘ Wⱼ),                 r ↦ Wⱼ (t (r ∘ Wⱼ)).

Writing y = t (r ∘ Wⱼ), the first test supplies fixation of P y by r. The second supplies the range condition at Wⱼ y and fixation of L (r (Wⱼ y)) by r. Both points to be fixed are data, so Wⱼ also fixes them. This gives exactly the three tests for r ∘ Wⱼ at y. Take a(j) ≥ j far enough for all t among the first j+1 programs. This makes Q a run, including templates depending on Qⱼ itself. If r is computable, one may instead search for a successful index ≥ j for those finitely many positive conditions. The [Lean schedule](../formal/FrontierResearch/InterpolationKernel/Compose.lean) uses choice.

If r settles, so does Q, by first waiting for Wⱼ y to settle to some Y, then for rᵢ Y to settle. Even without that hypothesis the old run eventually fixes each ordinary datum by a constant test. Thus at X = E x, k = μ(X),

    F(Qⱼ) X = Z(I,J(X,G(M,k)))     eventually.

By (1) arbitrarily late agreement with hᵢ at X implies k < i. Distinct classes require distinct least names. The terms E x range over infinitely many classes. See [Bounds](../formal/FrontierResearch/InterpolationKernel/Bounds.lean).

Finally thin by [A118](../formal/FrontierResearch/FiniteInterpolation/Thin.lean), retaining the bound and all eventual assertions. Ordinary countable thinning can stabilize all c.e. predicates. Lean stabilizes the internal searchable predicates sufficient for the count. We claim no computable thinning. Precomposition by Wⱼ preserves actual retractions when available. This proves §1.

## 5. Unconditional control for any closed operator

Let d(x) = ⟨I,x⟩ and repeat §§2–3 for this d. For any closed H put

    Bⱼ y = d(y (λa b.K) (H (π₂ y)) (λs.fⱼ y)).

On d(x) the result is d(H x). All values lie in the range of d. Hence **all** fixed classes of Bⱼ are d(x) for fixed classes x of H, with no identifications by projection. On E x the result is d(fⱼ (E x)). Settlement at every y follows by congruence and the same bound on agreement by (1). This is a computable sequence for each fixed H.

Taking H = I gives genuine retractions onto a common image. Taking H = λx.u gives a common unique fixed class d(u), with Bⱼ (Bⱼ x) = d(u) everywhere. The finite agreement obstruction therefore persists under either additional requirement. See [Plain.control, returns and single](../formal/FrontierResearch/InterpolationKernel/Plain.lean). The image here already admits a closed retraction. This example does not separate finite coverage from existence of a retraction.

## 6. Partial algorithms and a change bound

Here are two ordinary refinements. For the first, enumerate all c.e. graphs Γᵢ of pairs of closed terms. Use **two** cells at each position (k,i), i ≤ k. Keep the original search for the first cell. For the second, search for (x,y) in Γᵢ with x = hₖ and y = d(J(hₖ,s)) for some tree s having that second cell true. Again set a bit to false upon success. Each search includes the necessary conversion certificates. Nothing about the graph needs to be decided in advance.

Suppose the graph is single-valued modulo β, meaning that equal input classes in it always have equal output classes. If at X of least index k ≥ i it contains a correct prediction of d(J(X,G(M,k))), the no-hit case gives a hit. In the hit case single-valuedness identifies the two predicted outputs, giving the contradiction in §3 for the second cell. Thus even a partial graph of this kind has at most i input classes of agreement with the limit on the E copy. In particular on any computable sequence of pairwise inequivalent E inputs a partial algorithm predicting from the sequence number succeeds at only finitely many positions. Its graph after inserting those inputs is of the required kind, even if its incorrect answers are arbitrary. We make no such assertion for a graph giving several answers on one input class.

For the computable sequences of §5 and those obtained from a fixed retraction in §4, there is an explicit change bound at y of least index k. Before stage k there are at most k changes up to and including the transition to stage k. After that, only changes of cells through row k matter. There are (k+1)(k+2) such cells in the two-test version, each changing at most once. Thus

    k + (k+1)(k+2)

bounds the changes of β-class. A strictly increasing thinning preserves the bound. For just closed programs the second summand can be halved. This estimate concerns the displayed constructions. The slower allowance in [A122 §6](ordinary-limits.md#6-an-arbitrarily-slow-unbounded-allowance) has a weaker conclusion about agreement. Giving the same row to many names to try to slow changes here is invalid. A hit at one input could then flip the bit needed at a different input. The proof in §3 needs the two tested values to be at the **same** input.

## 7. The unresolved implication

We also revisited the two ends of the [A123 auxiliary links](finite-without-return.md#6-the-auxiliary-image-and-an-unresolved-kernel). Even separating the sorts and assigning fresh codes to the range witnesses leaves an issue. A direct meeting of two wrapped ends can give a smaller comparison. Removing that meeting can require composing two joins through an arbitrary input of the range test. Two reducts of the same term need not have a common reduct below the old size bound. The [A027 warning](../research/approaches/A027.md) applies. We obtained no exclusion for that auxiliary image. The links without self-reference in §2 avoid this issue by protecting a row directly, but they describe a limit of a chosen sequence.

For exact C, can finite coverage force **some** choice of run with a common finite bound on distinct answers at infinitely many of the A083 zeros? By [A122 §2](ordinary-limits.md#2-uniformly-bounded-answers) this would give an actual retraction among its stages. The diagonal leaves that question open.
