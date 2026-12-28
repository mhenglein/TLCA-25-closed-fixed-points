# A fixed retract inside the closure of a single row

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8148652680) · [Plan](plan.md) · [Finite lists](returns.md) · [Tests](replay.md)

All terms are finite and closed, with equality modulo pure β. Write S(F) for the set of all fixed classes of F. A zero is a term with no abstraction reduct.

## What is available

Use [path retracts §1](../resolution/path-retracts.md#1-statement) with a **finite subset** S of S(F), of size at least two. The path result supplies a pair a,b in S and internal levels for every length n ≥ 2. Fix one internal position on one row. We use only the following consequences, writing Pᵢ for the projection at integer time i.

* All ranges lie on the same internal level. This level is disjoint from S. Closed programs fixing a,b preserve it. Operations of multiple arguments preserve it when they fix a,b on the diagonal.
* F(Pᵢ x) = Pᵢ₊₁ x. For each H fixing at least two members of S one has Pᵢ(H(Pⱼ x)) = Pᵢ x. These equations hold even at a free last argument. Pᵢ distinguishes the specified representatives of S and a disjoint copy of the full closed quotient with a common embedding B.
* If F has a nonrepeating input one can choose the projections to make the raw ranges pairwise disjoint across different times. This is a choice within that construction.

For the generated set in this note allow all Pᵢ x with arbitrary closed x, and close under operations preserving a,b on the diagonal. For S = {a,b} this is the one-label version of [§4](../resolution/path-retracts.md#4-all-programs-on-a-level-together). Several different inputs may occur in the same expression. We will need only a single unary operation.

## No invariant retract on the raw union

Choose disjoint phases as above. F takes each raw value to a different phase. Even a single fixed point there is impossible. A closed idempotent ρ with invariant image would give one. Take an ordinary fixed point x of ρ ∘ F. Then ρ x = x by idempotence, so F x belongs to the range too. Consequently F x = ρ(F x) = x. The argument applies even to a subset of the union and needs no inverse for F. [Lean check](Raw.md) includes all integer phases.

Likewise there is no nonempty invariant subset there with a precomplete numbering admitting a computable action of F on names. A numbering ν from natural numbers is precomplete if each partial computable function on names has a total computable extension up to ν on its domain. For a total computable action f, totalize the partial diagonal d(e) = φₑ(e) to t and take an index e of f ∘ t. Then ν(t(e)) = ν(f(t(e))). This would give a fixed point. The conclusion needs the computable action.

Neither argument shows phase preservation under an arbitrary operation. [Two independent controls](../../reviews/interior28/readback.md) single out that issue. A finite description of the input phases does not supply a time label on the output.

## A genuine example on the generated set

Take J the closed classifier from [ExactFamily](../commands28/ExactFamily.md) for pairs consisting of a program and an argument. Its exact law is

    J(h,x) = J(g,y)  iff  (h,x) = (g,y) or (h x = x and g y = y).

Here pair equality means equality of the two coordinates. This is the single c.e. block of fixed frames, using [C021](../../research/claims/C021.md). Write k = J(I,I). Use ordinary Church pairing with projections L and R, and the installation in [Together](../commands28/Together.md) with constant identity in the first component. It gives one closed F. Define T directly.

    F X = ⟨L X, J(F,X)⟩,             T X = ⟨L X, k⟩.

1. If F X = X then the classifier gives X = ⟨L X,k⟩. Conversely, for any z take an ordinary fixed point w of the closed program w ↦ J(F,⟨z,w⟩). Then ⟨z,w⟩ is fixed by F. Hence w = k by the first direction and projection. Thus S(F) consists of **all and only** the pairs ⟨z,k⟩. They are distinct exactly when their first components are distinct. T has this range and fixes all its members.
2. Equality F X = F Y gives equality of first components and of classifier outputs. The latter gives X = Y directly or both X,Y fixed. In the latter case the first components and the fixed shape give equality too. Every output is a pair, so the zero Ω has no predecessor by confluence. Injectivity cancels a common prefix of an alleged repeat of its orbit and gives a contradiction.
3. Choose S = {⟨I,k⟩,⟨Ω,k⟩}. These are distinct because I and Ω are. T fixes S. Take the projections above, with disjoint raw phases. At **every** chosen row, position and time the closed program U = T ∘ Pᵢ takes values in the generated set. Its range is pointwise F-fixed. It is an idempotent because Pᵢ T Pᵢ = Pᵢ under composition. Applying Pᵢ back to U(B x) recovers Pᵢ(B x), so U embeds all closed classes on the tagged inputs. All these outputs are outside **every** raw phase of this row.
4. The range is precomplete with the numbering u ↦ [U tᵤ] for a standard effective enumeration of closed expressions. The closed β numbering is precomplete by the waiting-term construction. For a partial algorithm returning an input index, totalize the input term modulo β and then use that index under U. This yields the required totalizer. F has a computable action there, namely identity.

[Lean](Example.md) checks the operator, all fixed classes, injectivity, the nonrepeating input, and the application of the readback equation as a hypothesis. The path construction and the precompleteness argument above are ordinary arguments. The inference from reading back to separation uses the supplied injection on tags, with no global cancellation of Pᵢ.

This answers the existence question for a genuine λ example, even with an injective F and a nonrepeating start. It uses two selected anchors while the full fixed set is infinite. If S instead exhausts S(F), the level condition alone precludes an invariant retract. The open problem is to **derive** such a retract or an effective fixed-point property for arbitrary F with two fixed points. See [return restrictions](returns.md) for one precise obstruction to doing that with a finite collection of operations.
