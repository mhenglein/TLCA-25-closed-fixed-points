# What independently changing every remaining call can achieve

15 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7718647898) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7718859630) · [Review](../reviews/fixed-input-tests.md)

**Ordinary result.** For every closed F there is an operator H whose periodic classes project bijectively onto those of F, with all return times preserved. For H take any finite collision of the [Route C phase clocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0b4a3504251cfa4216943f9b3fa3140135a239/notes/route-c-clocks.md#what-open-powers-must-retain). In any common reduct, let each remaining marked occurrence have its own arbitrary closed input, even if it is a copy of another occurrence. Give the occurrences sufficiently many further H applications as defined below.

**One occurrence per clock suffices to determine every fixed answer.** Select them before seeing the inputs. If the result is fixed, every selected input was already fixed. In particular an expression built this way cannot be the first step to distinguish two fixed outputs on a difficult input. The [original count](../research/problem.md) remains open.

## The classification test

All equalities mean finite β-conversion. Write S for the closed fixed classes of H. A finite exhaustive list gives a partial computable classification total on the promise of membership in S. Search for conversion to the representatives in parallel. This uses the entire promised domain. To contradict such a classification separating A,B in S, it suffices that for every closed Z some closed context G has G Z in S and has both A and B in its range.

Indeed give a waiting term Z its own code. Search for G and arguments giving the two endpoints, with finite proofs including fixedness of G Z. Run the classification on G Z. Return the argument giving an endpoint with a different label. This would identify that endpoint with G Z. Under actual finite exhaustion it even suffices that G Z and G W be different fixed classes for some W, with both classes allowed to vary with Z. Use the finite table in [A073](../research/approaches/A073.md) or [A112](joint-transversals.md#1-from-rows-to-individual-inputs).

We test a proposal for producing G. Insert its input into different parts of a common reduct in different ways and use fixedness **only for the final output**. Earlier [two-group comparisons](axes.md#every-history-of-the-lift-has-finite-image-depth-off-the-axes) start with a fixed value for each group. Here all copies may disagree and none of the inputs is promised fixed.

## The operation

Use the [literal lift](axes.md#the-lift-and-its-actual-paths) of F. Write L for first projection and ⟨ , ⟩ for a Church pair. With the classifier K of [that construction](axes.md#one-classifier-suffices) use the literal syntax

    D = λh t.⟨F(L t), K ⟨h h,t⟩⟩       H = D D       A(t) = ⟨H,t⟩.

Thus H t reduces to a pair with second coordinate K A(t). Equality of K A(t) and K A(u) implies t = u or periodicity of both inputs under H with equal first projections. In the latter case their H-images agree and a common period gives t = u. Hence K A(−) and H are injective on all closed classes. Projection is a bijection on periodic classes and commutes with the actions. For surjectivity lift an F-periodic point x of period d by taking a fixed point of the second coordinate of Hᵈ ⟨x,−⟩. For injectivity use the same periodicity argument.

Fix a common closed normal tag N. For clarity, the clocks used here are the second construction in the linked Route C note. In Hⁱ replace applications M T by i M′ T′ recursively with i fresh. Write I = λu.u and use n copies of I before V.

    V = λa i.i (λz.i Hⁱ (a a)) N       Q = λq i₁ … iₙ v j r.I
    J = λa.a Q I … I V a I             Pₙ = J J
    E(x) = (λi.i (λz.i Hⁱ x) N) I.

From Pₙ the first 2n+8 steps have unique redexes and lead to E(Pₙ). Before that endpoint the successive terms are the phases. They are closed applications and each contains J as a subterm. The arithmetic comes from two initial steps, n+4 to consume Q's arguments, n+1 to expose V J I, and one to enter V. Restoring the guarded applications gives E(x) →* H x without inspecting x. Hence Pₙ is fixed. Phases from distinct indices cannot nest or coincide. Each contains its own J but no other J, by inspection of the normal pieces J,V,I and the towers ending in I. The common tag matters here.

Take distinct indices, at least two, with any paths from their clocks to the same term R. Write P for the common class. Follow each clock's own phases through its path, copying and erasing as in Route C. At the last step of a phase cycle mark just the new Pₙ in E(Pₙ). Call this an unfolding. Each mark has a generation d starting at zero and increasing by one at an unfolding. The resulting marked sites across all paths are disjoint. Their colors are the originating clock indices.

At each marked site s of generation dₛ substitute

    H^(bₛ−dₛ) uₛ

with uₛ arbitrary closed. Each bₛ is an independent integer. Denote the result by T. For a common b and input u on one color, leaving the others in P, T = Hᵇ u. This follows by replay with each phase of generation d interpreted as H^(b−d) u. Here b must cover every generation on the path, including those later erased.

## The selection theorem

There is a finite bound b₀ and a selection of one site per color in R such that for **all** bₛ ≥ b₀ and all closed uₛ, if T is fixed then

* every selected uₛ is fixed,
* at most one selected uₛ differs from P,
* T equals that one if present, and equals P otherwise.

In fact let m bound the generations on the original paths, including erased phases. If T merely belongs to the image of H^(m+1), at most one selected input differs from P. If it is uₛ then T = H^bₛ uₛ, and if there is none T = P. Thus two selected inputs different from P exclude this whole image, even if neither input is fixed.

The fixedness conditions are necessary. Changes elsewhere may spoil fixedness. If each color uses just one input and one common b, the conditions on the inputs also suffice by the one-color calculation. In particular simultaneous changes to the **same** other fixed class still give a nonfixed result. As H is injective, iterating H cannot make a nonfixed result fixed.

### Choosing the sites

Here are details of the extension of [the bracket argument](axes.md#1-remembering-a-whole-recursive-call). For each color separately use a constant for each phase and generation. The last phase of generation d steps to E([p]₍d+1₎) with p the initial phase constant of the next generation. Brackets erase to their contents and can be peeled only when used as operator of an application. Reduction inside them is allowed. Every path lifts because phases are non-lambdas with a unique redex. Decorated paths are confluent by the same parallel diamond. The constant expansion case now either advances to the next phase or produces the displayed expression with a bracket. Neither case overlaps a β or peel step at that root. Parallel substitution is unchanged because the expansions are closed.

Take m at least the maximum generation ever created on any of the given paths. Force the following finite path separately on each side. Expose H applied to the bracketed next call, form the literal pair and reduce the right component to the literal classifier abstraction with its input protected by the bound head. Descend inside the second component of A at that slot. Repeat until there is a bracket of generation m+1. Use decorated confluence on one side at a time, continuing from R, lifting the same ordinary suffix on every other side. Earlier requirements persist under further reduction. This gives a single finite suffix. Take b₀ at least m+1 and at least every generation ever used on all these paths, including both sides of every join.

By [disjointness after the join](axes.md#2-two-paths-at-the-same-ordinary-term), phase constants and brackets later than m are protected from overlap with those of every other color. This argument applies pairwise. A surviving protected subterm is closed. Substitution outside it can copy it, erase it or leave it alone. A new late bracket is created inside one such region. Peeling removes protection only at the peeled bracket.

At the common endpoint follow each path down the right components. The [slot lemma](axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct) tracks the distinguished payload inside the classifier independently of other computation. That payload is a pair A(call) with the bracketed call in second position. A bound variable guards the pair so that its components can reduce but the bracket on the call cannot be peeled there. The same holds at every level. Paths agreeing up to a pair either proceed to the same slot and the same child address or go to disjoint slots. This gives a finite tree of right components. At level m+1 each leaf carries just one color by late disjointness.

Every such final bracket was born **after R**. Trace its creation back to a phase site of that color in R. A copied region has a unique ancestor, and no external substitution can insert another origin into the closed contents of this bracket. Choose that ancestor site for the color. This makes one choice per color, independently of all inputs.

### Reading the actual changes

After R attach the original site to each copied phase and its descendants. Interpret any of them at generation d by H^(bₛ−d) uₛ with that site's data. This interpretation respects every step up to β with all colors changed together. In an expansion the last step uses E(x) = H x. An exterior β-step commutes with substitution of the closed fillings. A phase cannot supply its lambda. Erasure of brackets respects peeling. Thus the changed root still represents T. Inside each final bracket the changed value is H^(bₛ−m−1) uₛ, by replay from its birth with its single origin s. This calculation uses a finite continuation chosen before the inputs. It never subtracts a delay from a comparison while trying to restore a reduced input, the [invalid estimate of A151](regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison).

At an internal node the unchanged value is P and its right component comes from K A(P). Within that right component all changes lie in the selected children. Other occurrences of phases without inherited marks are untouched. Write Zⱼ for the changed child values at the **distinct** slots. Each modified payload is A(Zⱼ) up to β. Use the [stage weight](axes.md#reading-the-changed-right-component) which assigns 0 to M if K M = K A(P), and 1 otherwise. The old total is zero and every selected slot had weight zero. By the slot lemma the new weight is exactly the number of Zⱼ different from P. This calculation does not inspect the left component.

Suppose the changed node equals H Y. Its right component must be K A(Y), of weight 0 if Y = P and 1 otherwise. In the former case all children are P. In the latter case just one child differs. Restore the other slots by conversion. Replaying the distinguished single-payload path for that child shows that the right component is K A(Zⱼ). Injectivity forces Zⱼ = Y. Start with T = H^(m+1) W and repeat, using H P = P. If W = P all leaves are P, so every selected input is P by injectivity. Otherwise exactly one leaf, say s, has value W. The expression for its value gives T = H^bₛ uₛ. All other selected inputs equal P. If T is fixed, use W = T and cancel by injectivity to get uₛ = T. This proves both assertions.

## Consequence for the promised classification

Start with any collection of unary expressions (the leaves). Close it under H, under arbitrary operations T above with sufficient padding, and under identifying or repeating variables. Allow different joins, powers and centers throughout. If an expression takes two inputs Z,W to **different fixed classes**, some leaf already takes Z,W to different fixed classes. At a T node both evaluations make all its selected children fixed. If those children agree between evaluations, the two answers agree by the theorem. Descend at a disagreement. At an H node cancel by injectivity. This works for arbitrary finite compositions.

For example with only the identity and arbitrary constants as leaves, **no** such expression witnesses the classification test at Ω. No H-fixed point can be Ω since every H-image reaches a pair and Ω only reduces to itself. More generally, adding the operations cannot remove a single bad Z for the original leaves in the variable-pair version of the test. The statement does not require a finite count. If any finite count above one occurs, some representation with exactly that count has this limitation for all these collisions. With finite count there are collisions of arbitrarily many clocks by pigeonhole.

**Boundary.** The theorem does not cover an arbitrary λ-context. In particular after projecting a mixed pair onto its first coordinate one can lose every constraint imposed by its second coordinate. Neither an arbitrary short cut nor changing just a part of a phase is justified by this proof. Earlier work already rules out using the two axis equations alone. Here even the individual sites in actual finite histories have been made independent. The next question is whether access to the input through an arbitrary observer, including one applying it as an operator, can force the classification test in the equal weak-head case.
