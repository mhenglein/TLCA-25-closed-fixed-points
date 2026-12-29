# When one observed value forces the entire operator

28 December 2026 · [Plan](bare-plan.md) · [Lean](Spine7.md) · [Independent checks](../../reviews/interior28/bare.md) · [Replay](bare-replay.md)

All equations use pure β. A zero is a closed term with no abstraction reduct. A display of a closed term is a reduct that is an abstraction or a permanent application Z v with Z a zero. Root-active means there is no display. For fixed distinct closed a,b write M for the operators fixing both, with [names](names.md) giving the syntax and both proofs.

## 1. One bare observation

The [permanent wait](../resolution/common-retraction.md#2-a-strict-reading-at-a-wait) T avoids a prescribed finite set of at least two distinct classes. In particular every T v is outside that set. We need two properties of this T.

* T is a zero.
* Every reduct of T has a further reduct with no literal closed subterm of the form U V for U a zero. Include the whole term and positions under binders. Call such a further reduct clean.

The waiting stages have this property. In the [finite syntax](../../formal/FrontierResearch/OpenLabels/Wait.lean) each stage has two outer applications, with operators the driver and its self-application. Both can supply an abstraction. Every application below them sits in a normal part. A closed zero cannot be normal. Cofinality gives the desired stage. See `stage` and `atWait` in the Lean check, where the continuing computation and its stage conditions are explicit. The older wait proof supplies avoidance by using the identity and a constant observer at different anchors. Avoidance does not follow from cleanliness.

**Theorem.** For any zero T with the two properties, let H fix one a outside the image of T. For all closed u,v,

    H (T u) = T v     implies     H = I and u = v.

H = I is equality of operators. One observation suffices even if u contains many more copies of the entire wait, and even for u with no finite observation. If a and b are among the anchors used to construct the wait, it applies to every H in M.

**More generally**, let X = Z u₁ … uᵢ with Z a zero, i > 0. No condition on the operands. Suppose

    H X = T v₁ … vⱼ,                  0 ≤ j ≤ i.

Then either i = j and H = I, or at a fresh name x there is a reduction

    H x →* T′ r₁ … rⱼ,                T →* T′.

The r's may contain x. This second case places the entire image of H in the j-argument image of T, by the very same open terms at all inputs. For j = 0 it gives a constant. For j = 1 it contradicts preservation of a outside the image. When H = I, joining the operands of the permanent applications T u and T v proves u = v.

**Proof.** From a common reduct of the two sides, split off the j arguments on the right. Every one of these applications is permanent because T is a zero. Advance its remaining head to a clean stage, leaving the arguments alone. On the other side mark the whole X in H X. The [fill projection](../../formal/FrontierResearch/OpenLabels/Fill.lean) gives an open reduct of H x that reads as this endpoint, with distinct occurrences of x replaced independently by reducts of X. A mark supplies no binder, so a substitution never contracts across its boundary. Copies and erasures outside a mark are allowed.

Every reduct of X has at least i permanent applications on the left spine. A prefix of the displayed right side ending after k operands has at most k such applications. Peel the prefix inductively, using cleanliness at the base. It follows that before reaching the clean head a whole prefix can be a mark only for i = j = k. In that case the projected open reduct is x. A mark strictly inside the clean head is impossible too, since every reduct of X has a closed applied zero at its root. Therefore either H x reduces to x or the entire head is unmarked. In the latter case the open reduction already displays the required T′. This is `readSpine` and `oneRead`. A reduction to x implies H = I by substituting Ω and I, then applying the [two-point identity proof](names.md#2-a-closed-parametrization-fails-even-with-one-anchor). No η-conversion is used.

The inequality matters. With T = Ω and H = λx.x I one has H (T u) = T u I and H is not I. A nonidentity H may also have an entire image in T's image. Take H = λx.T x. Strengthening the conclusion to unconditional identity would fail.

## 2. Two maps in succession

Let Ω = (λx.x x)(λx.x x). Suppose G has **one zero output**, with no condition on that input. If

    H (G Ω) = Ω,          H (G I) = I,

then H = G = I. Indeed G sends every zero to a zero. An abstraction reached at a zero input would project to an abstraction reached at the free input and hence also at the known zero output. This proves `zerosMap`. Now the only reduct of Ω is itself. Project through the whole zero G Ω at a join with Ω. Its two normal children cannot carry a zero mark. Either the open reduct is x or it is literal Ω. The latter contradicts the test at G I. Thus H = I, and the two tests now give G = I. See `lock`, using [the root mark test](../../formal/FrontierResearch/JoinCost/Zero.lean).

Consequently if H ∘ G fixes one a outside the image of T and G has one zero output, then

    H (G (T u)) = T v     implies     H = G = I and u = v.

Apply §1 to the composition and test it at Ω,I. This is `twoRead`. The hypotheses hold in particular for H,G in M when a lies outside that image and b is a zero (`zeroPair`). Induction splits a finite product of members of M in exactly the same way. The empty product is identity. Without the zero output the pair λp.p I and λx.λt.x composes to identity although neither operator is identity.

None of this substitutes two arbitrary observers on opposite sides of the comparison. That changes the problem even when both observers are injective. See the [separate question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8159745488).

## 3. An identity test at an arbitrary permanent application

Suppose H fixes a and a = Z v with Z a zero. No cleanliness assumption on Z and no second fixed point are needed. On the promise, equality of H with I is decidable given this display. Run two positive searches.

1. Find a β proof that H = I.
2. Find an open reduction H x →* L R and a β proof L[a/x] = Z.

The second search uses an equality to one given Z. It never tests an arbitrary term for being a zero. For fixed a with such a display one may choose the display nonuniformly. The uniform version takes Z and v as data under the stated promise.

To see completeness, join H a with Z v. Since a is a zero, project from that join marking the input a. A mark at the root gives H x →* x. Otherwise the projection splits at the root, and the left child specialized at a reduces to the left child of the join, itself a reduct of Z. This holds even when that child contains many surviving marks. No condition on the right child is needed for the search.

For disjointness, if H = I, every reduct L R of H x can reduce to x by confluence. An application reaching a bare variable must first expose an abstraction in its operator. Substitution of a would then exhibit a binder for a term β-equal to Z. This is impossible by confluence. It would be incorrect to argue that I x has no application reduct. It is an application itself. See `reading`, `display`, `noTail` and `excludeSplit`.

## 4. What this removes

Use any equivalence on names of M for which the class of I contains only operators β-equal to I. This includes β on operators, agreement at one T u under §1, and agreement on any set containing that point. It also includes pointwise agreement after a map P with a single value of the form T u. In particular the composite t D Z in [the first construction](../resolution/common-retraction.md#3-words-and-a-boundary) has this property when t is the indicated permanent wait. This does not assume the same specific presentation for every varying-time construction.

If M is nontrivial, precompleteness of this numbering forces **both a and b to be root-active**. In fact one abstraction display suffices for the [earlier open-head test](names.md#3-two-ways-to-give-a-fixed-point-free-operation-on-names), and one applied-zero display suffices for §3. Given any fixed D in M different from I, the computable operation returning D on identity and I otherwise then has no fixed class. The same test rules out even a computable binary switch between identity and nonidentity as defined in [Patterns](patterns.md).

There is a stronger restriction without any display. When both anchors are zeros, the same switch would force exponentially many simultaneous patterns at every common reduct of certain observers. [Proof and sharp scope](patterns.md). These are obstructions to a sufficient route. Failure of precompleteness does not settle the number of fixed classes of any particular F.
