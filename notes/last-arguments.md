# Two divergent inputs can force an injection

17 December 2026 · [Original test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819258076) · [Changing copies](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819726187) · [Unbounded descent](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820014556) · [Two inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820161847) · [Review and checks](../reviews/last-arguments.md)

Work with finite terms, β alone. A zero has no abstraction reduct. Start with

    δ = λx.x x,       Ω = δ δ,       E = λe.e e (e e),       Δ = E E.

These closed zeros have the same finite head views. One calculation stays at Ω with right argument δ. The other can keep supplying Δ as the right argument, since Δ → Δ Δ. Here is a test based on this difference. It also works when no fixed depth or specific occurrence will do.

For closed β-classes define **L** by the following inductive rules.

* Include every class having an abstraction.
* Include a class if it has a representative **all** of whose reducts are applications with immediate right argument in L. Include the zero-step reduct in this test.

Take the **least** such set. A proof may have infinitely many branches, one for each reduct. It must be well founded. A cone means a term and all its finite reducts. A cone witnessing the second rule need not contain the spelling we started with. This distinction matters even for one step. A class outside L is a zero. After any reduction of any representative it can reach an application with right class still outside L. Otherwise the second rule would apply. We make no decidability claim.

**Two-input theorem.** Let F be any closed term. If F Ω is in L and F Δ is outside L, there is an explicit closed injection of **all closed β-classes into the fixed classes of F**. The same conclusion holds if F has two fixed zeros distinguished by L, even when L is tested only after some common context.

For example put G = λh v.h h (Ω v) and F = λz.G G z. The last operand at each successive block is z, Ω z, Ω (Ω z), and so on. The only input occurrence can go arbitrarily deep. For a zero Z, F Z belongs to L exactly when Z does. So the explicit injection works. See §6 for the checks on internal reductions and a different example in which every displayed recursive call can be discarded.

**Changing-argument theorem.** Fix a number d ≥ 0. Write X s for X applied to a list of d arbitrary closed operands. Use the specific bare calls Uₜ of §1. Suppose

1. Uₜ s is outside L for every closed t and every such s.
2. For arbitrarily large p there is a closed C with (Fⁱ C) s a zero for all 0 ≤ i ≤ p and all s. For this p we require (Fᵖ C) s in L on at least one s.

Then t ↦ Uₜ is the required closed injection. One can even replace the last test by any common closed context H in which H(Fᵖ C) is in L while H(Uₜ) is outside L for all t. The context can depend on p. The original test applies H to the one chosen list by H(x)=x s.

The inputs to successive calls can differ arbitrarily. There is no bound on their complexity or on branching. The hypotheses about all lists are genuine, as §6 shows. No call with fewer than d arguments is assumed to be a zero. These are ordinary proofs with [targeted Lean checks](../experiments/captured-arguments/last_lean.py). They provide sufficient conditions for infinitude. [TLCA 25](../research/problem.md) remains open.

## 1. Reading a collision

Use I = λx.x. Choose closed normal Q with Q I →* F, for example by prefixing every application in F recursively with a fresh name and abstracting over it. Use literal terms

    J = λa b c d e f.b I,      Pₜ = λx.x J Q t (x x),      Uₜ = Pₜ Pₜ.

Here t is inserted without capture. The map is the closed abstraction over t. It respects β by congruence. The [mixed calculation](prescribed-collisions.md#1-the-call-formats-and-the-list) is

    Pᵥ Pₜ → Pₜ J Q v Uₜ →* Q I Uₜ →* F Uₜ.

After the first step the same calculation with **any** operand W in place of the final Uₜ gives F W. Thus Uₜ is fixed and the mixed call is β-equal to Uₜ.

On each arm to a common reduct of Uₜ and Uᵤ, mark only the initial whole call at generation 0. There is no initial mark inside either tag. An interior step changes only a tag because of normality of J,Q and the rest of a half. A root step replaces the mark by the **one** displayed successor with generation increased by one. Exterior steps act on whole marked calls, including arbitrary erasure and duplication. Indeed these are closed applications. They cannot supply a binder without a step changing the call. In an exterior contraction no mark can be inside another mark after substitution, since there is no free occurrence of the contracted variable inside a closed call. Hence each arm retains an antichain. The two current tags of every marked mixed call on one arm are reducts of the initial tag of that arm.

At the common term a coincident mark implies equality of the initial tags by literal parsing and confluence. In a proper overlap the smaller call must be inside a tag. A half itself is an abstraction. Apart from the tags every part strictly inside a half is either normal or has a bound name as head. A closed root redex cannot occur there.

Assume the tags were inequivalent. Open the **maximal** marks in the union at separate fresh names, obtaining a single open M. There are three fillings, each by closed terms.

* The original filling restores the marks.
* For the first edit, replace all marks of the first arm at generation i by F^(p−i) C. The second edit does this for the other arm. Choose p at least the maximum generation ever used on either path. Inside a maximal mark of the opposite arm this changes only tags.

In either edit the whole term equals Fᵖ C. To see this, perform the prescribed replacements stage by stage on its own arm. Interior tag steps disappear, exterior reductions still work and the root step respects β by the calculation with W. This also works if no mark remains. At each private name the original is a mixed fixed call. **At least one** edited value is still a mixed fixed call, possibly with different tags. Its class need not equal the original class. The other value is a power on C or another mixed call. No later argument will require that this individual name survive.

## 2. A common application after different substitutions

Let M use free names filled by any finite list of assignments σ, each sending the names to closed terms. Write Mσ for one instance. We need a comparison in the case where M can reach neither a binder nor a free head with any list of arguments. Equivalently its deterministic weak head computation is infinite, by [exact factorization](../research/claims/C019.md). Call this the divergent open case.

**Comparison.** For each σ choose any Vσ equal by β to Mσ. There is a single reduct l r of M such that each Vσ reduces **forward** to some aσ bσ, with

    lσ =β aσ,        rσ =β bσ.

In fact for each σ we can arrange a reduct M′ of M after which **every** further open reduct has this property for that σ. Join the finitely many M′ in the open calculus. One can then make one more choice on another assignment. Given any reduction on that instance of the common open reduct to an application, there is a further open reduct with both children agreeing after this last filling with those of the exact endpoint. The previous assertions persist.

Here is the projection argument. In a comparison of an open term with an actual term, allow disjoint regions headed in the open term by one of the free names with zero or more arguments. In the actual term put an arbitrary expression at each such region, subject to **β equality to the filled region**, keeping local binders free in this equality. Elsewhere keep the same tree. Start with the variable occurrences themselves covered. Bound names do not authorize a cover.

* Advance the actual term. Within a region retain just the local equality. When a region supplies a lambda to an application outside it, cover that whole application instead. Its open head is still the same free name and the local equality follows by congruence and β. Other steps go forward on both sides, with regions copied or erased. Substitution into a covered part preserves the free head and its equation. This uses the equations for the operands being substituted as well.
* Advance the open term. A step within a region preserves the free head and the filled equality, with no actual step. Every exterior step is available on both sides since the covered open terms are never binders. The same substitution check applies.

Use a join of Mσ with Vσ and the first direction on its Mσ arm. The second direction now gives actual forward paths from Vσ through all later open steps. The entire expression cannot be covered since M never reaches a free head. It remains an application and the two children have the required β equalities, including when one child is entirely covered. For the last choice in the comparison, start from the current open term and use the first direction alone. This gives the exact filled endpoint. These facts do not infer any earlier alignment from a later one. In particular an early stop with the wrong last operand is harmless. The cover argument refines [the mask calculation](../formal/FrontierResearch/BohmView.lean) by keeping the local equations.

Lean checks both directions for a parallel step including nested redexes, the two-child conclusion for three specified assignments and the extra choice needed below. We have not identified expansions inside a cover with forward steps on a whole witness.

## 3. Two edits force the original

Let f,g,h assign closed terms to all free names of a common M. Call f the original and g,h the edits. Use the following condition only at terms T headed by a free name. If Tf is outside L and Tg,Th are in L, require T to be an application whose **immediate operator** becomes a zero at each of f,g,h.

Then for every M,

    Mg in L and Mh in L    imply    Mf in L.                           (1)

Suppose otherwise. Induct on the membership proof of Mg. We show that Mf outside L and Mh in L are impossible. Consider the possible reductions from the open M.

* A binder contradicts Mf outside L, by substitution.
* If M reaches a free head T, all the same tests hold at T. The condition gives T=l r with lf,lg,lh zeros. With zero operator the application cannot fire. All its reducts retain the two children up to reduction. Thus rf is outside L and rh is in L, by the two rules and confluence. The proof at Mg must use the second rule, since Tg is a zero. Join Tg to that witness. The argument of the join equals rg and has a strictly smaller membership proof than the one at Mg. Apply induction to r.
* In the divergent open case all three fillings have infinite weak head computations and remain zeros. This also follows directly by projecting any purported binder step by §2. Arrange the two witnessing cones for the edits by §2. From the resulting open term filled by f, go to an application with right outside L. This exists since Mf is outside L. Use the last choice of §2. At the shared open application l r, the class of rf is outside L and those of rg,rh are in L. Again the proof on the g side is smaller.

Only one proof must decrease. We carry a proof on a β-class, so transferring a child to a β-equal spelling does not cost an extra level. This is also how the induction is indexed in the [Lean experiment](../experiments/captured-arguments/last_lean.py).

Here are two ways to check the free-head condition.

**Zero inputs.** Suppose each name receives three zeros. On a bare name require just the implication (1) for its three assigned values. Every longer spine has an inert operator at each assignment. Taking the two edits equal proves that on closed zeros **every context is monotone for membership in L**. Explicitly, if Z,W are zeros and Z in L implies W in L, then H(Z) in L implies H(W) in L. Include all uses of the input at once. Simultaneous replacement works as well.

**Saturation.** Say that X is safe at d if X s is outside L for all closed lists of length d. Say it gives zeros at d if all these applications are zeros. For each name suppose the original and at least one edited value are safe at some d, while both edits give zeros at d. The number d can depend on the name. At a free head with m operands there are three cases.

* If m<d, the original cannot yet be a zero. Otherwise append d−m copies of I. The last one permanently follows a zero, so the result is in L, contrary to safety.
* If m=d, one edit is outside L on its own filled list. This uses all lists, since the fillings can change the arguments.
* If m>d, all three spines already give zeros before the last application. Any remaining arguments preserve zero.

This proves (1) and the changing-argument theorem. Indeed apply (1) to the open term of §1 inside H at a sufficiently large successful p. Both edits satisfy the test. The original fails it. Thus unequal tags could not collide.

## 4. Two inputs suffice at arity zero

Ω is in L since its only reduct has right argument δ. Every reduct of Δ is a finite application tree of Δ's. This follows by inspection of the normal E and the one step at Δ. Such a tree is a zero of class Δ. A leaf can always expand once more. A witness to Δ in L would therefore give a smaller proof for the same class, impossible. These two tests are also checked on actual syntax in Lean.

Assume F Ω is in L and F Δ is outside. The term F z with z fresh cannot expose an abstraction by substitution at Δ. Hence F takes zeros to zeros. A reduction with any zero inserted for z projects through the entire inserted term, since no reduct of the zero can supply an abstraction. Each exterior step preserves, copies or erases whole inserted terms. This argument works under binders. By monotonicity on zeros, all Fⁱ Ω are in L and all Fⁱ Δ are outside L. In particular F Δ and Δ are interchangeable for this test in **every** context, even when used together with other parameters.

All bare calls Uₜ are zeros. The head setup takes the computation to Q I Uₜ before a binder can appear. At free z the term Q I z is β-equal to F z. Its weak head computation runs for ever or reaches z with some operands. In the second case substitution re-enters Uₜ with those operands still pending, after a positive number of steps. Iteration precludes any binder stop. Thus a binder reduct is impossible by exact factorization. Mixed calls too are zeros. We did not assume fixedness alone forces this.

We claim more generally that for any term M with its free names filled by mixed calls, membership of the result in L implies membership with those names filled by Δ. Suppose the implication fails, using a least height of a membership proof for the call filling, over all such examples. Equivalently use well-founded induction on that proof with M and the mixed calls variable.

If the Δ filling is outside L, the call filling too must be a zero. Indeed all insertions are zeros, so an exterior binder on one side would also be available on the other side. Join the call filling to its witnessing cone, carrying the marks of §1. At every stage replacing all current marks by Δ gives a term outside L. An exterior step replays. Changing a tag does not change the replacement. At a root step the old replacement Δ becomes a term equal to F Δ by §1, so interchangeability applies even when other copies have different histories.

At the join, if the whole term is a mark, take its first step. We are still in the witnessing cone and the immediate right is a new marked call. The second rule gives a smaller proof at that call. Changing just that term to Δ is a smaller failure.

Otherwise open all the surviving marks separately. The term is an application since it is in the witnessing cone. With the marks filled by Δ it is outside L. Reach an application with right outside L. Project this last path through the zero fillings. The open result cannot be just a single name. If along the open continuation we reach such a name, replay the path with the original marks. The result in the witnessing cone is now a whole mark, handled above. In all other cases the application survives at the root of the projected endpoint. Its right has the required class after the Δ filling, since any internal changes in a filled zero preserve its class. Replay the exterior steps in the cone with the mixed marks untouched. The right operand now has a smaller proof in L. That open right operand gives a smaller failure. This proves the claim.

Taking M to be one name shows that every Uₜ is outside L. Use the changing-argument theorem with d=0 and C=Ω. This proves the two-input theorem. In the proof, reduction of a surviving call before a cut did not require any uniqueness of its location among other calls.

If F has fixed zeros X,Y with H(X) in L and H(Y) outside L, monotonicity implies X in L and Y outside L. The existence of Y gives that F takes zeros to zeros as before. Using monotonicity in both directions on the equal membership bits gives F Ω in L and F Δ outside L. This proves the promised fixed-point consequence.

## 5. What a finite count would imply

If F takes zeros to zeros and has finitely many fixed classes, it sends **all zeros** to the same side of L. Indeed its induced Boolean function is monotone by §3. The only nonconstant monotone Boolean function acts as the identity, ruled out by §4. Applying any closed context afterwards preserves the conclusion. This does not assume that equality of any collection of observations proves β equality.

The criterion also applies to changing arguments with a uniform rule for producing the next state. For example suppose for every s of length d at open z we have

    F z s =β T(z,v₁,…,vᵣ)[vᵢ := z tᵢ(z)],                            (2)

where each tᵢ is a d-tuple, possibly depending on all the parameters, and only z and the displayed variables may be free. For each closed X require the deterministic weak head run of T(X,v₁,…,vᵣ) to be infinite and to have **some** vᵢ as its literal last argument at every stop. The choice may change, and the vᵢ may occur elsewhere as well. After filling these variables by arbitrary closed terms, the same infinite head path replays. By exact factorization every reduct is an application with right operand in the class of one of the supplied terms. This uses the restricted suffix, which may reduce but cannot consume that operand. In particular the whole term is a zero. The same statement works at any chosen representative of the right side of (2) obtained by the displayed substitution. It need not hold literally at an arbitrary β expansion.

For a fixed X all the classes X s are outside L. If one were in L, join a suitable instance of (2) to its witness. The right operand would give a smaller proof at some X tᵢ(X). For C=λᵈ.Ω, all the powers on C give zeros in L at d, by induction and the same control of **all** right operands. This recovers the original special case and permits duplication. In (2) the functions and terms need not be normal, nor do the tᵢ need to visit any finite set of states. The next section does not require even this finite list of possible choices at one state.

## 6. Examples and a failed weakening

### An input buried without bound

In the introductory example two head steps give G G v →* G G (Ω v). Every stop has immediate right Ωᵏ v for some k, with Ωᵏ denoting iteration by left application of Ω. Internal steps under the intermediate binder really can unfold G G again. Nevertheless, at free z the only occurrence of z in every reduct is below k+1 right edges for some k. This follows by exact head factorization. The operators at the stops do not contain z. The arguments Ωᵏ z have only self-loops. Arbitrarily large k occur. Hence no bound on the shallowest occurrence in all reducts of this presentation is possible. In fact this holds in every reduct cone. A complete development on G G (Ωᵏ z) contracts G G, with other contractions only stutters, and extends to the next block. These blocks are cofinal by the [parallel triangle](finite-sites.md). A reduction of at most n parallel rounds extends to n complete developments, and a development preserves the reduction order.

For every closed input V the term G G V is a zero by the infinite head path. Every reduct has immediate right class Ωᵏ V. For any W, Ω W belongs to L exactly when W does, by permanence of the last operand. This proves the claimed test on all V. If V=Ω, even at **one** application of F there is no finite uniform bound on the height of a membership proof. A full block with k wrappers has right operand requiring k further descents before Ω. Such blocks occur cofinally. This uses the whole inductive rule.

### Erasing the whole last argument

Use d=1. Write s′=s b b and n′=λr t.r(n r t), with fresh binders. Take the Church numeral 1̄=λr t.r t and use

    D = λh b s n v.h h b s′ n′ (n δ (b s′)),
    F = λb s.D D b s 1̄ (b s).

At each block the old v is **discarded**. In five head steps we get

    D D b s n v   →*   D D b s′ n′ (n δ (b s′)).

Fix b, start at s₀=s and put sₖ₊₁=sₖ b b. At the kth block, counting the initial one as zero, the last operand has class δᵏ(b sₖ). This follows by induction on the Church numerals supplied, which are not assumed to be in normal form. Each of the five pre-contraction stops in a block keeps its current immediate right. Thus every reduct of the displayed D D presentation is an application with right class of this form, by exact factorization. The term is always a zero. Both the state and the old call may diverge. Even with these arbitrary arguments later blocks occur cofinally up to reductions of their components. The term D is normal. At a block boundary a complete development of the four data items and the root D D redex, followed by the remaining four steps, gives a new block with the same indicated β-classes. The parallel triangle applies again. No claim that the other redexes are absent is needed.

For every zero T the class δ T = T T is a zero, and belongs to L exactly when T does. Moreover any membership proof gives a smaller one for T by joining to T T. If X is fixed, all X s are zeros. An L proof at any X s would give a smaller proof at a right operand δᵏ(X sₖ), hence at another X sₖ, which is impossible by well-founded induction over all s. Starting instead at C=λs.Ω, induction on p shows all (Fᵖ C) s are zeros in L. At each step every possible last operand is admitted. As above k is unbounded even after choosing a reduct cone. The changing-argument theorem applies although following one original last operand fails at the very first block.

### Why the original stack alone is insufficient

Consider the local implication in §3 with M=x(y I). Use assignments

| Name | Original | First edit | Second edit |
| --- | --- | --- | --- |
| x | λs.Ω s | λs.Ω | λs.Ω s |
| y | λs.Δ | λs.Δ | λs.Ω |

All six functions give zeros on all one-argument lists. For each name one edit literally agrees with the original. Both original functions give results outside L at the **original** arguments Δ and I respectively. Yet the three results are Ω Δ, Ω and Ω Ω up to β. The original is outside L and both edits are in L. The second edit retains x but changes its operand. This refutes the single-stack version of the local rule. It does not answer whether another method could relax a hypothesis of the theorem.

**Remaining problem.** The test does not distinguish all β-classes. For instance every solution to Ω X = X lies outside L by permanence and descent. We have not deduced the hypothesis of either injection theorem from two arbitrary different fixed points. A [further question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7820228422) is what can be read from the surrounding syntax when there are many possible next positions.
