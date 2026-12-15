# Which observations can eventually erase their input?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745694516) · [Stack test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745881237) · [Finite image](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7745999623) · [Local arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7746030115) · [Review](../reviews/erasing-observations.md)

Work in ordinary λβ with no normalization assumptions. A term **drops** a free name z if it has a reduct without free z. Otherwise it **needs** z. Both properties respect conversion by confluence. When z is the only possible free variable, dropping z is equivalent to conversion to a closed term.

For closed F,H write d(H) for the first n ≥ 0 for which H(Fⁿ z) drops z, or ∞ if none. Erasure persists by substitution. We ask whether the **finite** values of d are bounded simultaneously for all H. Call such a bound D. For example one way to contradict any bound is to have closed Hⱼ,K satisfying

    H₀ z needs z,       H₀(F z) = K,      Hⱼ₊₁(F z) = Hⱼ z              (1)

with z **free**. Indeed d(Hⱼ) = j+1. This is stronger than the [closed-input observation](orbit-returns.md) even if H₀ takes distinct values there. The [orbit invariant](open-invariants.md) does not give (1) either. If H(F z) = H z its depth is 0 or ∞.

* A finite displayed tree with closed divergent leaves at one fixed point gives a bound or a closed injection of all closed β-classes into the fixed classes.
* With a bound and finite fixed count the [A137](finite-sections.md) obstruction holds throughout a **single finite image** of F, even at observers constant on all closed inputs if the open dependence survives.
* With just one local variable at a divergent leaf, (1) is possible. A cycle test for these local variables forces a closed injection in a family including this example.

These are ordinary results. The open question is whether finite fixed count by itself gives such a bound. Even a positive answer would leave [Q001](../research/questions/Q001.md) open.

## 1. The first loss can be tested by a stack

There is an H of depth one iff F z a₁ … aᵣ drops z for some list of closed operands, possibly empty. A list gives H by application since z a₁ … aᵣ needs z.

Conversely start at H(F z), marking the argument, and follow a reduction losing z. Marks enclose whole subterms. Copy and erase by substitution. When a mark at a binder consumes an outside operand, enlarge the mark to cover the result, forgetting any marks within it. There are two simultaneous readings.

* Each mark is a reduct of F z supplied with some list of operands. Save a new operand on consumption. Apply all subsequent enclosing substitutions also to the saved operands. A step inside the mark merely lengthens the reduction. In particular the distinguished z remains free of capture.
* Replace each mark by z applied to its list of operands, here saving the **replaced** operand instead and again performing enclosing substitutions in this reading. Steps inside marks and steps absorbing an application require no step in this reading. All exterior contractions still work. Outside marks the syntax is unchanged, so this gives a reduction from H z.

If all marks go, H z drops z. Otherwise a surviving mark witnesses erasure in F z with some possibly open operands. In the reduction witnessing this loss, change z just in those initial operands to a separate fresh variable. Each step replays with the occurrences descended from those operands recolored. Recoloring a free variable cannot affect a redex. At the end no occurrence of the distinguished z remains. Close all operand variables by I = λx.x, obtaining the required stack.

If F z has no abstraction reduct and needs z, no stack works, since all exterior applications persist. No positive finite depth exists then, by applying the test to H ∘ Fⁿ⁻¹ at depth n. This gives D = 0. In particular it applies at a closed fixed **zero** (a term with no abstraction reduct) when F varies on closed inputs. If F z drops z we can use D = 1.

## 2. A bound for finitely many closed divergent positions

Suppose for some d > 0 we have openly

    Fᵈ z = T[Z₁(z), …, Zₘ(z)],                                        (2)

where T has only the m placeholders free and in particular contains no separate free z, each Zᵢ has at most z free, and each Zᵢ has no weak head normal form even with z free. Substitution never lets one of these terms reach an abstraction, since the infinite weak head computation replays. No local variable of T occurs free in a filling. No rigidity or injectivity is required of T. Then D = d(m+1) works.

Here is the substitution rule used in the proof. Put terms Uᵢ with no abstraction reduct at fresh variables xᵢ in C. Do not capture any names. A name z distinct from the xᵢ is needed in the result iff

* C needs z, or
* C needs some xᵢ for which Uᵢ needs z.

Indeed all unneeded names can be removed simultaneously by confluence, giving the easy direction. For the other direction mark the substituted terms in a reduction losing z. No mark can provide a binder. Skipping internal steps and putting back xᵢ on each surviving mark yields a reduction in C. No exterior z survives and no mark from a Uᵢ needing z can have survived.

Let S₀ consist of the indices where Zᵢ needs z. Make an edge i → j when Zᵢ(T[x₁,…,xₘ]) needs xⱼ. By the rule the live indices Sₖ for Zᵢ(F^(kd) z) satisfy

    Sₖ₊₁ = {i | some successor of i is in Sₖ}.

They decrease by substitution. After m transitions the set is constant. For H(F^((k+1)d) z) apply the same rule to H T[x₁,…,xₘ] and Sₖ. Thus any finite loss has occurred by the indicated D, including between block boundaries. For m = 0 there is already loss in the first block.

**Application.** Suppose one closed fixed point displays a finite tree of abstractions and bound variable heads with ordered arguments and distinct holes, filled by closed zeros. If there are no holes, [Erasing arguments §4](erasing-arguments.md#4-forcing-a-display) gives the injection or forces an open display of the whole normal form and thus a constant power. With m > 0, [Erasing arguments §§1,6](erasing-arguments.md) gives a closed injection into Fix(F) or

    Fᵠ z = T[U(z)],           F(T[x]) = T[G(x)]

openly with the given tree T, q positive and all local arguments omitted. In this second case G(b) = b for the actual zero fillings b, by cancellation at the displayed positions. On fresh x each Gᵢ(x) diverges at weak head or reaches a head xⱼ with arguments. A binder would persist on filling by b. A cycle of such head calls gives the closed injection by [Permanent cuts §3](permanent-cuts.md#3-the-injection-on-a-cycle), at arity zero, followed by T. Otherwise every head path runs into divergence within m rows. Induct along these paths, allowing arbitrary extra arguments at every step. Every component of Gᵐ(U(z)) diverges at weak head. This gives (2) with d = q+m. In particular (1) here forces an injection.

## 3. One finite image suffices for the A137 obstruction

Assume F has finitely many fixed classes. By [Paired inputs §1](paired-inputs.md#1-keeping-the-input-free) take a fixed U and p > 0 with

    M(x,U) = Fᵖ x = M(U,x)      with x free.                            (3)

Use the decoder, normal code and seed family S(t) of [A137 §§2–3](finite-sections.md) throughout, including in (3). Thus S(t) gives U at all closed tags. For any closed G of infinite depth, E(z) = G(S(z)) needs z and at **every reduct** of E, assigning arbitrary closed terms independently to the surviving free occurrences of z gives G U. Indeed if there were a closed endpoint, specialize along the path at a normal tag larger than the endpoint. No tracked seed can remain there. Finite replay would drop z at G(Fᵏ z) for large k. Independent filling follows from the packet grammar of A137, including duplications after the tag is made free.

Suppose D bounds the finite depths and H(Fᴰ z) needs z. This includes every H separating two periodic points, since they both belong to the image of every power. For **every** X = Fᵖ⁺ᴰ t with t closed there is an E as above for H X.

Indeed put P = Fᴰ t and take

    G₁(w) = H M(P,w),        G₂(w) = H M(w,P).

Both give H X at U. If both have finite depth, both drop by D. In the term H M(Fᴰ x,Fᴰ y) setting x to t admits a closed reduct, and setting y to t does too. **The open term already has a closed reduct.** Use [perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217) through its common reduct before taking closed instances. Pull each closed endpoint back to a reduction in the two free variables with a mask for its one specialized name. Join these two reducts and push the masks to the join. Literal substitution there gives the same syntax at every two assignments by fillUnique. Taking the identity and the swap of the two free names shows that neither occurs. The [stdin check](../reviews/erasing-observations.md) tests precisely the common reduct assertion.

Now set y = U and apply (3). This drops x in H(Fᵖ⁺ᴰ x), impossible. Hence one G has infinite depth and gives the asserted E. This proof does not require H to vary on closed inputs.

**A second version.** Write P ≼ V if for every term C in two free variables, C(P,u) dropping u implies that C(V,u) drops u. Let H have infinite depth. The conclusion holds for X = Fᵖ P whenever for each k there is a V in im Fᵏ with P ≼ V. If both G have finite depth choose a common k by substitution and pass both losses from P to V. Write V = Fᵏ t and apply exactly the open argument with k in place of D.

* One may take any P below one V with predecessors of all depths, for example a periodic V. Replacing subterms of V by Ω applied to all their free local variables gives such a P, where Ω = (λa.a a)(λa.a a). Mark only the inserted Ω constants. They cannot supply binders, so after erasing u one may restore closed abstractions over the local arguments and read the reduction again. The list matters. Replacing the body of λv.v by just Ω would allow the test C(x,u) = x u to lose u, which the original does not.
* Under (2) **every** P in im Fᵈ is below every other one, by the substitution rule on closed zeros with u outside. Take V a fixed point. Thus p+d suffices here instead of p+D.

Nothing here ensures that a filling can be used to obtain a second actual fixed class distinguishable from X by a classifier.

## 4. One local variable can give unbounded depth

Take

    D′ = λd t.d d t,       Z = D′ D′,      F X = λn.Z(n X),
    P = λp q.p p (Z q),    Q(v) = P P v,
    n₀ = λv.I,             nⱼ₊₁ = λv.v nⱼ,     Hⱼ(X) = Q(X nⱼ).

Z t is root-active and injective in t by the last argument at every weak head stop. Each reduct returns to a root redex by head steps, using factorization and confluence at the operator. Thus every solution has the same finite Berarducci tree, one abstraction with a root-active body. By the [orbit test](open-invariants.md#1-two-exact-invariants), Q(Z v) = Q(v), and equality of two Q values implies a meeting of the two arguments after possibly different numbers of Z steps. This gives (1) with K = Q(I). Indeed H₀ separates λw.I and λw.(λa b.a), since Z cancels and no positive power on either value is normalizable. A closed reduct of H₀ z would make this impossible.

The position inside Z depends on n. The graph proof cannot put such a field into a fresh placeholder, since e.g. n₀ consumes and erases its input. In fact this F has infinitely many fixed classes, as the following criterion shows.

## 5. Calls protected by free heads

Take an arbitrary finite system of closed operators with rows Bᵢ(X), where X ranges over a tuple of closed terms. Suppose on a nonempty set of rows we can use literal presentations

    Bᵢ(X) = λsᵢ.Lᵢ(X,sᵢ).

Use fresh names. It suffices to have these presentations by open β. For each i in the set, take **any two** occurrences of the designated sᵢ in its body, possibly the same. Require some common argument position h > 0 where both occurrences, as heads, have the bare unknown Xⱼ as h-th operand, j in the set. Other arguments, local binders and other uses of unknowns are unrestricted. In particular one may use a cycle with one position per row and the next row as j.

At each selected row suppose some actual solution A has Aᵢ s needing the fresh s. Different rows may use different solutions. Then there is a **single closed injection of all closed classes into fixed tuples**, using Church tuples. In fact each selected component separately distinguishes the tags.

Use the simultaneous calls from [Guarded arguments §2](guarded-arguments.md#2-a-general-erasure-lemma), writing cᵢ for the ith projection,

    Dᵢ(v) = λr.Bᵢ[ v v cⱼ r / Xⱼ ],
    V = λv k.k D₁(v) … Dₘ(v),       Yᵢ(t) = V V cᵢ (Ω t).

They solve the system for all closed t. If Yᵢ(t) s dropped s, the erasure lemma there applied to Xᵢ s would give the loss already at some iterate on fresh unknowns. Substitution of A contradicts the hypothesis. In fact we may replace the hypothesis by survival at arbitrarily high open iterates, in particular by survival on periodic tuples.

Suppose inequivalent tags admit common reducts at some selected row. Choose one of least size over the selected rows. By [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284), before consuming the payload every stop is an application ending in Ω t, afterwards it is the displayed abstraction with Y(t) substituted. Pending comparisons therefore force the tags equal by cancellation at Ω. In the abstraction case open the common binder at a fresh s. The common body must contain s. Trace any occurrence to an original occurrence on each side. A protected prefix with free head s cannot itself contract. An outer substitution can copy, erase or extend it, but cannot change a closed selected operand except by internal reductions. At the common position h for the two origins we have a smaller common reduct of Yⱼ(t) and Yⱼ(t′). This is impossible.

Apply this to §4. The body Z(n X) needs n at every filling by the last-argument test, and X is the first operand. More generally for one row satisfying the syntactic condition with a fixed point having a zero body on opening at s, either a fixed point needs s there and we have the injection, or this body can be made a closed zero and §2 applies. Hence (1) forces a closed injection in this case too. Such an injection supplies two different actual fixed classes receiving the same answer under **every** partial computable β-invariant classifier total on fixed inputs, by [Marked answers §2](marked-answers.md#2-what-a-classifier-can-see).

**Limit.** Neither the closed fields of §2 nor the protected operands of §5 are forced by a pair of solutions. Even F z itself can diverge at weak head, giving D = 0. The missing step there is to turn the independent substitutions of §3 into variation among actual solutions, or to explain why all actual solutions must agree. This investigation stops at that obstruction.
