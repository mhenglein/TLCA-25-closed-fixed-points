# Which equations detect a missing predecessor?

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7782932659) · [Prior result and change of target](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783002642) · [Open shift](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783113285) · [One class](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783145811) · [Exact test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783223036) · [Review and Lean stdin](../reviews/local-erasure.md)

Can the observations of [Open payloads §2](open-payloads.md#2-all-finite-erasure-depths) satisfy **equations** between successive values? Yes, even simultaneously for a single injective encoding of the whole action. But any encoding obeying this law with the input free can send an input of depth zero to one with a complete backward orbit.

Use finite untyped terms and pure β throughout, allowing divergent inputs. Write ⟨x,y⟩ = λk.k x y with fresh k and use projections π₁,π₂. A point has depth at least n for D if it belongs to the image of Dⁿ on closed classes. It is periodic if it returns after a positive number of steps. For a closed F take the closed injection

    L x = ⟨F(π₁ x), J x⟩

from §1. Its entire periodic action is that of F up to bijection. This includes **all** fixed classes.

* One K works for every F. Put W x = ⟨K,x⟩. There is an open injection E with E(L x) = W(E x) at free x. The jth fields of E(x), numbered from zero, can simultaneously carry any computable sequence of closed terms in one injective code. This works already with F constant, hence only one periodic class for L.
* For **every** H,K with H(L x) = ⟨K,H x⟩ at free x, a single closed injection Y, chosen before H,K, gives inputs of depth zero whose H-images have predecessors of every depth. If H is injective these images lie on pairwise disjoint complete orbits without repetitions. The same discrepancy occurs at each exact finite depth, by forward iteration.
* For every observer C the expression C(Y t) loses free t exactly when C(Lⁿ z) loses free z at **some** finite depth n. The two closed values then coincide. Thus even the totality of these open tests cannot recognize the first image. In contrast, a law tested **only on closed inputs** admits an injective encoding preserving all depths by [Orbit returns §§1–2](orbit-returns.md).
* Yet **one equation between two varying terms** detects membership in any given finite image, even openly. A second equation tests a property of the unique predecessor. This gives finite solution sets of every positive size for ordinary equations in that image. At sizes above one, none of those particular sets can be the fixed set of a closed term.
* More generally, if one observer of periodic points returns Jⁿ u and Jⁿ v with distinct closed normal u,v, the operator has **infinitely many fixed classes**. No conditions are imposed on its other points. The key is a common successor for two simultaneous changes to tagged calls, even for histories that never repeat.

The obstruction also holds for J itself. These are ordinary proofs. The ambient W has infinitely many fixed classes even at that single K. No upper bound on the count from a restricted family of codes follows. [TLCA 25](../research/problem.md) is open.

## 1. Two uses of the same argument

Take the [literal A123 list without prescribed identifications](contractive-tails.md#1-contracting-all-the-lists-together), with the redundant links ensuring contractivity. Denote its output by J x. We use three properties, distinguishing closed hypotheses from open ones.

1. J is a closed injection and its only periodic class is its fixed point. For L, projection π₁ is a bijection from periodic classes onto those of F, commuting with their actions. This is [A149 §§4–5](congruence-feedback.md#4-what-the-guard-excludes). Explicitly, at any positive return d for x, take a fixed point of v ↦ π₂(Lᵈ ⟨x,v⟩). Pairing with x gives the desired lift. For two periodic lifts with equal first coordinates, use a common return d. In the theory identifying J(h P) and J(h Q) for every closed h on those lifts, their second fields agree by taking h = Lᵈ⁻¹. Each lift is a pair, so contractivity gives P = Q in β. This also reflects least periods.
2. At any argument r write J x r = Bᵣ(r x), where Bᵣ(p) is the [applied forest at level zero on whole field p](open-payloads.md#1-applied-labels). This is literal insertion of p as the initial field, implemented by a closed binary term. **Bᵣ is injective on arbitrary open fields** for fixed r. Indeed all printed pairs agree by β even before r is applied, by the redundant-link argument. The score there with indicator of any β-class on whole fields therefore recovers the class of p itself. The proof comparing finished forests allows arbitrary original fields, independent of r. In particular at any variable a,

       J x a = J y a   implies   x = y,

   even if x,y contain a. Cancel the head a after applying the score. Thus J and L cancel on open inputs.
3. J x for closed x is unsolvable, meaning it has no head normal form. Moreover if N(J x,b) drops a different free name b, then N(v,b) drops b with v free. This is the [erasure lemma for applied labels](contractive-tails.md#closing-the-changed-payloads). Its hypothesis here is the literal list with normal variable-headed endpoint programs at a free index. Unsolvability by itself would not imply that lemma.

Write D for either L or J and use the matching definition of s below. Take I = λx.x.

    s r = λv.(π₂ v) r          for D = L,
    s r = λv.v r               for D = J,
    r₀ = λv.I,                 rⱼ₊₁ = s rⱼ.

In both cases, openly,

    (s r)(D x) = Bᵣ(r x).                                                (1)

Let Q be the code of forward meeting for the closed update T, defined on pairs by

    T ⟨r,p⟩ = ⟨s r,Bᵣ(p)⟩,            Q = U U,     U = λu v.u u (T v).

Use projections to define T on every input. Q a = Q b exactly when some two nonnegative iterates of T at a,b coincide, allowing different exponents. This is the [last operand argument](open-invariants.md#1-two-exact-invariants), also valid on open terms. In particular Q(T v) = Q v. Set

    A x = λr.Q ⟨r,r x⟩,         g a = λr.a(s r),         c(u) = Q ⟨r₀,u⟩,
    hⱼ x = (A x) rⱼ₊₁,          K = c(I).

Equation (1) and one advance of Q give the shift **with both variables free** under the indicated abstraction.

    g(A(D x)) = A x,       h₀(D x) = K,       hⱼ₊₁(D x) = hⱼ x.           (2)

### Simultaneous values

The rⱼ are distinct. For L use a recursive decoder N with

    N r = r ⟨I,λq z.succ(N q)⟩ 0̄

on Church numerals, using the usual successor. For J use λq z.succ(N q) in place of the pair. These equations, implemented by self-application, give N rⱼ = j̄ by induction. Consequently a meeting starting at the same r₀ requires equal times. Cancel the common sequence of B fields by item 2 to see that c is injective.

Use any term supplying uⱼ on j̄. This covers every computable sequence of closed syntax by the [interpreter](../formal/FrontierResearch/Interpret.lean), and also allows extra free parameters in a supplied term. Let P(r) be the second field after N r + 1 advances from ⟨r₀,u at N r⟩, using numeral iteration. Use x = ⟨I,λr.P(r)⟩ for L and x = λr.P(r) for J. Then rⱼ₊₁ x = P(rⱼ). Advancing the expression for c(uⱼ) gives

    hⱼ x = c(uⱼ)               simultaneously for all j ≥ 0.             (3)

Thus hⱼ first becomes constant, even on closed inputs, after j+1 iterations. It has infinite range at every earlier step. This realizes the [exact equations for erasure](erasing-observations.md) at one periodic class and at every attainable fixed count. It makes no assertion for an arbitrary noncomputable sequence.

## 2. Retaining the entire input

Simply iterating (2) as a stream can lose information. At L all the hⱼ use only the second coordinate, even when the first distinguishes two fixed points. Use the [independent counter](orbit-returns.md#1-the-counter-and-the-fixed-field) too. In detail, with triples [d,x,z] = λp.p d x z and O the code of meeting as above for [d,x,z] ↦ [d,d x,z I], put

    b(D,x) = λz.O [D,x,z],          g′ b = λz.b(z I).

Then g′ b(D,D x) = b(D,x). For a fixed m ≥ 0, equality g′ᵐ b(D,x) = g′ᵐ b(D′,y) forces D = D′ and x = y. Apply to fresh z. At a meeting, the two final entries have head z with lists of I of lengths m+i and m+j, forcing i=j. The first fields agree and the second fields give Dⁱ x = Dⁱ y. Use open injection. This argument also works at fixed m across the two choices of D. For L built from F,F′, equality of the L terms says just that F and F′ agree on a fresh input, by applying at a pair and conversely reducing under the binder.

Use one tuple state t. Define the closed programs by the following templates.

    R t = ⟨g(π₁ t), g′(π₂ t)⟩
    V = λv t.⟨(π₁ t) r₁, v v (R t)⟩
    S t = V V t
    E x = S ⟨A x,b(D,x)⟩.

Equation (2) and the counter identity imply E(D x) = W(E x) openly. The jth first field of E x is hⱼ x. In the L case all these terms can be made uniform in F, with K independent of F. Use K for that case throughout comparisons across F.

**Injection.** For fixed S, equality of S t and S u forces Rᵐ t = Rᵐ u for some m ≥ 0. Take a common reduct. By weak head factorization each side either still has an application ending in a reduct of its state, or displays the output pair. In detail the two head steps are self-application and consumption of the state. Before the second step the last argument survives, even with reductions inside the pending binder. Afterwards the two fields can reduce separately, and further steps cannot remove the pair. In the pending case we have equality of states. In the pair case descend to the strictly smaller common reduct of the tails and add one to the time. The counter now recovers D,x. For fixed D this gives injection including open inputs. Across different L with the same S this also separates different L.

The ambient W has infinitely many fixed classes. For example U = λu t.⟨K,u u t⟩ gives the W-fixed U U t, and the same descent with identity update cancels t. The periodic part in the image of E is exactly the original one by injection and (2).

## 3. A family detected as deep by every open erasure

A term loses a name if it has a reduct without that free name. This is equivalent to conversion to a term without the name. Take an arbitrary closed observer C. A result with no free names is called closed even if it diverges.

**Two facts about substitution.**

* If a term with free z converts to a z-free value, replace individual occurrences of z independently by arbitrary expressions in scope there, even using names bound above the occurrence. The result converts to the same value. Indeed follow a reduction to a z-free term. Keep the insertions in the z sites. Exterior substitutions also act inside the insertions, with the usual freshening. No contraction can require z as a binder. At the endpoint no site remains. The [Lean test](../reviews/local-erasure.md#lean-check) proves this even for replacements of whole z-headed spines.
* Conversely, suppose a template has several inserted terms with no abstraction reduct, remaining so under substitutions from enclosing binders. Suppose they all keep a free t throughout and no enclosing substitution captures t. If the result can lose t, the same loss works with each insertion replaced by a bare t. Replay the exterior steps, skipping all internal ones. No insertion can supply a binder. A site passing into a different insertion may be forgotten there, since that whole insertion still retains t. No insertion survives at the endpoint. Below we only need Ω t and Ω ⟨a,t⟩ for Ω = (λx.x x)(λx.x x). Both have the required property even as substitutions act on a, by the rigidity of Ω and the displayed pair.

Use the tagged [A137 call](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear) G(t) for D. It is implemented by one closed term. Explicitly with the decoder R₀ and normal code Q₀ there,

    V(t) = λv r y.y (v v t R₀ Q₀),       G(t) = V(t) V(t) t R₀ Q₀.

Then D(G(t)) = G(t) openly. For every closed C,

    C(G(t)) loses fresh t    iff    C(Dⁿ z) loses fresh z for some n ≥ 0.  (4)

For sufficiency substitute the fixed call. Necessity is the finite cut of A137. On a reduction to a closed term choose a normal tag so large that the endpoint cannot contain its literal seed. All tracked seeds have disappeared, so cutting beyond every generation used on this path exhibits loss at a finite power. This implication uses no finiteness of the fixed set. In particular G(t) needs t since D is injective. One may require n ≥ 1 throughout by substituting D z.

### The inputs

For a tag t use a local binder a fresh for t and set

    Z(t) = λa.J(G(Ω ⟨a,t⟩)) a,
    Y(t) = ⟨F(π₁ G(Ω t)), Z(t)⟩         for D = L,
    Y(t) = Z(t)                         for D = J.

These are closed programs in t. We claim the exact test

    C(Y(t)) loses fresh t    iff    C(Dⁿ z) loses fresh z for some n ≥ 1.  (5)

If true, both outputs are convertible to the same closed term.

For the forward direction replace both kinds of inert tags by t as in the second substitution fact. We get C(D(G(t))) since J outputs an abstraction, so λa.J(G(t)) a = J(G(t)) by β. Now use (4). For the converse write Dⁿ z using one displayed outer layer. For L this is

    ⟨F(π₁ Lⁿ⁻¹ z), λa.J(Lⁿ⁻¹ z) a⟩.

The two z sites can receive G(Ω t) and G(Ω ⟨a,t⟩) respectively, **using the displayed a** in the second field. This is exactly the first substitution fact in the context C. All inner powers disappear by the open fixed equation. For D = J use only the second field with the powers of J. This proves (5).

**Distinctness and lack of predecessors.** Put U(t,a) = G(Ω ⟨a,t⟩) for closed t. Every reduct retains an occurrence of a. Otherwise replay the reduction with a bare tag in place of the inert tag, contradicting need in (4). Indeed every surviving copy of the tag still has the form Ω ⟨a,t′⟩ with t →* t′. If U(t,a) = U(u,a), in a common reduct every free a lies in such a copy under each reading. Its immediate pair and the surrounding Ω application are at fixed ancestor positions from a. Comparing the second fields gives t = u. No assumptions are made on reductions of t,u.

An equality of Z(t) and Z(u) implies equality of U(t,a) and U(u,a) by application at free a and §1 item 2. Likewise equality of Z(t) and J x with x closed would give U(t,a) = x, impossible. Thus Y injects every closed class into the complement of the first image of D. In particular none of these points is fixed.

### What finiteness would add

If the fixed set of D is finite, G(t) on closed t has just one value P. This follows from [A137](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear) by the range argument, using actual finiteness. Thus for every closed t,u one has Z(t) u = J P u. In the L case the first field of Y(t) is π₁ P. Its second agrees at every closed argument with π₂ P, yet is outside the image of J. The open application at a in the preceding proof cannot be replaced by any such closed comparison. For D = J this phenomenon already occurs unconditionally.

## 4. Predecessors invisible to every open shift

Now take arbitrary closed H,K with

    H(D x) = W(H x)            openly,           W y = ⟨K,y⟩.

Putting C = λx.π₁(π₂ʲ(H x)) gives C(Dʲ⁺¹ z) = K for every j ≥ 0. By (5) the same field at H(Y(t)) is K for every closed t. A proof only about projections would leave a gap. A term need not be the pair of its projections.

**Actual pairs.** Fix t. For L use P = G(Ω t) and M(b) = ⟨π₁ P,b⟩. For J use the same P and M(b) = b. Then M(J P) = P by fixedness, and M(Z(t)) = Y(t). For each j put

    N(b) = π₂ʲ(H(M(b))).

At b = J P the answer is a closed pair, since H P is fixed by W. Already at a free b we have N(b) = λk.k U V. Indeed the finite head normal form just displayed at the specialization cannot require the unsolvable J P as a head. A divergent computation or an infinite string of binders before reaching the head would persist under filling b. A demand on b would leave the result unsolvable, and a different visible head form could not join the pair. Use confluence under the binder to see that U,V after substituting J P each lose the local name k. By §1 item 3 they lose k with b still free. Substitute Z(t). Thus every N(Z(t)) is an actual closed pair.

It follows by peeling those pairs that H(Y(t)) = Wⁿ(π₂ⁿ(H(Y(t)))) at every n. The predecessors fit together into one backward orbit. For injective H there can be no repetition, since by the shift equation that would give a repetition of Y(t) under D. Cancellation of D would then give a predecessor. Similarly two forward orbits could meet only for equivalent tags. For every d ≥ 0 the inputs Dᵈ Y(t) have exact depth d and their images still have a complete backward orbit.

When two different F-fixed classes A,B are available, there is a simpler obstruction at L. Take the L-fixed lifts P,Q respectively. The term ⟨A,J Q⟩ cannot have a predecessor since it would be Q, giving B = A. For any n ≥ 1 join H(Lⁿ z) to Wⁿ(H z) at free z. Start on the left with the two fields expanded as in §3. Split z into two names according to the fields. The path replays because identifying names creates no redex. The endpoint still has n actual pairs, with the first fields unchanged since they had no z. No local prefix binder occurred free in the last tail, and splitting free variables preserves this. Fill separately by P and Q, giving the claimed input with all n predecessors on the W side. With n fixed answers to F the ordered distinct pairs give n(n−1) different such depth-zero inputs. The construction (5) gives the stronger infinite family even at n = 1.

The previous counterexample to a uniform bound on finite erasure depths remains valid. Neither (2) nor (5) supplies short reductions to a fixed small term. For example J has an unsolvable periodic point, so [Driven returns §2](driven-returns.md#2-how-far-away-is-the-input) already gives replacement at bounded endpoints there.

## 5. One equation for any finite depth

Allow two varying expressions instead of comparison to a constant. The following [test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783370445) works for either D, and more generally whenever M(D x) = J x with x free for some closed M. Use s r = λv.(M v) r, so (1) holds. It suffices that J be a literal A123 list. Prescribed identifications are allowed for this paragraph, which only uses the forward unfolding and survival of the original field.

Fix n ≥ 1. Use R fresh for the term X being tested, which may have free variables. Set

    p₀ = λv.R(Dⁿ v),       pᵢ₊₁ = s pᵢ,       bᵢ(w) = B_{pᵢ}(w).

Then there is a y over the original free variables with X = Dⁿ y **iff**

    pₙ X = bₙ₋₁( … b₁(b₀(R X)) … )              with R free.             (6)

For n = 1 use b₀ alone. Abstract R on both sides to obtain a single equation between closed maps applied to X. Conversely apply that equation to a fresh variable. A predecessor suffices immediately by (1) used n times.

For necessity join the two terms. On the right follow the **original field** in each nested forest. To justify this at an arbitrary join, continue it to a finished applied forest by [cofinality](open-payloads.md#1-applied-labels) on the right. At each advance the original field is passed whole as an operand, with just an internal development. Its location is under no binder and below no application headed by R. The path to it uses only forest and tail applications with the displayed generators on their spines, even though R may occur inside those generators. Inside this original field repeat for the next forest. After finitely many such continuations the innermost field is R X′ for a reduct X′ of X, still under no binder or R-headed application.

On the left every free R comes from p₀. Initially mark R(Dⁿ v) under its binder. Throughout reduction keep outermost marks, each of the form R U with U a reduct of Dⁿ w for some w in the current scope. A step inside merely advances U. No mark can supply a binder. A surrounding substitution acts also on w and preserves the recorded reduction, since D is closed. It can copy marks into unmarked positions, discard them, or leave them nested inside another mark. In the last case only the enclosing record is needed. This accounts for every R. The distinguished right occurrence at the join must therefore see a mark exactly at its application R X′. A larger mark would give an R-headed ancestor. Thus X = Dⁿ w. Substitute I for R and any other extra free names in w, fixing the names of X. This proves necessity.

In particular all Y(t) fail the n = 1 equation while passing every constant test of §3. The same test at n = d+1 detects the missing predecessor of Dᵈ Y(t). Even when d is large this requires only one equation computed from d. This concerns *open* identities. Just on closed inputs a c.e. image is already testable by a [one-block classifier](joint-images.md#2-one-exceptional-equivalence-class).

### Testing the predecessor

Return to the injective list from §1. Given a desired equation c y = d y with fresh notation c,d for two maps, set

    r = λv.c v,         q = λv.Bᵣ(d v).

At X = D y compare

    (M X) q = B_q((M X) r).                                              (7)

Indeed the two sides give B_q(Bᵣ(d y)) and B_q(Bᵣ(c y)). Item 2 of §1 gives both cancellations. The equation thus reflects and preserves the one on y, including with free parameters. Iterating the translation n times and adjoining (6) tests **exactly** the image under Dⁿ of the solution set of the original equation. Finite conjunctions can be folded into one equation by pairing corresponding sides. The witness y is unique by open injectivity. The constructions inspect no syntax of X.

### The fixed-point boundary

For every n ≥ 1 this gives a single equation on a first image with precisely n closed solution classes, with no additional solutions even among open candidates. Use D = J. Start from λz.y z … z = I with n copies of the bound z. Its only solutions are the n projections, even openly. Indeed apply to a fresh letter, then split the n copies into different fresh letters on the path to that letter. The reduction lifts since identifying free variables creates no redex. It reaches one of those letters. To return that bare letter with n arguments supplied, y must first expose n binders. An earlier variable head could not drop pending arguments, and divergence would persist. Abstract back over the fresh arguments using those n binders. Conversely each projection passes. Now (6) and (7) give exactly their n distinct J-images. For a closed X, necessity in (6) supplies a closed witness.

At n above one **no closed operator can have exactly that fixed set**. By [Contractive tails](contractive-tails.md), a closed operator fixing even two such labels has infinitely many fixed classes. This applies equally after any positive number of J layers. Equation (7) tests values by cancellation and provides no closed map returning a chosen predecessor. The obstruction does not exclude realizing the same count at other classes.

One can retain the equations while adding any extra field P(y) in ⟨P(y),J y⟩. Can this allow the n images to form the entire fixed set? The next result excludes even a finite fixed set containing them when n > 1.

## 6. Simultaneous changes to tagged calls

[Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783494034) · [One comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783549620) · [Common successor](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7783585756)

Use any family of closed operators F at each of which the two normal tags e₀,e₁ of [A137 §2](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear) give the **same** answer U_F. Write G_F(e) for the corresponding call in §3. For each F take any set P_F of closed classes such that every entry has an F-predecessor in the set. Examples are all fixed points, all periodic points or all points on complete backward histories. Let Γ be the least equivalence on closed β-classes compatible with application that equates U_F to every entry of P_F for each F.

Define one forward step by

    H(U₁,…,Uₘ)  ↝  H(X₁,…,Xₘ),                  Xⱼ in P_{Fⱼ}, Uⱼ = U_{Fⱼ}.

H can be any closed term taking these arguments. This permits any finite number of separate occurrences in contexts, including under binders by abstraction of holes. Operators can repeat with different choices. Both endpoints are taken modulo β. Allow m = 0. Finite zigzags give exactly Γ by compatibility.

**Diamond.** Two steps out of the same source always have a common successor by one step each.

For the first step spell every U as the call with e₀, for the other use e₁. Join the two sources by finite β-reductions. In each reduction mark the initial seed V(e) V(e) of every specified call, remembering the choice of X and generation g, initially zero. Its halves are closed normal forms. An exterior step can erase or duplicate a seed. The only step within a seed replaces it by

    λr y.y ((V(e) V(e)) e R₀ Q₀),

with the new seed marked at g+1. Here R₀,Q₀ are the decoder and operator code appropriate to this call. Track only these marks, even if other identical redexes occur. No seed can properly contain another, as the halves are normal. At the join the survivors from **opposite sides** cannot coincide either, since the normal tags at the displayed position within V differ. No distinction between tags on the same side is necessary.

Fix a history X₀ = X, X₁,… in the appropriate P with F Xᵢ₊₁ = Xᵢ for each original call. Read its surviving seeds at generation g as

    λr y.y X_{g+1}.

This reads the starting call as X₀. Indeed the decoder sends (λy.y Z) R₀ Q₀ to F Z modulo β. The successor seed read inside the displayed unfolding gives the previous reading, since F X_{g+2} = X_{g+1}. Other steps replay by substitution of closed terms. Thus reading only the marks from one side in the join gives the corresponding target. Without a change each opposite seed equals λr y.y U_F by unfolding. So from this target, changing all remaining opposite marks is **one** forward step, with X_{g+1} in P_F independently at each occurrence. Doing this from either target yields the same double reading, proving the diamond.

Consequently Γ-related classes have a common forward descendant. Tile a finite rectangle of steps by the diamond to join finite paths out of one source, then induct on zigzag length. No termination assumption is used. Two distinct normal forms cannot agree in Γ, since any step from a normal form reads at that normal form with no surviving marks.

Even a class **without** a normal form cannot become equal to one. This stronger assertion needs a reverse implication. Suppose H X has normal form N for a single replacement U_F ↝ X. Apply [C013](../research/claims/C013.md) at this collision. Its proof needs two seeds absent at the endpoint, which holds at N for both tags. Explicitly take the binary M and n of [C012](../research/claims/C012.md) with M(w,U_F) = Fⁿ w = M(U_F,w) on closed w. Take P on the chosen history with Fⁿ P = X. Now H M(P,U_F) and H M(U_F,P) both reach N. As in C013, cut the marked calls on the two paths, at a common power k, to get

    H M(P,Fᵏ z) = N = H M(Fᵏ z,P)         with z free.

Indeed at the cuts every marked seed was gone and a call cut at generation k−1 gives Fᵏ z. Take P = Fᵏ b farther along the same history. [Perpendicularity](../research/claims/C005.md) on H M(Fᵏ x,Fᵏ y) now gives N at every closed pair, in particular at x = y = U_F. This proves H U_F = N. For a parallel step change one entry at a time. Induct along a zigzag.

### Cancelling a list

For **any** normal-generator list C of [A123 §2](finite-without-return.md#2-normal-generators), with printed pairs (Pₖ,Qₖ), write E for the least equivalence containing Γ and the pairs. There is no application closure required on these extra pairs. Then for closed x,y

    C x = C y in Γ     iff     x E y.                                     (8)

The right-to-left direction follows from congruence and realization of each link in β. For necessity use the indicator w of any E-class. Score a finished forest under its outer λa by adding w of each closed payload and subtracting w(Pₖ) for each child attached at level k. The [A123 reading](finite-without-return.md#reading-a-finished-forest) gives the same score for β-equal such abstractions. The score at C x is w(x).

Suppose a forward step starts at a class with such a representative. Join its tagged source to the representative and continue to a finished forest by cofinality. All surviving seeds lie in payloads. They are **closed redexes**, whereas the redexes outside payloads use the free a of the generators when viewed at those redexes, and the generators and indices themselves are normal. Reading the marks as above changes only payloads, keeps them closed, and changes each within its Γ-class. Hence the target still has a finished representative with the same score. Importantly it need not be in the range of C.

If C x and C y agree in Γ, follow forward paths to their common descendant. The score propagates on both paths and is well-defined at that descendant. Thus w(x) = w(y). Take the class of x. This proves (8). Compare [Passive recursion §1](passive-recursion.md#1-a-classifier-that-contracts-in-every-theory), where arbitrary equations between zeros were used instead. Here the changed answers may reach abstractions. We have made no claim for arbitrary theories.

### Consequences for the count

Take the family of **all** F with the indicated two-tag collision, using all periodic classes for P_F. This gives one computably enumerable Γ, by enumeration of finite proofs of the collision, returns and congruence. It is proper by normal separation. Every finite-count F occurs in this family by A137 §2. So any observer of any two periodic classes at the same such F has Γ-equal values.

Every list printing only β-equal pairs is injective in Γ by (8). Thus any finite composition of these lists cancels in Γ. We can also include maps with an extra field ⟨P(y),J y⟩ by second projection. In particular if one closed observer at periodic points of F returns Jⁿ u and Jⁿ v with u,v distinct closed normal forms, **F has countably infinitely many closed fixed classes**. The two tagged answers of F must already differ. This proof also works at any two points on complete histories by choosing that larger family of right sides, without requiring a computable enumeration of the histories. Divergent observations and divergent solutions are allowed.

In §5 even the extra field therefore cannot save the construction. More generally all the payloads obtained from such observations at finite count must lie in a single Γ-class, and a single normal payload forces every one to be β-equal to it.

**Next question.** At one F of finite count with two distinct fixed answers, work with only its fixed answers on the right. Two of them have a common forward successor by the diamond. Can the simultaneous changes be arranged to give a *fixed* new class? Applying F to the successor gives another successor since both sources are fixed, but the diamond by itself gives no equality between these results. No finite count above one has been obtained or ruled out.
