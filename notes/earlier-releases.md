# A short proof can move an entire stage

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7816541659) · [Stage](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7816606243) · [Depths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7816714662) · [Guard](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7816822247) · [Review](../reviews/earlier-releases.md)

Can a proof use an arbitrarily late output if **no proof of fixedness of an output needs a later link**? Yes. At a repetition of one finite comparison the very first different choice of a shortest display can be at an address beyond every computable bound from the original terms and proof. The source proof exposes no numerical trial. Even making every read traverse its whole address does not prevent this.

This is an obstruction to ordering the uses of [the printer](gate-intervals.md#6-an-instruction-usable-before-separation) by the supports of the supplied proofs. It removes the dependence on the next link in [Delayed register](delayed-register.md), which cost so much in [Proof order](proof-order.md) and [Shared endpoint](shared-endpoint.md). It applies to a new single list, with ordinary normal generators and no additional stage arguments. The positive test here explicitly allows a power of the protected point. This does **not** prove that any of the proposed negative tests would release it. [TLCA 25](../research/problem.md) is open.

## 1. Statement

Given any machine on one input and integer u ≥ 5 we effectively construct a closed operator F with the following properties in pure β.

* Every printed endpoint is fixed by a uniform finite proof using just the decision at its own address and elementary reductions. Even a proof that it equals the default S uses at most its **own** link. There is a second specified fixed term P and a family T of fixed terms with an arbitrary closed tag v, each with a given comparison.
* If the first successful test is at k ≥ 1, then P = S. The minimum display depth over installed prints is uk. From T it is **2k+2**, attained by taking 2k+1 continuations then selecting address k. These two numbers of choices are forced on every shortest path. The gap can be arbitrarily large.
* Repeating the specified comparison by projection exposes arbitrarily many addresses in individual fields. Restarting the search from any projected continuation still gives minimum 2k+2. In contrast, after s transfers, 0 ≤ s ≤ 2k+1, the **original** shortest path can be followed to a terminal behind u min(s,k) further layers.
* If the machine runs forever there is no display from T. Consequently no total computable function on the constructed inputs, including their comparisons and any prescribed finite prefixes of the auxiliary proofs, can bound the affirmative address or the affirmative depth. Such a bound would decide halting by finite simulation.

Here a display follows any wrapper in a finished field, then repeats inside that payload, eventually reaching literal P by reduction. Depth counts the choices. Internal steps are unrestricted, also under binders. Surrounding names remain free. Only the displayed route must reach the terminal.

The basic operator has countably infinitely many fixed classes in both cases, even when P = S. There is also a version with count **one** on halting, where the restriction on the supports of the proofs is lifted only at addresses strictly past the first success (§5).

## 2. The list

Use [Delayed register §1](delayed-register.md#1-no-extra-stage-argument) with Scott addresses. We give the changes explicitly. All symbols are finite templates. Use application by juxtaposition, K,E for the first and second projections, I for identity and pair ⟨x,y⟩ = λc.c x y. Put

    zero = K,         s(n) = λb c.c n,         tⱼ = sʲ⁺¹(zero),       e(t) = t I (λ_.I).

So address j is the **positive** numeral for j+1. In particular e(s(n)) →* I even with n free. Under the field binder a, at parameters p,q put

    G(t) = q p q a t,            H(t,x,v) = p p q a t (a x) v,
    B[x] = λa.H(t₀,x,G(t₀)),                              F = λx.B[x].

The closed generators f,g installing p,q are given by

    f = λp q a t w v.p p q a t (a V(t)) ((p p q a (s(t)) w (G(s(t)))) v),
    g = λp q a t.H(s(t),U(t),G(s(t))) G(t).

The right sides in V,U use the free parameters before installation. Thus the six head steps at a stage place V at its index and move the old wrapper into its new first child. Four steps at a terminal append U. In particular B[V(tⱼ)] = B[U(tⱼ)] by moving the old wrapper through j preceding fronts then using a front and a back on opposite sides. This is the link at j.

### The two decisions

Use

    Q = λe.e I e,       D = λi r a.i p p q a t₀ (a (i Q r)) (i q p q a t₀),
    P = Q D,           L = λl v.B[l l v],          S = L L I,
    Z₀ = λb c x.⟨x,b b c (c x)⟩,     Z(x) = Z₀ Z₀ F x,     z = Z(P).

Thus P →* B[P] by six contractions and S →* B[S] by two. Also Z(x) →* ⟨x,Z(F x)⟩. Define

    h = λh r b.b (h h (r E)) (r K),
    read(w,y) = e(w) N(w) K (e(w) h h y) E,
    M = λy t.test(t) (λw.read(w,y)) (λw.e(w) L L I) t,      A(t,y) = M y t,
    R = λt i.i M (i Z₀ Z₀ F (i Q D)) t,
    V(t) = e(t) R t I,                  U(t) = e(t) L L I.

At tⱼ, test gives K just if j ≥ 1 and the machine first stops at step j−1, and E otherwise. N(tⱼ) yields λc b.b c … c with uj copies of c. Thus read skips uj cells and selects the next entry, starting at entry zero. Both tests are effective bounded calculations on Scott input. They may be written normal at a free index, since one can guard any application by e(t), which is neutral there and reduces to I on all supplied numerals. In particular f,g,D are normal after installing the parameters where applicable.

Now U(tⱼ) →* S and V(tⱼ) →* A(tⱼ,z). At j ≠ k, or always if there is no success, the latter gives S. At k it gives F to the power uk on P. This proves fixedness of each print without a link. At k the single link gives P = S. This also gives all the advertised proofs to S. These proofs include genuine reductions from the original raw prints. There is no uniform bound on the running time needed to prepare a particular output.

### A stage stored as an argument

Define the following at the installed parameters, with the field name a bound as indicated.

    r₀ = λa n x.H(s(n),x,G(s(n))),
    Φ(r,y) = λa n x.H(s(n), A(s(n),y), (r a (s(n)) x) G(s(n))).

For r an abstraction on three arguments write Φ′(r,y) for the result of the three substitutions in the child. We have

    r₀ →* Φ′(r₀,z) ←* Φ(r₀,z).                                       (1)

On the left take one front and open V(s(n)) to A(s(n),z) using e(s(n)) →* I, **without inspecting n**. The right arm is just substitution. No numerical test was performed.

Use the notation J(y) = ⟨P,y⟩, W₀ = z and Wᵢ the first i cells P,B[P],…,Bⁱ⁻¹[P] followed by Z(Bⁱ[P]). Then

    Wᵢ →* Wᵢ₊ᵤ ←* Jᵘ(Wᵢ).                                             (2)

Expose u new cells on the left and contract the newly created F applications in the tail after each exposure. On the right open the prepended entries zero through u−1 times. Open P inside each old entry and the tail u times. In these formulas only the indicated openings are performed. Put

    b(v) = λx y l.x y l v,
    d = λd r y b a.r a zero (d d Φ(r,y) (Jᵘ(y)) b),
    T(r,y,v) = d d r y b(v),                T = T(r₀,z,v).

The tag is arbitrary, possibly divergent. Take a path α from T by exposing the field and the three substitutions of r₀, then taking the right arms of (1) and (2) in the continuation. For β take both left arms in the initial arguments of T. This gives the literal comparison

    T →* B[T(Φ′(r₀,z),Wᵤ,v)] ←* B[T].

Thus T is fixed. The field here has **only the old wrapper**.

## 3. Which addresses appear under repetition?

First follow T without doing the joins. After l continuations the stream is Jᵘˡ(z), the stage is built by l uses of Φ′ and there are l available fronts. At index j < l the original inserted payload is

    A(tⱼ,Jᵘʰ(z)),                         h = l−j−1.                    (3)

Indeed at the next step a new front is placed at zero, the old stage occurs at the successor and each previous front therefore moves one address higher. Its stored stream remains unchanged.

Now put R₀ = r₀, Rᵢ₊₁ = Φ′(Rᵢ,Wᵤᵢ). Repeating the comparison by [residual squares](gate-intervals.md#6-an-instruction-usable-before-separation) gives exactly

    Tᵢ = T(Rᵢ,Wᵤᵢ,v).

Here is the verification that arbitrary extra expansions are unnecessary. Start with the identity reduction from T. Given the accumulated reduction to Tᵢ, project α over it. In the exposed field the three substitutions now use Rᵢ and give i actual fronts. In the child they use Rᵢ again, in Φ with Wᵤᵢ, giving Rᵢ₊₁. Each previous reduction in the stored stage is copied under both substitutions. No part of it consumes the three outer binders. In the stream, the right arm at zero of (2) opens the P in Z(P) u times. Projecting it over exposure of ui cells does those openings at every copy of that P, including the one left in the tail. The initial u prepended entries are independent. Thus the projected arm is exactly the right arm at i of (2). Conversely the accumulated stream exposures project to the same exposures on the shifted tail, with the F applications contracted there. This verifies the induction, since the next accumulated path prepends β to the projected work on the child. It works for the specified paths even though other joins are possible.

After s such transfers, restart by direct unfolding of Tₛ. With d further continuations put l = s+d. At j < l, h = l−j−1, the stream in the stored slot is

    Wᵤₕ                            if h < s,
    J to the power u(h−s) on Wᵤₛ   if h ≥ s.                           (4)

This follows from the recurrence for R and (3). In particular the earlier untransferred J entries and the projected W entries cannot be interchanged when measuring the depth.

## 4. Minimum over arbitrary reductions

We justify reading the indicated slots even when reductions already occurred inside the supplied arguments. We use the [field and reader argument](delayed-register.md#3-shortest-depth) with the following details.

* At a pending T call the final argument is b(v) up to reductions of v. It cannot become D by the arity of the rigid head in its body. Thus it cannot reach P before the field binder. After four head steps the binder stays. Beneath it the application of the stored stage has three, two or one pending operands until the first literal six-operand stage is exposed. By [exact head factorization](../formal/FrontierResearch/WeakHead.lean#L284) a finished six-operand target requires all three substitutions. A stored child applied to a tail cannot consume that tail, since the child has no abstraction reduct. Continue on the child in its own right. This argument applies also to a chain of Φ expressions before doing the inner substitutions.
* Ordinary stages cycle through arities six down to one. At a completed block the two last arguments reduce independently. Terminal expansion is compulsory against a nonempty tail, whose operator has no abstraction reduct. Induction on the smaller finished stages and tails therefore gives just the slots of (4), the continuation and fresh prints. Work already done inside a register can be replayed after substitution. In particular full development or any specific evaluation order is unnecessary here.
* In V and U the last I persists up to the final application of R or the installation of the S call. In A the Scott address stays last through selection with the two branches treated as fresh variables. It cannot become D. In the reader, E stays pending until the count and the K selections are resolved. To check the count, run the head path with fresh variables for the two inputs of the resulting numeral. Its head is the second with the required number of operands each reducing to the first. The K tests select tail calls and the final E selects the current head by I. The pending pair selectors are K or E, and the discarded tail in the head projection has a pair reduct. None can become D. The intermediate I applied to a projection has operator different from Q. These are the [reader stops](certified-histories.md#3-exact-depths), with e(w) guards reducing to I. The initial guarded Q D may of course give P in the selected cell itself.

Suppose k exists. Among the raw prints and S the minimum is uk. At k this is attained by selecting old inputs in the read result. The F applications waiting to expose these fields have last argument a power on P with a field reduct, incompatible with the normal D. No earlier departure at any layer helps, since it would give a shorter path from the same collection. With no k every first choice would require a shorter display in that collection.

Starting from Tₛ, leaving via a fresh print costs at least 1+uk. An installed slot other than k in (4) yields S. To take k after d continuations set h by

    s+d = h+k+1.

The read at k finds uk layers when h < s. Otherwise it skips u(h−s) prepended entries if available before reading in Wᵤₛ. Each further skip in that stream adds one layer, including in the unexposed tail. If more than uk entries were prepended, the selected one is P. Thus before any fresh departure we need and can achieve

    d+1 + max(uk − u max(h−s,0), 0).                                  (5)

This is at least 2k+2, with equality precisely at h = s+k, d = 2k+1. Indeed h ≤ s costs at least uk+1. For h ≥ s the expression decreases by u−1 per step up to s+k, then increases by one. This proves all the minima. If no test succeeds, (3)–(4) give no possible exit to P at any finite depth.

**Following the same choice.** For the original shortest choice take h = k and d = 2k+1−s. The transferred entry in (4) has u min(s,k) layers. Up to the creation of the slot the shifted reader passes over the remaining prepended entries, and the selected P gains u openings from (2) at each transfer. Once stored, that slot is carried without further changes to its stream. The reader uses the projections independently of the entries, so its reductions commute with these internal openings. Thus this is the transported terminal, even though a restarted shortest display would use a different occurrence after one transfer.

## 5. Counting the classes in these controls

**The basic list.** Even on success the map v ↦ T(r₀,z,v) is injective on closed β-classes. We give the descent since the instruction P = S alone says little about the count.

Allow the T calls reached by any finite number of direct continuations, with arbitrary tags. On the other side allow such a call with an inequivalent tag or one of the following terms.

* A stored slot (3), a fresh print, or S.
* Any remaining power on P in the read of such a slot, including P itself. Allow the initial guards on P from the raw register.

Take a smallest common reduct in these comparisons, if any. Before the first binder a T call has final argument b(v) up to internal reductions. Against another pending call this identifies the tags. Against the second group of terms the head stops in §4 exclude that final argument. In detail I, the Scott addresses, D and the projections are incompatible with the three binders and head arity of the tag. The other pending arguments in selection are discarded tails with a pair reduct, or current entries and projections to them (including the last argument at I (r K)) with a field reduct. These too cannot give b(v). After reaching P its only initial redex is Q D, with the intermediate argument D and then the field binder. The guards on P retain D last.

At a binder factor out the first fields. Follow the T continuation in the [unfinished comparison](ordered-links.md#2-actual-joins-including-unfinished-reductions). This gives a smaller common reduct with the next T call, an installed slot of the other stage, a fresh print, S, or the remaining power on P. Here are the details needed for a target which stops before the pending substitutions of §4.

* At a stored stage with fewer than three substitutions done the final operand is the continuation call. This operand has an abstraction reduct. At every ordinary stage stop the last operand is a tail with no abstraction reduct, also when it is the fresh terminal variable of the unfinished comparison. Thus the former can only match a corresponding pending stored stage. The last operands then give the strictly smaller common reduct directly. This applies also when comparing children after separating the permanent tail application.
* After all three substitutions we have the ordinary stage with possibly another stored stage in its tail. Each full front block preserves the continuation. With at least two arguments pending compare the wrapper and the tail separately. With only the tail pending open the two binders on a fresh terminal variable, compare the bodies and graft the separate tails, exactly as in the cited projection. In a tail comparison against a nonempty tail, G must finish its block by the operator test. For the field of P the initial extra I on the stage head must be removed since this would otherwise be a seven-argument stop against at most six. Its I on the terminal head does not alter the operator test, and the old payload is I Q D, included among the guarded versions above.

This proves the strict decrease at the given endpoint and hence injectivity. No normal form for either tag was used. Countability gives the upper bound.

**Optional change of count.** At j strictly past the first success add the data test of [Delayed register](delayed-register.md#1-no-extra-stage-argument), with every finite proof of fixedness tried at arbitrarily late indices. Use the same bounded simulation and effective program installation, converting Scott indices in the test. For a valid proof on Y return the result of the read at j from Z(Y), independently of the given stream. The decoder need only reduce to Y. All other new results are S. Now the proofs at such late addresses can use arbitrary links, but each accepted datum is fixed. The link gives Y = S, proving the full upper bound one on halting. With no first success the tag injection still works by the same proof. In particular unselected branches are discarded before the last address is consumed.

The computation in (1) does not depend on either test. The display proof still holds. All new successful outputs expose at least uj layers on the old path before reaching Y. The argument of a pending F application is convertible to a fixed term with a field reduct and cannot give D. Any departure from the old path would have reached another raw print. This proves the same minimum over outputs, hence also the same minimum at T.

## 6. Making the address test strict

There is no need to expose the reader at a free predecessor. For the following version use a completely free address t. Put

    δ = λd t.t I (λn.d d n),        g₀(t) = e(t) δ δ t,
    C = λp q a t w v.I,             j₀ = p C I I I I I,
    R = λt i.i M (j₀ Z₀ Z₀ F (j₀ Q D)) t,         V(t) = g₀(t) R t I.

All other generator data are as before. In the f template p is a variable, keeping j₀ normal. After installation j₀ →* I since f applied to C eventually has head C with six arguments. The outer guard stays neutral at free t and traverses the entire Scott spine on the head path at every supplied closed index. Nevertheless inside R we may obtain z by working at j₀ before traversing any address.

Take r₀ = λa t x.H(t,x,G(t)), start T's stage at t₀ instead of zero and put

    V(t,y) = g₀(t) (λt i.i M y t) t I,
    Φ(r,y) = λa t x.H(t,V(t,y),(r a (s(t)) x) G(t)).

Equation (1) holds by opening just the two j₀ expressions and applying the identities under the link binders. Now (3)–(4) use V(tⱼ,y) in place of A(tⱼ,y). The additional head steps always have last argument I until supplying the link binders. The extra guard on the initial P retains last argument D. Thus the comparisons, counts and depths are unchanged. Nothing here switches on an unrevealed address. The hidden work takes place in a separate argument of the application.

## 7. Limit and next test

Freeze the proposed proof order based on the numerical trials appearing in the original comparison or its finite auxiliary proofs. An expansion with the address **free** can be moved under successively more substitutions on every repetition, and can carry a separately advancing register. Even though the eventual output is fixed for elementary reasons, the particular slot receiving a shortest display can change its effective address by an uncomputable amount across this family.

Both versions allow the stream to be reached inside the raw print before the address is determined. They do not cover a print with a free address whose entire list of operands is normal and protected until activation. Can a change of presentation of such a print still store a premature opening that matters after substitution? The upper-bound problem for any resulting schedule would still require an instruction applying to **every** unwanted closed solution.
