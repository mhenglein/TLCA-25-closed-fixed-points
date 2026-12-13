# Two fixed points and changes in a common reduct

13 December 2026 · TLCA-25-fixed-descent · [issue 71](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/71) · base 897d3d3b0372f5d47150857e01dcd9bf8894c05b

## Route before the checks

Take [Q001](../research/questions/Q001.md) in pure β. Keep the closed solutions untyped. Suppose X,Y are two solutions, with different β-classes. Use the tagged points of [C004](../research/claims/C004.md) and the two substitutions in [C012](../research/claims/C012.md). At a collision, insert X on the left axis and Y on the right axis. Follow each *other* marked seed into any desired representative of X or Y by confluence. Cut these two histories separately. Compare the mixed result from both sides. Seek conditions under which it cannot have a common reduct. Test the difference between a new copy of a closed term and a descendant of a marked site.

Check the proposed criterion on a protected use of a bound variable with an arbitrary closed generator alongside. Try the stronger claim that any two inequivalent solutions suffice. Test [C022](../research/claims/C022.md) on the actual canonical tags. Separate this from the effect of applying a compiler, which can change the family of solutions under test. Check the constant and identity cases and the order-three transfer. Prove the stable implications in a separate Lean module and test literal endpoints independently. Bounded failures are UNKNOWN. Keep the general claim open unless every case is covered.

## Result

**Q001 stays open.** A collision forces the same changed value to be reachable from two given fixed points. This gives a test for infinitely many classes using both points. It works even with arbitrary closed terms hidden behind Ω. Distinctness alone does not make the test succeed.

There is a stronger obstruction to deriving [C019](../research/claims/C019.md) from [C006](../research/claims/C006.md). The very function in C022 has two distinct fixed classes. Every representative of every fixed class generates every closed term and is nonrecurrent. Every specified marker from a single universal sequence eventually becomes unavoidable. Still, strict decrease fails for **every pair of different C019 tags**. This is a failure of a proposed sufficient hypothesis, consistent with the theorem in C019. C022 itself has infinitely many classes.

All terms are finite, untyped and closed except where free variables are displayed. Work up to renaming of bound variables. Use fresh names and capture-free substitution. Application associates to the left. Write →* for a finite sequence of zero or more β-steps anywhere, including under λ. Write =β for β-conversion. Each variable, application and binder counts as one node. No η-rule is used.

## Two changes to one value

**Checked in [Bridge.lean](../formal/FrontierResearch/FixedDescent/Bridge.lean).** Use [C003](../research/claims/C003.md) and C004. Let P₀ be the closed normal decoder `run` and Q₀ the closed normal `dataTerm (compile F)`. Put

    I = λx.x                    K = λu v.u
    Ω = (λx.x x)(λx.x x)        B(z) = λy.y z
    A(z) = λp.B(z)              wᵢ = λz.z(z(…z))     (i+1 copies of z)
    Vᵢ = λu p y.y (u u wᵢ P₀ Q₀)
    Rᵢ(F) = Vᵢ Vᵢ               Sᵢ(F) = Rᵢ(F) wᵢ P₀ Q₀.

Here B(z) P₀ Q₀ =β F z. In particular Rᵢ(F) → A(Sᵢ(F)) and each Sᵢ(F) is fixed. A **change** at i with value Y replaces any subset of literal copies of Rᵢ(F) by A(Y) simultaneously. This includes the empty subset. Each half Vᵢ is normal, so occurrences are disjoint. The changes are separate from β-reduction.

For fixed X,Y and arbitrary closed H take **any** representatives P =β H X, Q =β H Y. Say that a bridge exists at (i,j) if we can

1. Reduce P,Q independently to P′,Q′.
2. Change P′ at j with Y, and Q′ at i with X.
3. Reduce the two results to one and the same term.

**Theorem.** If i ≠ j and Sᵢ(F) =β Sⱼ(F), a bridge exists. In fact there is a single β-value Z and reducts of P,Q such that, from **every** further reduct on either side, a change on that side yields Z up to β. Conversely, a single bridge gives this persistent version, without assuming a collision. The theorem does not assert that Z is fixed or bound the size of a join.

**Proof.** The two substitutions in C012 give one open term v and one n with

    v(t,Sⱼ) =β Fⁿ t =β v(Sᵢ,t)

for all closed t. Thus H(v(X,Sⱼ)) =β P and H(v(Sᵢ,Y)) =β Q. Use confluence to join each expression with its representative. On the first side mark just the seeds coming from the second slot. On the second side mark those from the first slot. Follow each history through its join and any further reduction.

Here is the replay argument. A step outside a marked seed copies, keeps or erases its marks by substitution. A step touching the inside can only unfold the root, leaving the recursive seed marked. Assign A(Y) to every marked generation on the first side. An unfolding respects this assignment since A(Y) wⱼ P₀ Q₀ =β F Y =β Y. The other side uses A(X) in the same way. This is `Track.red` followed by `changeTrack`. Each marked occurrence at the end is literal. Extra copies made elsewhere need not be changed. Both replays give H(v(X,Y)) up to β. This proves `collision`.

Conversely abstract the selected sites of one successful change by writing A(t) there with fresh t. Filling t with Sᵢ recovers the unchanged value up to β. Filling with the chosen fixed point gives the changed term. Apply the same replay after joining the first filling with the original representative. This proves `oneChange`. Apply it to each side with the given common reduct as Z. The reverse direction uses the two starting reducts themselves and confluence (`endpointIff`).

Consequently a pair X,Y and an H,P,Q excluding bridges at all distinct indices of any infinite subsequence give pairwise inequivalent fixed points Sᵢ on it (`separate`). Even one orientation per unordered pair suffices by symmetry of the collision hypothesis.

### Boundary tests

* For F = λx.I every solution is convertible to I. Equal observed classes always admit the two empty changes (`same`).
* For F = H = I take X = I and Y = λz.z z as their own representatives. Neither normal form permits a nonempty change. They cannot join (`identityNoBridge`).
* Still for identity, take X = Sⱼ(I), Y = I. The first point can change its own seed, and the second needs no change. Yet they are inequivalent. Otherwise replaying Sⱼ(I) =β I with λz.z z would require a change on I producing that other normal form (`identityHasBridge`).
* More generally, if X =β Sⱼ(F), the context H(t) itself gives a bridge for every fixed Y and every i. Replay the first side with Y and leave the second side alone. This holds for any P,Q. In a hypothetical two-class example where a tag pair collides at X, this direction of the test imposes no restriction. Interchanging the two solutions also admits the same argument at a collision. The identity examples disprove any inference from mere inequivalence to absence of a bridge.

## A family with a protected variable

**Ordinary proof.** For arbitrary closed W set

    F = λx a.Ω (W x) (x (K a))
    D = λd b.Ω (W (d d)) (d d (K b))        X = D D
    E = λe.Ω (W (λa.e e)) (e e)             Y = λa.E E.

The same proof permits a constant side term U literally in place of each application of W. We have X → λa.Ω (W X) (X (K a)), E E → Ω (W Y) (E E), and Y (K a) → E E. Thus X,Y are fixed. Take H = I, P the displayed exposed abstraction for X and Q = Y.

Open the outer binder at a fresh variable a. The body on the right has no free a, even after any reductions, changes and further reductions. Each replacement is closed. On the left a persists through all those operations. The following grammar proves this for arbitrary paths.

* Lₐ is generated by a, K l and λv.l for l in Lₐ, with v fresh and unused. Distinguish the occurrence of a reached by following l in each constructor down to the leaf. Every member contains that free a. This set is closed under reduction, including K l → λv.l.
* A head D′ has the form λd b.Ω A (d d s) for arbitrary A and s in Lᵦ. The side A may use local variables. D′ is closed under reduction in the sense of this grammar, since d is a variable and Ω only repeats itself.
* Tₐ is generated by D₁ D₂ l, Ω A t, and (λb.u) l. Here the two heads are independently of the form D′, l is in Lₐ, t is in Tₐ, u is in Tᵦ, b is fresh for l, and A is arbitrary. All terms in Tₐ are applications. Follow l, t and l respectively in the three cases and then the same prescription recursively to a distinguished free a. Occurrences inside the arbitrary sides do not count.

Substitution of l in Lₐ for b carries Lᵦ into Lₐ and Tᵦ into Tₐ. This follows by structural induction. Rename inner binders first. Their protected arguments stay unchanged, while arbitrary sides may change freely. Now check closure under one step. A head contraction in D₁ D₂ l gives (λb.Ω A′ (D₂ D₂ s)) l, a pending application of the third kind. Contracting a pending application uses the substitution fact. Steps under its binder use the induction hypothesis on u. In Ω A t the head never becomes a binder. All remaining steps are inside the stated components. When a pending binder fires, follow the copy of l substituted for the distinguished b of its body. In all other steps the same protected branch remains. Thus reductions below pending binders before any application fires are covered as well.

In the exact [seed syntax](../formal/FrontierResearch/BohmSeed.lean#L41), every Rᵢ has two identical normal three-binder halves up to renaming. It cannot occur in an L term, since the only redex roots there have K as operator. In T no occurrence can cover the protected path. Each whole T term has a free variable. A subapplication D₁ D₂ has two-binder halves, Ω has one-binder halves, and Ω A has an application as operator. Inside D′ the only other protected applications are variable-headed, inside L, or headed by Ω. A pending λb.u has one leading binder since u is an application. Hence every selected occurrence lies in an arbitrary side. Replacing any subset there by closed terms preserves the grammar, including after reductions that introduced fresh copies. The exposed left body belongs to Tₐ. The two changed abstractions cannot have a common reduct, because their opened bodies disagree on the presence of a at every endpoint.

This excludes every endpoint in `Bridge.endpointIff`, whatever the two subsets and the reductions before and after their replacement. By `Bridge.separate` with the identity index sequence, **all** Sᵢ(F) are pairwise inequivalent. This holds with no assumption about W or U. The two solutions distinguish a use of an argument arbitrarily far inside a reduct, even when the visible head stays stuck.

### Strong generation controls

Use the literal version Fᵤ = λx a.Ω U (x (K a)). Choose U to be a smallest reduct of the generator in [C007](../research/claims/C007.md). Every reduct of U has size at least |U|, generates every closed term and is nonrecurrent. Fᵤ is not injective. The inputs Ω and λq.Ω q cannot join, yet their images agree by one contraction under the binder. Every fixed X is convertible to λa.Ω U (X (K a)). Each reduct has the form λa.Ω U′ T′ with U →* U′. Only Ω's self-loop and the two argument reductions can occur inside the body. Confluence gives universal generation for X via a common reduct. If X were recurrent, a common reduct would return to X, so X itself has this form. Choose a reduct U″ of U′ with no return to U′. Reduce just this component. A return to X would project to U″ →* U′ in the unchanged Ω-headed application, which is impossible. This applies to every representative. All fixed points have identical finite views as in C004, a leading λ with no possible visible head in its body.

Even the uniform necessary test in [C014](../research/claims/C014.md) holds at threshold one. Suppose H varies, meaning that for every k the map t ↦ H(Fᵤᵏ t) takes at least two β-values on closed inputs. For n ≥ 1 and arbitrary input t choose the exposed representative H(λa.Ω U ((Fᵤⁿ⁻¹ t) (K a))). Mark the whole body under λa.

**Block lemma.** Replace this marked body by a fresh inert symbol •. In a realization of a term with these symbols, each • stands independently for Ω U′ T with U →* U′ and T arbitrary in the local context. Think of the symbol as a placeholder, never as an extra operator of the calculus. For any finite path from a realization, one obtains a path of the surrounding terms with symbols. The endpoint of the original path realizes its final surrounding term. Moreover, **every** initial realization can follow the surrounding path to some realization of that same final term.

For one step inside a block, the surrounding term stays unchanged. The result is still a block by the Ω head and closure of U′ under further reduction. For a step outside all blocks, a λ used as the operator of a redex cannot be a block, since no block exposes λ. So the redex is present in the surrounding term and in every realization. Contract it in each. Realization is preserved by substitution, by induction on the body. At a symbol, substitution may affect T but cannot affect the closed Ω and U′. At an ordinary variable, substitution can introduce any number of copies of realized subterms across the body, including none. At applications and fresh binders apply the induction hypotheses. This also handles a copied block absorbed into another block during substitution. Iteration proves the lemma for all finite paths, including steps in H and under binders.

If the final surrounding term has no symbols, the endpoint is identical for all initial inputs. That contradicts variation at depth n. Thus every reduct **of the exposed representative** has a generating component. Any other representative, including one reached before exposure, joins it by confluence and hence generates every closed term. This includes t = Ω and works for all varying H at the same n.

### Unbounded failure of the all-input size hypothesis

Keep the same Fᵤ and U. Take closed normal Q of any available size greater than one and normal closed M with |M| ≥ |Ω| + |U| + |Q|. Define

    E_Q = λe v.Ω U (e e Q)       T = E_Q E_Q
    Z = λa.T (a M)              R = λa.Ω U (T a).

For any argument z, T z →* Ω U (T Q) in two head steps, erasing z. Thus Z and R join at λa.Ω U (Ω U (T Q)). Substituting Z in the body of Fᵤ gives λa.Ω U (Z (K a)) →* R because K a M →* a. Hence Z is fixed and R is a common output reduct for the pair Z,Z.

The **minimum** size of a reduct of Z is |λa.Ω U (T Q)| = |R| + |Q| − 1. For detail, allow each E_Q its own reduct of U. Every reduct of the resulting T Q has size at least |T Q|. Induct on the number of steps, uniformly over these choices. Before the two heads interact, only the U components and the self-loop Ω can move. The argument Q is normal. After interaction one has (λv.Ω U′ (T′ Q)) Q with T′ made from the second head. In particular T′ Q is a reduct of T Q by reducing the U components in its two copies independently. Until the unused binder fires, and also after it fires, the body keeps Ω and a reduct of U′ and a reduct of T′ Q. This decomposition persists under the pending λv because v is absent and Ω never exposes a λ. The last argument has the claimed lower bound by induction on the shorter remaining path, even for steps taken under λv. This proves the subsidiary bound. For T (a M) the same split applies. Before interaction the normal argument a M is large enough by the choice of M. After interaction use the subsidiary bound, including at pending applications. Two head steps attain equality. Thus no common input reduct is even as small as R. The gap is unbounded.

This refutes the **all-input** premise for this family. Equal inputs are included in it. Distinct fixed classes themselves can never have common output reducts, by fixedness. Failure on distinct C019 tag indices needs a different argument, given below.

### Observations and the order-three version

**Ordinary proof.** The block argument also excludes recurrence of **any** representative W of H(Fᵤⁿ t) under the same variation assumption. Before joining W, reduce the U component far enough that all its further reducts exceed |W|. This is possible by the successive last arguments in [C007's generator proof](../formal/FrontierResearch/AllPoints.lean#L118). Each layer adds a proper enclosing subterm, layers cannot decrease and one can always add another. Every surviving block descends from this advanced block. A common reduct could not return to W. This argument does not infer nonrecurrence from generation.

In particular no varying observation of a fixed point passes either sufficient test of [C008](../research/claims/C008.md). If a finite tuple of fixed points gave an exceptional output while another tuple gave a different class, change one coordinate at a time. At the first different class the preceding tuple still has the exceptional output. Freezing the other coordinates gives the forbidden unary observation. Also no point in the image of every iterate can give an exceptional output under a varying H, which covers the corresponding test of [C013](../research/claims/C013.md). Noninjectivity rules out a left inverse and the stable address in [C009](../research/claims/C009.md), since a stable address projects a common reduct to a common reduct of the inputs.

Now use [A037](../research/approaches/A037.md), in the order-three setting of [C023](../research/claims/C023.md). Choose its tree with the additional property P₀ →* Fᵤ. Here P₀ is local to this paragraph. Use [`Generator.compileRed`](../formal/FrontierResearch/Generator.lean#L38), replace I leaves by S K K and put S K K around the whole tree. These steps allow forward recovery. In the open tree P(a,h,k), application is represented by a, S by h (λl r u.a (a l u) (a r u)), and K by k. Substituting I,I,K gives P₀. Reduce each introduced I application to recover the tree, then Fᵤ. Write

    G = λx t a h k.t (x P(a,h,k) I I K)
    L(X) = X P₀ I I K
    J(Z) = λt a h k.t (P(a,h,k) Z).

The A037 maps give L(G X) =β Fᵤ(L(X)), G(J(Z)) =β J(Fᵤ Z), G² X =β J(L(X)) and L(J(Z)) =β Fᵤ² Z. Thus they account for all fixed classes. Only G is typed. It is normal, uses x once and has one unused binder. Three consequences follow.

1. Take J(X),J(Y) for the protected pair. Use H = λx.L(x) and the original P,Q from the two-point test. Its grammar excludes **every** three-binder seed of the stated form, including Rᵢ(G). Thus even the specific Sᵢ(G) are pairwise inequivalent.
2. If H varies on G then H after J varies on Fᵤ. Otherwise constancy at depth n for the latter would imply constancy at depth n+2 for the former by Gⁿ⁺² X =β J(Fᵤⁿ(L(X))). Every varying observation again gives only nonrecurrent universal representatives from depth three on. This also covers all fixed points by taking identity, since the two classes remain distinct.
3. In J(Z) only Z can reduce, since P has variable head and is normal. In the output body of G at J(Z), four contractions inside give J(P₀ Z), which reduces to J(R) by **forward** recovery and the previous calculation. The extra syntax of J adds the same fixed size on both sides. The unbounded lower bound therefore survives verbatim, on the literal normal function G. No claim about collapse of the C019 tags of G follows.

As checks, the same maps for identity transfer every closed class. For λx.I the only fixed class after transfer is J(I). For C022 they transfer the infinitely many classes. They also preserve the two properties of every fixed representative proved below, by the fixed syntax of J and confluence. The bijection alone says nothing about which fixed classes arise from fixed point combinators.

## What survives an erasure

**Ordinary counterexample.** Take the normal half V of R = R₂(I). Define

    M = (I V) V
    L = λu c.(λk.u u M) c.

There is a four-step loop

    L L R → (λc.(λk.L L M) c) R → (λk.L L M) R → L L M → L L R.

The original seed is erased. Replacing its site by a free variable gives exactly the same third endpoint. L L M contains no R. Its next step creates a new R. Thus a count of literal copies, or the option to ask for another copy, cannot establish descent of one history. The loop itself is a solution for identity. More generally, from any solution whose every reduct is a universal generator, generate the closed subterm (λz.I) R. Erase that particular copy and repeat in the resulting reduct. There may be other copies elsewhere.

### A necessary condition with a surviving history

**Checked in [Live.lean](../formal/FrontierResearch/FixedDescent/Live.lean).** Here the program is P = (λz.F) U₀ with the original C007 generator U₀, so P =β F. Compile P before discarding the padding. Each Rᵢ(P) can generate every closed term by C006 and C007 (`generates`). Say that a group of marks at i in W can recover the fixed points under H if replacing just those sites by A(Y) gives H Y up to β for **every** fixed Y of F. One group must work for all Y.

**Theorem.** If F has no infinite sequence of pairwise inequivalent fixed points, there is a fixed X and an unbounded set of indices J with this property. Choose any H, any W =β H X and any finite list from J. Some D with W →* D supports such groups for the entire list, as does every reduct of D. For distinct indices the groups are disjoint. Each test changes one group alone. If H X ≠β H Y, none of these groups can lose all its descendants along any continuation. For identity and at least two fixed classes choose Y outside the class of X.

**Proof.** A single class X contains Sᵢ(P) for unboundedly many i. Otherwise, after any selected index choose another above that class's last occurrence and above the previous index. Continuing gives an infinite sequence of distinct fixed classes (`repeated`). Take those i with Sᵢ(P) =β X for J. In H Sᵢ(P) the displayed seed in the argument works by A(Y) wᵢ P₀ Q₀ =β P Y =β Y, now with P's decoder data. Every further reduction transports the selected sites by `Track.red`. An unfolding still respects the same assignment. It never needs to designate an unrelated copy. Join the current endpoint successively with H Sᵢ(P) for the finite list, starting at W. All earlier groups can be transported to each new endpoint (`collect` and `necessary`).

The tracked term is a template with a variable for each marked generation. If a group disappears, this template is the plain term even when new literal copies occur. It could not yield H Y ≠β H X (`live`). Distinct indices have unequal seeds, and no seed has a redex in either half. They cannot occupy intersecting sites. This last disjointness observation uses the normal halves directly. Lean packages the histories separately at the same endpoint. No statement about the result of changing several groups together is needed.

There is an exact converse for **one** index. Such a direct group somewhere in the reducts of W exists exactly when W =β H Sᵢ(P) (`exactClass`). Indeed, take Y = Sᵢ(P). At each changed site A(Y) is already convertible to the original seed. Thus the group recovers H Sᵢ(P) without changing the β-class. Conversely confluence and transport suffice. This shows both the strength and the cost of the condition. It is a restriction on actual uses of the generated terms. Checking it in general already detects a class equality. An upper bound on the number of disjoint groups for **each** possible X, for some separating H at X and along arbitrarily late reducts, would suffice for infinitude. No such general bound has been shown.

## The C022 test

Distinguish three sequences. Sᵢ(F) compiles F. The following canonical sequence compiles a **single different program** independent of F. C019 uses yet another literal sequence.

### A universal sequence of fixed point combinators

**Checked in [CanonicalSeeds.lean](../formal/FrontierResearch/FixedDescent/CanonicalSeeds.lean).** Define

    T = λh f.f (h f)           P* = (λz.T) U₀
    Lᵢ = Sᵢ(P*)                rᵢ = Rᵢ(P*).

Each Lᵢ is a fixed point combinator, meaning Lᵢ f =β f (Lᵢ f) at a fresh free variable f. If H varies on F in the sense of C014 and W =β H (Lᵢ F), some reduct of W has rᵢ in **every** further reduct (`required`). Otherwise join the tracked expression with W and continue to an endpoint lacking rᵢ. All tracked occurrences are gone. By [`exactTransfer`](../formal/FrontierResearch/Recurrence.lean#L258) one finite cutoff n suffices to replay the history with arbitrary bottom λu.Z. The resulting value is H ((P*ⁿ⁺¹ (λu.Z)) F) =β H (Fⁿ⁺¹ Z) for every closed Z. This contradicts variation at n+1. Each rᵢ can generate U₀, so W generates every closed term. For constant F = λx.I the identity observation does not vary. All Lᵢ F equal I up to β and I avoids the markers (`constant`).

For the exact C of C022, all Lᵢ C are convertible to the same listed term E₀ = `entry (data m) 0` for a chooser m from C022. The markers rᵢ are indexed independently of this listing. Identity varies because C022 supplies two distinct escape points. Thus for each i one can advance E₀ to a term Dᵢ with rᵢ in every reduct.

There is even a version of the preceding group test at this one canonical class. Given any H, W =β H E₀ and any finite list of indices, join all the terms H (Lᵢ C) with W. Each marked history can recover H Y for **any** fixed Y of C, including an escape point. In this test allow the replacement to depend on generation depth. At depth d use the seed unfolded to depth n − d with bottom A(λu.Y), for n large enough to cover the finite history. Formally `finitePaint` uses `nest` with zero layers at n = d. On replay one gets H (Cⁿ⁺¹ Y) =β H Y. Every further finite reduction merely increases the allowed cutoff. Therefore if H distinguishes E₀ from Y each group must still have some tracked descendant (`Live.byDepthChoice`, `Live.collapsed` and `Live.live`). This defeats a bound based on arbitrary closed redirections or loss of all origins. It does **not** give the same direct replacement A(Y) at all depths or identify Sᵢ(C) with E₀.

### All fixed representatives of the actual C

**Checked in [Saturation.lean](../formal/FrontierResearch/FixedDescent/Saturation.lean).** For every fixed X of C, every representative, and every i, a reduct exists whose every further reduct contains rᵢ. This is a separate result from the canonical group test. It does not assert that all fixed points are canonical.

Use the [stage notation](../formal/FrontierResearch/Stages.lean#L144) of [C021](../research/claims/C021.md) with the exact [C022 data](../formal/FrontierResearch/Canonical.lean#L118). Write a for the open variable. A stage with entry M and tail R is `fAt k (a M) R`. An item at k is that stage with the standard tail `gAt k`. Closed terms under the binder are lifted implicitly. Fixedness and one exposure give X =β B(λa.item 0 X). One [complete block](../formal/FrontierResearch/Links.lean#L199) inside it gives

    B(λa.stage 0 E₀ ((item 1 X) (gAt 0))).

Advance E₀ to Dᵢ **before** taking a common reduct with X. To see why the resulting term cannot lose the marker, follow Dᵢ either as the current entry or as an entry in the tail. [`Payload.onLeft`](../formal/FrontierResearch/Payload.lean#L32) preserves this alternative across completed blocks, including when the entry moves into the tail. [`stageCases`](../formal/FrontierResearch/Stages.lean#L282) then covers arbitrary endpoints. Induct on the size of the exact endpoint, for stages and tails together.

* A visible current entry keeps a reduct of Dᵢ under a variable. It contains the closed seed.
* For a pending binder, open its body by the specified renaming `closeName`. The old entry now lies in the first tail item of a new stage. The renamed body is strictly smaller than the pending application. Renaming cannot manufacture a closed seed, even when two free names become one. Equality to the closed term reflects through renaming by induction on that term's syntax.
* In the tail case descend into the tail endpoint. A nonempty tail is an application whose first item cannot expose a λ. Its reduct still has independent item and tail reducts. Recurse into whichever side holds the entry, each strictly smaller.

The outer B and inner λ preserve these facts. Any further reduction from the join is covered. This proves `unavoidable`, with no restriction on how X was obtained. Apply it successively for a finite list if simultaneous presence is desired. Since rᵢ generates every term, X does too. If X were recurrent, choose i = |X|, so rᵢ is larger than X. A return to X from the retaining reduct would be impossible. This proves `allFixed`. The [`exampleExists`](../formal/FrontierResearch/FixedDescent/Saturation.lean#L154) theorem combines these facts with C022's canonical collapse and its infinitely many distinct escape points.

### Exact failure on distinct C019 states

**Checked in [Descent.lean](../formal/FrontierResearch/FixedDescent/Descent.lean).** For any two-binder function C = λx.O(x) with O starting in λ, put

    d(f) = λr t.f (r r t)       Yᵢ = λf.d(f) d(f) wᵢ
    V = λr t.O(r r t)          Xᵢ = V V wᵢ.

Two head contractions give the fixed point law under a fresh f. Thus Yᵢ is a fixed point combinator. Substitution of C followed by β under the binders gives Yᵢ C =β Xᵢ, the literal [C019 state](../formal/FrontierResearch/Shorten.lean#L35). For C022 these Xᵢ must all agree. For every i ≠ j there is consequently a common reduct R of O(Xᵢ),O(Xⱼ) for which **no** common reduct of Xᵢ,Xⱼ has fewer nodes. Indeed, if every common output reduct gave a smaller common input reduct, `Shorten.separate` would exclude that equality. Equivalently, minimize the common input size and use `Shorten.both`, which keeps the same endpoint. This is an existence proof. It gives no numeral for the minimum.

The Lean result `together` uses the same C for all the properties, including two distinct solutions. It makes no finiteness assumption. This rules out the proposed derivation of size descent from having two classes, universal generation and nonrecurrence, even with the rᵢ property. It leaves open implications that additionally use finiteness.

## Evidence and next question

The [finite checks](../experiments/fixed-descent/control.py) use de Bruijn indices and verify each tested step with an independent named substitution. No random inputs or external packages. The [recorded run](../results/fixed-descent/control.json) repeats the four-step erasure eight times. It checks every subset of literal R₂(I) sites in the two displayed constant-side representatives through depth four, with side (I V) V. This stress marker is for identity, not the compiled family. The searches visited 541 and 83 terms, giving 1,677 and 329 distinct endpoints after changes. For U = I the minimum-size checks through depth eight visited 88 terms for each of four tags. The gaps were 1, 5, 17 and 41. U = I tests the size argument alone. The per-search cap was 1,000 terms. Beyond the bounds, or if interrupted, search is UNKNOWN. Only the proofs address all paths.

From the repository root, with Python 3.12.5 and Lean 4.33.1, use a fresh output directory outside the checkout.

    python3.12 experiments/fixed-descent/control.py > "$out/control.json"
    cmp results/fixed-descent/control.json "$out/control.json"
    python3.12 experiments/fixed-descent/check_formal.py
    LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$out/base"

The [scoped audit](../experiments/fixed-descent/check_formal.py) builds the five modules, compares the axiom report for 68 named declarations including 50 theorems against the [stored report](../results/fixed-descent/axioms.txt), then replays each compiled module with `leanchecker`. The [original branch handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/71) records the separate checks. The combined inventory includes all 68 declarations and [E001](../experiments/records/E001.md) registers the finite checks as a diagnostic. The last command checks both. See [integration review](../reviews/A046.md). The ordinary arguments about the protected family, arbitrary gaps and order-three transfer have no Lean claim here.

**Next question.** Can one bound the number of disjoint groups with a uniform replacement at a candidate repeated class, using a second inequivalent solution and the same replacement at every generation? A proof would have to use more than loss of single marks or counts of regenerated terms. C022 already permits arbitrarily many disjoint groups with depth-dependent replacements. It remains unknown here whether Q001 has a finite counterexample. No priority claim.
