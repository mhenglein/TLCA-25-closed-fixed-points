# Free arguments that survive every reduction

14 December 2026 · [A137](../research/approaches/A137.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7708510502) · [Refinement](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7708902481) · [Lean](../formal/FrontierResearch/FiniteSections/Results.lean) · [Checks](../reviews/A137.md)

## 1. What would a closed representative require?

[Q001](../research/questions/Q001.md) is open. We give an obstruction for **any closed operator** and a finite test for the [A118](finite-interpolation.md) approach. All terms are finite, with no normalization assumptions. Equality is β-conversion. Substitution avoids capture, including under binders.

An open term E(z) with no other free variables **needs z** if every reduct contains z free. By confluence this is equivalent to having no conversion to a closed term. Say a set of closed fillings is **independent at E for W** if, at every reduct R of E, one can put an arbitrary member of the set at each free occurrence of z in R and always obtain the class W. Distinct occurrences can receive different terms. The choices can follow any duplications.

Use [C013](../research/claims/C013.md) terminology. D₁(F) is the intersection of the images of all finite powers of F on closed classes. X is in D₂(F) if for every n there is a P in D₁(F) with Fⁿ P = X. This holds in particular at every periodic point. A closed observer H **varies** if for every k there are closed u,v with H(Fᵏ u) ≠ H(Fᵏ v).

**General obstruction.** Suppose F has finitely many closed fixed classes. At every X in D₂(F) and for every varying H there is an E(z) needing z with **all** closed fillings independent for H X. Thus to prove infinitely many fixed classes it suffices to exhibit one such observation with no E. At two distinct fixed classes the identity varies, and so does every observer distinguishing them. Both classes must pass the obstruction. The Lean statements are [immune and infinite](../formal/FrontierResearch/FiniteSections/Results.lean). Section 6 gives an ordinary strengthening with the open term chosen before H.

**Finite tests.** Let C be any exact [C016](../research/claims/C016.md) classifier and assume the local tests of [A101](one-context.md#1-a-local-test-equivalent-to-both-laws) pass on all finite lists. Take any datum X and an H nonconstant on the data. At H X the Lean proof gives the property for **any prescribed finite list** of closed fillings. It also works with data replaced throughout by individual raw labels. Section 5 strengthens this to **all** closed fillings by an ordinary argument using only ten test positions. No settled run or ordinary representative is assumed.

For either obstruction every representative of H X has a reduct beyond which **each** reduct contains arbitrarily prescribed finite payloads, up to reduction, at disjoint positions. Each position separately needs a fresh variable put there. The finite payload list is chosen before looking for the reduct. The observation may itself diverge.

## 2. From a collision to an argument that cannot disappear

Use the literal [C012 family](../formal/FrontierResearch/Probes.lean#L261) with its tag made into a parameter. For a fixed F let R be the decoder and Q the normal code of F. With fresh binders write

    V(t) = λv r y.y (v v t R Q)
    S(t) = V(t) V(t) t R Q.

The normal tags eᵢ are λx.x(x(…x)) with i+1 occurrences of x. Then S(eᵢ) is the literal ith solution. S(t) = F(S(t)) for every closed t. The first step at V(a) V(b) produces λr y.y (V(b) V(b) a R Q). Unfolding the inner call discards a. In particular

    V(a) V(b) c = λy.y (S(b))                                           (1)

for arbitrary terms, with the binder fresh. See [Tag](../formal/FrontierResearch/FiniteSections/Tag.lean) and [Refine.middle](../formal/FrontierResearch/FiniteSections/Refine.lean).

Under finite fixed count all S(t) for closed t agree. Indeed the [flexibility test](../formal/FrontierResearch/Flexible.lean#L145) gives one input at which any closed map attaining a fixed class cannot attain a different fixed class elsewhere. Apply it to λt.S(t). This step says nothing about an open tag.

For now we need only a collision S(eᵢ) = S(eⱼ) = U with i ≠ j. By [C012](../research/claims/C012.md) there are n ≥ 1 and a binary context M with

    M(x,U) = Fⁿ x = M(U,x)                                              (2)

for every closed x. For X in D₂(F) choose P in D₁(F) with Fⁿ P = X. Consider

    G₁(t) = H M(P,t),           G₂(t) = H M(t,P).

Both give H X at U. If H varies then **one** of these two G needs z in G(Fᵏ z) for every k. Suppose both lose it, possibly at different depths. Enlarge to one common depth k by substituting further iterates, and take P = Fᵏ b. The term H M(Fᵏ x,Fᵏ y) admits a closed reduct when x alone is filled with b, and also when y alone is filled with b. [Perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217) gives one class at all closed fillings. Fill y by U and use (2). This makes H constant after k+n iterations. See [Live.either and atSolution](../formal/FrontierResearch/FiniteSections/Live.lean).

Take that G and put E(z) = G(S(z)). If E reduced to a closed Y, choose j at least the node count of Y, independently of the indices in (2). Substitute eⱼ along this one path. The endpoint has no literal jth seed V(eⱼ) V(eⱼ), even below binders, by size. Track just the input seed through the specialized reduction. All its marks are gone at Y. The [finite replay](../formal/FrontierResearch/BohmSeed.lean#L296) therefore allows cutting the recursion at some depth d, ending it in a free variable. More explicitly a seed of generation h becomes d−h layers of the seed body around λr y.y z. Each tracked unfolding is respected up to β for d large enough, and the starting call with this replacement converts to Fᵈ⁺¹ z by [Cut.power](../formal/FrontierResearch/OpenProbe/Cut.lean#L39). This gives G(Fᵈ⁺¹ z) = Y, impossible. The [proof](../formal/FrontierResearch/FiniteSections/Tag.lean#L68) chooses the large index **after** the closed endpoint. It needs no bound on all reducts of Y, and no collision at the large index.

## 3. Changing separate occurrences

The previous argument proves need. Agreement on uniform closed substitutions alone would leave a gap for separate changes after duplication.

In every reduct of E, account for all free z by the following grammar. Ordinary variables other than z are allowed. Build applications and abstractions, avoiding capture of z. Also allow a whole packet V(z) V(z) z, and a discarded argument (λr.N) z where r is fresh for N and N is in the grammar. The initial expression has this form. A contraction outside a packet respects the grammar by substitution. The two halves in the packet are normal with z free. The only internal step replaces the packet by

    (λr y.y (V(z) V(z) z R Q)) z,

with an inner packet and a discarded argument. Reductions in the body of a discarding binder cannot introduce a use of its parameter. These are the cases of [Guard.step](../formal/FrontierResearch/FiniteSections/Guard.lean).

Consequently any set of closed t for which S(t) = U works independently in every reduct. In a packet use (1), in a discarded argument erase its final z, and elsewhere use congruence. [Refine.independent](../formal/FrontierResearch/FiniteSections/Refine.lean) allows **any** renaming onto the original term that splits occurrences of z, and compares two fillings agreeing away from z. Taking one distinct name per occurrence includes arbitrary separate choices. One reference filling by eᵢ gives H X by (2), even when eᵢ is outside the proposed set. This proves the general obstruction.

## 4. Selecting one actual program at finitely many calls

Use Church pairs ⟨u,v⟩, with projections π₁,π₂. Put I = e₀, δ = e₁, Ω = δ δ. Write

    c(u,v) = C ⟨u,v⟩,      T(a,b) = W W a b,      W = λu a b z.z (u u b a)
    Z(u,v) = T(c(u,v),c(v,u)),        P x = Z(π₁ x,π₂ x),        L = λx z.z x.

The data D are the range of P. For exact C at parameter n the raw label kernel identifies all diagonals, and separately (I,eᵢ) with (eᵢ,I) for 1 ≤ i ≤ n, with all other pairs isolated modulo componentwise β. L reverses the two slots and squares to the identity on D. By [slot recovery and exactness](../formal/FrontierResearch/Projection.lean#L66), exactly Z(I,eᵢ) for 0 ≤ i ≤ n are L-fixed in D. In particular Z(I,I) and Z(I,δ) are distinct, and for n = 1 exhaust those fixed classes **in D**.

A test at w asks for A w in D and A(P w) = P w. Given two data X,Y distinguished by H, make A fix X,Y and their reversals by testing at four raw names. Let F be L after A, possibly with the discarded argument of [A061](deed-box.md) for §7. Now X,Y are periodic, so H varies for F.

At a computed solution s = S(t) of this F it suffices to ask for A s in D and A(L(A s)) = L(A s). Then s is in D, A s = s and L s = s. The first request takes a test at s and the second a test at a raw name of the reversed answer, obtainable by positive search after the first success. Both requests can use the **written A itself** by [A118 §2](finite-interpolation.md#2-asking-about-the-map-itself). We never infer that compiling β-equivalent maps yields the same solution.

Use a waiting tag w. It searches for a closed h,u with h w and h u at different members of the finite list of L-fixed data. On the first success it returns u. Such a success contradicts congruence. Thus asking at e₀,e₁,w and any additional finite list forces all their S-values to be the same, by taking h = λt.S(t). [Menu.wait](../formal/FrontierResearch/FiniteSections/Menu.lean) uses a simultaneous finite avoidance argument. Applying §§2–3 gives [Results.data](../formal/FrontierResearch/FiniteSections/Results.lean) for any prescribed list.

For two distinguishable raw labels get a reader separately. Test at Ω and at raw names of the two corresponding data. The Ω test [splits the map](../formal/FrontierResearch/Slots.lean#L323) as x ↦ T(U x,V x) on every closed x. At the two fixed data slot recovery makes U return their first labels. Use H after U in the data argument. The chosen reader need only work at those two inputs. See [Labels.extract](../formal/FrontierResearch/FiniteSections/Labels.lean). For a label and a nonconstant observer, choose the comparison label after choosing the first one.

**Syntax in the Lean proof.** Represent A by the actual evaluation of an Iota tree d. [Codes](../formal/FrontierResearch/FiniteSections/Codes.lean) builds the syntax of each tagged solution for that writing, using a fixed bracket step on the varying application tree. [Batch.choose](../formal/FrontierResearch/FiniteSections/Batch.lean) uses the searchable binary relation on x,y saying there is a d evaluating to x up to β, and y passes the prescribed tests including the strengthened ones for candidates computed from d. This is total in x by representability and finite coverage at the resulting fixed list. Coincidence gives x = y. Transport the testing map y to the actual evaluation of d, keeping the candidates unchanged. This proves the result for arbitrary finite lists. The numerical cost below uses the ordinary adaptive version of A118, since the formal proof strengthens extra requests too.

## 5. Ten positions and arbitrary closed fillings

Here is an **ordinary strengthening**. Assume only that every list of at most ten test inputs can be met. The preceding reader uses three positions in a different list, so the same bound works for observations of labels.

First note an auxiliary construction. There is a term J(z) whose value is constant at all closed inputs and in every reduct of which exactly one free z remains. Use the literal abstraction of the [C021 list classifier](../research/claims/C021.md), listing all closed inputs in one block. For example, on positive Church numerals take successor and doubling, with the enumerator at k returning the closed term numbered by the exponent of 2 in k. The chain through powers of two covers the enumeration. Start at numeral 1. The ordinary [payload argument](axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct) follows the single occurrence of z under the classifier binder, in its variable-headed payload. The head stages move it once, including a stop in a pending binder. The other entries and generators are closed with respect to z. Use the abstraction with the payload already inserted, so this account starts at the first stage.

Choose a waiting **zero** w, meaning it has no abstraction reduct. Search for either

* a closed h,u with h(w(J(I))) and h u at two different anchors, in which case return λx.u, or
* an abstraction reduct of w, in which case return Ω.

Use one search on its own code with fixed tie breaking as in [A113](equivariant-numberings.md#1-setting). The first outcome is impossible by congruence and distinctness, the second by confluence and rigidity of Ω. Thus w is a zero. Use four raw tests as in §4 and only the three tags e₀,e₁,w(J(I)), at two tests each. They agree by the waiting test applied to the resulting S. Let E(z) = G(S(z)) be obtained as in §2. In E put

    z := w(J(x)),

with x fresh. This open term needs x. Indeed every reduct lifts to a reduct of E with each surviving z filled by a reduct of w(J(x)). Marked arguments cannot act as binders since w is a zero. Internal steps are left in those arguments, and exterior steps simply replay, with copying or erasure as required. At least one mark survives and each has one free x.

Now fill **each** x separately by an arbitrary closed term. Every marked argument becomes β-equal to w(J(I)), by the property of J. The whole term represents H X by §3. This gives independence for all closed fillings with ten tests. It does not make the single chosen A send all tagged calls to anchors.

**Actual positions.** Given any closed D₁,…,Dₘ, specialize the last open term at x = Ω (λs.s D₁ … Dₘ), a zero. Join this closed result to any representative of H X. From this join onwards any reduct still lifts as above, now with marks for this specialization. For each such endpoint give the remaining free occurrences in the lifted term distinct variables. Some one variable must survive every reduction. Otherwise confluence combines the individual erasures, since an erased variable cannot reappear, and identifying the variables contradicts need. Restore the other fillings, which are zeros. The chosen variable remains indispensable by lifting through these zeros. Thus at the chosen site we have a reduct of the whole inert tuple. Replacing any single component there by a variable keeps that variable in every reduct, since the enclosing zero cannot act as a binder and the tuple has variable head. Moreover changing all components of this tuple to arbitrary closed terms preserves the class by independence. The components found are reducts of Dᵢ, and may be nonnormal. Repetitions give arbitrarily many disjoint occurrences. The positions can change at each endpoint.

This last deduction applies verbatim to the general obstruction of §1. For example take many copies of Ω to force many disjoint redexes. A fixed finite bound on the maximum number of disjoint redexes reachable cofinally is therefore an obstruction.

## 6. One open term before choosing the observer

The following proof is **ordinary**. Under the general hypothesis of §1, at each X in D₂(F) there is a single B(z) with this property for **every varying H**. The term H B(z) needs z and all closed fillings are independent there for H X. Under the ten-test hypothesis take X,Y in D. There is a single B(z) working for **every H distinguishing X and Y**. The corresponding assertion holds for any two raw labels by first fixing the reader of §4. More generally one can prescribe a nonempty finite list t of data containing X and work simultaneously for all observers nonconstant on t using 2|t|+6 tests.

### Overlaying the two reductions

Use (2) at the chosen X, in §5 putting all data on the list on cycles. Choose one closed zero b with S(b) = U. In the general case take Ω. In §5 use w(J(I)). Fill the two templates M(P,S(z)) and M(S(z),P) at b **before** applying H. They both represent X. Join them. Each path lifts to a reduction in the free variable with the surviving occurrences filled by possibly different reducts of b. These two sets of occurrences are recorded at the same endpoint. In their union keep the outermost positions, counting coincidences once. Replace the subterms there by z to obtain B₀(z).

Here is why B₀ still has the grammar of §3, even when the two records overlap. Each chosen position belongs to some packet or is the ignored argument of a discard in one of the open reductions. In its closed instance, every marked argument is a closed zero.

* No closed zero can straddle a tag and part of its enclosing packet. A proper ancestor inside a half is either open in a surrounding binder or an abstraction. The two halves applied to each other, and their application to the final argument, can both reach abstractions. This is a head calculation even with independently reduced tags. Away from all tags, the remaining closed subterms of the packet are normal. Consequently if a packet contributes one outermost position, all three of its marked positions survive as whole positions. Equal positions are harmless.
* For a discard (λr.N) b′ contributing its argument, a position of the other record cannot cover the application, or be the abstraction as a whole. If it changes the body, replacing a closed subterm there preserves nonuse of r. It may also lie strictly inside b′, where the outermost rule omits it.

These facts give a parse from the root. Take a contributing packet whole, descend into the body of a contributing discard, and elsewhere follow ordinary applications and abstractions. Replacing all chosen sites by b restores the endpoint up to β. In particular independent choices of closed arguments t with S(t) = U give H X at every reduct of H B₀(z), by §3.

If H B₀(z) could lose z, first split the sites into distinct variables. A reduction lifts through identification of free variables with exactly the same steps, since identifying variables creates no β-redex. Its closed endpoint loses every split variable. Restore either of the two original **open** records by filling each split site with its corresponding subterm in that record. This can restore several inner marks at once. These subterms use only the free tag and their own binders, since the original selected subterm is closed and any inner replacement removes a closed zero. Thus no outer bound variable needs to be captured. Both lifted templates after H could now lose their free variable, contradicting §2 by composing with the paths to this endpoint.

### Independent variables

In the general case use B₀ directly. In §5 put B(z) = B₀(w(J(z))) and use the lifting and independence argument there, now for every permitted H. For any positive m one may finally put Ω (λs.s z₁ … zₘ) for z in B. The inert tuple keeps all m variables indispensable, including after restoring the others to any closed terms. At every reduct, independent closed fillings still represent H X. Indeed lifting over copies of the tuple gives a reduct of H B with closed fillings, one per copy. Nothing here requires the same individual surviving position for all H.

## 7. Literal seeds carried by the same witness

There is a second conclusion under the finite tests, this time with a common list of indices for every observer distinguishing two members of a given finite list of data.

Use the padded F of §4, with the [universal generator](../formal/FrontierResearch/AllPoints.lean) as a discarded argument. The compiled program includes that argument. Prescribe any finite list of data, extra external tests, and m distinct normal indices. Choose the same A making those data periodic and all the indicated candidates anchors as in §4. One can even synchronize them by the additional waiting tag. Without synchronization, when m > n+1 at most n tested indices can be isolated. Indeed the indices with no collision each require a separate anchor and at least one anchor is shared. [Budget.allowance](../formal/FrontierResearch/FiniteSections/Budget.lean) allows the partner of a repeated index to be anywhere in the family.

At a repeated index i, a varying observation at any doubly deep X retains the **literal seed for i**. Otherwise every reduct of a representative would have a further reduct missing it. Take (2) for the collision of i with j, using i itself on both axes by conversion. Use the side G given by §2. Join G(S(eᵢ)) with the representative and continue to an endpoint missing seed i. The finite replay of §2 at i gives the same contradiction. [Deep.single](../formal/FrontierResearch/FiniteSections/Deep.lean) uses [Tail.uniformCut](../formal/FrontierResearch/Tail.lean#L141) on the two sides together.

For any finite set of repeated indices join the persistence witnesses. Every further reduct contains all those seeds. They are disjoint redexes since their children are normal. The universal padding also gives occurrence of a reduct of any prescribed term in a further reduct. [Reach.shared](../formal/FrontierResearch/FiniteSections/Reach.lean) chooses the witness and the common list of at least m−n indices before the observer, the datum on the list and the representative of its output. The persistence reduct can depend on that representative. This gives unbounded eventual disjoint redex width and excludes recurrence for all varying observations on data and [on labels](../formal/FrontierResearch/FiniteSections/Labels.lean).

For arbitrary F, [Ambient.isolate](../formal/FrontierResearch/FiniteSections/Ambient.lean) extends [A061](deed-box.md) from fixed points to D₂. If some varying observation at such a point admits a cofinal bound on disjoint redex width, the padded candidates from some index on are distinct from all other indices, even earlier ones. Otherwise take as many distinct repeated indices as needed and use the preceding argument.

## 8. What can be recovered by choosing raw names?

There is a separate compactness argument for sections. For an arbitrary closed map h suppose at each finite set of x some closed V satisfies

    h(V(h x)) = h x.                                                      (3)

Fix a rigid zero b = Ω τ with τ closed normal. Suppose the fiber of h b has only N classes and in each class the number of literal occurrences of b admits a common cofinal bound k. Here cofinal means that from every reduct of a representative a further reduct with at most k occurrences is reachable. This transfers to all representatives by confluence.

Then one V works everywhere. Group the actions z ↦ V(h z) passing (3) at b by the class of V(h b). For any finite subset of one group take a common reduct at b and continue to the bound. Lift each path over the rigid zero. Its open result differs from the common term only by replacing some subset of those at most k occurrences by the free variable. Hence there are at most 2ᵏ open β-classes per group and N·2ᵏ overall. Otherwise a finite subset already violates the bound. If all these actions fail, take one failing closed input per class together with b. This contradicts (3) on that finite list. A successful V gives a retraction h after V. This paragraph is ordinary.

For the C016 map P the premise of (3) itself fails at just two names. Indeed assume P(V Z(I,δ)) = Z(I,δ). Slot recovery and exactness force the two projections of V Z(I,δ) to be I,δ in some order. The coordinates have normal forms. Whenever a closed program of a slot reaches a closed normal form, it reaches that same form at **all** slots, by [changeInput](../formal/FrontierResearch/OpenLabels/Retention.lean#L34). A normal form cannot contain the recursive slot redex. Apply this to each projection after V. Thus P after V returns Z(I,δ) at all slots, missing Z(I,I). [Raw.freeze and incompatible](../formal/FrontierResearch/FiniteSections/Raw.lean) work for every n including n = 0, when the second datum is no longer an anchor. They also work at arbitrary nondiagonal normal pairs. No restriction is placed on V.

In particular every single V fixes at most one distinct datum with a nondiagonal normal name this way. There are infinitely many such classes as witnessed by Z(e₁,eⱼ) for j ≥ 2. Even a fixed finite list of candidate V's cannot supply a choice at all of them. This conclusion permits choosing a different candidate on each input. It does not constrain a general return to have this form.

## 9. Limits

The argument about large tags strengthens the [earlier free-tag proof](axes.md#a-free-tag-and-the-closed-range) at the special binary tables. It does not require injectivity, a common off-axis value or an exact count of two. [A132](returned-arguments.md#6-applying-the-tests-before-an-ordinary-representative-exists) retains payloads in a specified surrounding class at one anchor. Here the probe tests every varying observation at every datum, with a new conclusion about separate changes. We impose no common class on the enclosing subterms of the payloads in §5.

The condition of §6 can hold at two distinct classes considered just as inputs. Let J be as in §5 and take X = Ω I (J(I)), Y = Ω δ (J(I)). These are unequal by cancellation at Ω and distinctness of I and δ. Use B(z) = Ω I (J(z)) at X and Ω δ (J(z)) at Y. Any H losing z at either template must erase the entire zero, by lifting, and then is constant. Each surviving copy in any reduct has just one z in a reduct of J(z), so all closed fillings work independently. This is an ordinary control on the inference from §6, without a fixed operator.

The [A118 recovery](finite-interpolation.md#1-result) is unchanged. A single representative agreeing arbitrarily late on each ordinary input would give an actual retraction. Conversely an actual retraction gives a constant run. Neither the finite tests for some exact C nor either direction of the [original dichotomy question](../research/problem.md) is settled. A decisive test for this approach is whether the open representatives at two distinct data can be made compatible with **one** return acting correctly on the whole range, including the images of arguments built from the return itself.
