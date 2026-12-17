# When two iterated images meet at a history

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7794116824) · [First field](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7794186929) · [Depth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7794344248) · [Review](../reviews/history-actions.md)

Let F be the [two-list operator](key-feedback.md#1-the-two-lists-and-the-upper-bound). Use any of the aperiodic history positions W constructed in [Shifts §7](delayed-observations.md#7-infinitely-many-fixed-points-after-adding-shifts), **before** adding any equations. Take an arbitrary closed operator H with a **periodic** return at W. Then either

* a closed term injects all closed β-classes into the fixed classes of H, or
* for some positive m,d the entire images satisfy

      im(Hᵐ) ∩ im(Fᵈ) = {W}.

In particular if there is a second point with complete backward histories under **both** operators then H has countably infinitely many fixed classes. This applies for example if H fixes two positions, or fixes one position and has a cycle through an F-fixed point. In the latter test the F-fixed point can be the default. There is no assumption of separation at F. All statements concern finite closed terms in pure β, including nonnormal terms.

We also determine which partial operations closed terms induce on these positions. On the given domain every such operation is a constant or a nonnegative iterate of F on one argument. In §5 we use them to bound how deep the mixed answer of **any** axes operation can lie in the images of F. For a separate test involving **observations**, we choose histories avoiding an enumerable equivalence instead of just β. These results place restrictions on using new fixed classes from a larger theory to solve [TLCA 25](../research/problem.md). The original count remains open.

## 1. A path through first fields

Use the [hypotheses and notation](delayed-observations.md#1-hypotheses) of Shifts §§1,6. In particular

    F x = L(x) = ⟨G[x],J[x]⟩,                ⟨u,v⟩ = λs.s u v.

Call the classes from Shifts §7 W(i,k), with i natural and k any integer. They are all different and F W(i,k+1) = W(i,k). They are unprinted, meaning different from every first-list print. At nonnegative k they have a spelling T(i,k) with each subterm able to reach a binder or variable head. Complete parallel development extends to L(T(i,k+1)). At negative k expose the finitely many layers down to index zero.

Recall a [display](delayed-observations.md#2-counting-paths). At each step expose modulo β a pair with first field a finished first list, and continue at a payload of that list. The fields may depend on the bound selector. Each step on a path ending at an unprinted class is between unprinted classes. In particular

    If Z has a display of length d to an unprinted C, and Z = Fᵈ u, then u = C.  (1)

At every step the multiset of unprinted payloads is determined by the first field. Comparing with the literal layer therefore forces the selected payload to be its argument. No hypothesis on normal forms or on uniqueness of a syntactic route is needed.

Write D(K) for the classes on complete backward K histories. Such a history consists of Z₀,Z₁,… with K Zᵣ₊₁ = Zᵣ. A periodic class has one, but no periodicity is required for membership. For F the predecessor on D(F) is unique by [cancellation](delayed-observations.md#6-cancellation-after-adding-equations). An unprinted class has only unprinted predecessors in D(F). Indeed a printed pair is fixed.

### Two possible readings

Let M be a closed operation with M(L(x₁),…,L(xₙ)) = W(i,k). Use the cofinal reductions of [Shifts §§3,7](delayed-observations.md#3-lifting-an-observation), taking at least one layer. For clarity, first expand to nonnegative time if needed, then take enough waves to extend a join with the observed answer. At each wave take a complete development at the terminal and complete the program step to the next layer. Advance every old forest, following the old payload of the previous reading. We end at a display of length d ≥ 1 to T(i,k+d). At depth h the subterm followed there is equal to W(i,k+h).

The [exterior replay](delayed-observations.md#3-lifting-an-observation) gives the following alternative.

1. There is a display of length d with this **same end** after replacing all the inputs by arbitrary terms of the form

       λs.s (λa.U(s,a)) (λb.V(s,b)).                                  (2)

   The two bodies may use the selector, and need no normalization.
2. At depth h < d the entire first stage comes from one G body of input j. Then

       xⱼ = W(i,k+h+1).

   On arbitrary replacement by inputs L(z₁),…,L(zₙ) there is a display of length h+1 to zⱼ.

Indeed mark each initial input body under its wrapper binder. Save the pair selector as an additional argument to each mark from the start. The original body ignores this argument, so its reduction is exactly as in Shifts. The first matched body on the route can only be a G stage at level zero. The other list has six arguments at its boundaries and a partly contracted generator cannot give the normal head generator. An applied body cannot cover a tail, nor does it fit inside the terminal with its binder or variable head property. If there is no match the exterior replay gives 1, even with arbitrary expressions in the two saved arguments. Fresh free variables in place of bodies give the same replay.

At a match write θ for the saved wrapper operand, now with its own interior marks. Before replacement its actual expansion θ* satisfies θ* w →* a w at a fresh w, with a bound by the target field. This is the normal front-guard test in Shifts §3. **After arbitrary substitutions (2)** into the marks in θ its expansion still satisfies this, by replay to the normal target. This restores the initial G field on xⱼ. By (1) at the next step its unprinted selected payload is xⱼ. It restores the field on zⱼ as well. We use the extra freedom in (2) below.

## 2. The intersection theorem

Use M = Hᵖ for any p ≥ 1 with Hᵖ W = W, where W = W(i,k). Present W as L(W(i,k+1)).

**At a match.** The time equation in 2 gives W(i,k+1) = W(i,k+h+1), hence h = 0. The mark is at the root of the first field, inside its binder. Make the open replacement

    A(x,r) = λs.s (λa.a x) (λb.r s b).

At the mark the changed reading becomes θ′ x, which reduces to a x by the fresh test. The old selector saved there is ignored by this first replacement body. The second field still has a visible binder because no mark could cover a binder at the observed endpoint. We thus have an open equation for some expression V,

    Hᵖ A(x,r) = λs.s (λa.a x) (λb.V(x,r,s,b)).

For each closed x choose r by ordinary fixed point recursion on λr s b.V(x,r,s,b). This gives a periodic point A(x,r) of H. In particular two distinct closed normal x give periodic points with different finite weak-head views. Their first fields differ visibly, without any inspection of the recursive second field.

Use the [tag collision argument](guarded-observations.md#finite-views). It gives for any H a closed program U(t) producing H-fixed points. If two unequal closed tags give β-equal results, every point on a complete H history has the same finite views in all contexts as U(I), with I the identity. This uses the collision on arbitrary tags including divergent ones. Thus our two periodic points force U itself to be injective. This step is needed because counting Hᵖ-fixed points alone would leave the original count unresolved.

**Without a match.** Assume the same U is not injective. At W the visible shape (2) is a finite view, hence also present at U(I). By [cutting the seed](guarded-observations.md#finite-views) this view holds at Hᑫ z for some positive q with z fresh. Explicitly, in a finite reduction exposing the view every surviving seed lies in a hole. Reading those seeds with terminal z beyond all the generations used gives a term β-equal to Hᑫ z and exhibiting the view. Confluence preserves the view, so the same shape can be used at every Hᑫ input.

Apply 1 to each of them. Every Hᵖ⁺ᑫ answer has a display of length d to T(i,k+d). By (1) the only possible member of im(Fᵈ) among these answers is W itself. It belongs to both images by the two histories. This gives the claimed intersection with m = p+q. The argument also works when the competing common point is nonperiodic under both operators.

### Scope

* We use the extra point's membership in sufficiently deep F images. For example K x = ⟨G[W(i,1)],π₂ x⟩ fixes W(i,0) and ⟨G[W(i,1)],J[W(i,2)]⟩. Here π₂ selects the second field. No power of K fixes W(i,1), by (1). This disproves the stronger inference of identity on all the positions from one return and an unrestricted second return. Varying K's second field gives visibly different fixed points, forcing the injection. Also (1) gives im(K) ∩ im(F) = {W(i,0)}, so both conclusions of the theorem hold here.
* The periodicity at W cannot just be replaced by membership of D(H). Take H = F in [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound), with the unrestricted negative tests and the literal guards. The full count is at most two, yet both complete parts contain every position.

## 3. Partial operations at different times

Let M be closed of arity n and give answers in D(F) on any specified domain of tuples in D(F). Suppose at least one answer is a position W(i,k) and there is another, different answer. Present each input as L of its predecessor. In §1 the first alternative is impossible. On the other tuple (1) would force the same W(i,k).

Use h,j from the second alternative. On **every** prescribed row whose j-th entry Xⱼ is unprinted, the answer must be

    Fʰ Xⱼ.                                                           (3)

Indeed the display to the predecessor of Xⱼ has length h+1. That predecessor is unprinted. The answer belongs to im(Fʰ⁺¹), so (1) gives (3). The same calculation applies to any new row in D(F)ⁿ with Xⱼ unprinted and answer in im(Fʰ⁺¹). If all prescribed inputs and outputs are positions, this classifies the tables exactly. A constant or an iterate of a projection works on any specified rows where it gives the prescribed result. In time coordinates the latter keeps the row index i of its argument and subtracts a fixed **nonnegative** integer from k. The domain need not be finite or enumerable. In particular even two instances of the predecessor function at different positions are impossible.

Two simple consequences connect this to the original operator.

* Any closed operation mapping D(F) into D(F) that fixes **one** position and has another value must be the identity on all unprinted members of D(F). Take a unary operation and use the absence of a return at that position to get h = 0. If this is an operator H then the intersection theorem gives infinitely many H-fixed classes, since all the other positions are fixed too.
* Suppose the two-list candidate has two fixed points S,P. A closed operation commuting with F takes D(F) to itself, by carrying each complete history to another. If it takes even one such point to a position W(i,k), then its value at P must be P. Indeed the value at P is fixed, hence different from this position. Apply (3) at P, which is unprinted. In particular neither changing the time offset separately on different rows nor using such an operation to move P to S is possible.

There is a real restriction on the domain of (3). For example the binary operation of [Shifts §5](delayed-observations.md#5-the-partial-tables) in the two-answer case acts as the identity on either axis through S on fixed inputs. Its equations from C012 extend to a common power Fⁿ on all closed inputs. Prescribe just those axes on D(F). Each coordinate can be forced by the other being S. Neither single coordinate works on all these rows, since S stays fixed while the outputs vary on the other axis.

## 4. A choice of histories testing all periodic observations

In §2 we asked for the position itself to be periodic. We now change the search constructing the positions. Choose them once for F, independently of the tested H.

For any H use the normal decoding program Q of H, with decoder R, in the [one-tag family](finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear)

    V(t) = λv r y.y (v v t R Q),
    S_H(t) = V(t) V(t) t R Q.

All calls are H-fixed. Use the literal code Q formed by prefixing applications of H with a fresh variable and abstracting that variable. Thus Q determines H up to renaming and R z Q reduces to H z for R = λz q.q (λm n.m n) z.

**Observation theorem.** If a closed observer on two H-periodic points returns two different positions of the chosen family, or returns one such position and any F-periodic value, then S_H is injective on **all closed normalizable tag classes**. Consequently H has countably infinitely many fixed classes. We can also use two tuples of H-periodic points, with one closed observer on those tuples.

### One enumerable equivalence

Use one spelling per α-class of H, keeping different β-equivalent spellings separate. For every H at which any two distinct closed β-normal tags give the same S_H value, choose the first such pair found by dovetailing, in a fixed order of discoveries. Write U_H for that common value. On closed classes let Γ be the least equivalence compatible with application and identifying U_H with every H-periodic point at each such H. This is computably enumerable by finite proofs. Compatibility gives all closed contexts by abstracting their holes.

Orient changes from U_H to the periodic point, allowing simultaneous changes at finitely many disjoint sites in a context modulo β. Two forward changes from the same source can be completed in one more change each by [Local erasure §6](local-erasure.md#6-simultaneous-changes-to-tagged-calls). We spell out the adaptation to arbitrary normal tags. Use the first chosen tag for all left-hand sites at a given H and the second for all right-hand sites there. Opposite surviving seeds in a join cannot nest since their halves are normal. Coincidence would give identical program data, hence the same H, and then identical chosen tags. In detail, a seed is V(t) V(t), and each unfolding replaces a marked seed by an abstraction containing the new marked seed. Remaining seeds are disjoint in each history. Read a seed unfolded g times by λr y.y X_{g+1}, following periodic predecessors of its intended replacement X = X₀. The unfolding respects this reading up to β by H X_{g+2} = X_{g+1}. Thus the simultaneous reading in the join can be reached from either answer by changing only surviving sites of the opposite side. At those sites we use V(t) V(t) = λr y.y U_H. Tiling gives a common forward descendant for Γ-equivalent classes. Distinct normal forms remain separate since the reading at a normal form has no surviving seeds.

We need two additional facts.

* No F output agrees in Γ with a projection λx₀ … xᵢ.x₀. Every forward change preserves possession of a representative with pair head λs.s A B. Indeed take a join with the pair and follow the surviving seeds to it. No seed can cover the binder or variable spine. Reading the seeds therefore leaves that pair head intact. A projection is normal and has no such head. Use the common forward descendant.
* F cancels in Γ. Apply the second projection and use the J list **under its own binder**. Allow independently at each thread position a closed c with c Γ B. For an indicator of a Γ-class sum the weights of the payloads and subtract the weight of S per child, where S is the common J print at B. The [block calculation](delayed-observations.md#6-cancellation-after-adding-equations) gives a well-defined score up to β. To transport it along one forward change, join with the tagged source and finish from the forest. Every surviving seed is inside a payload or thread. All exterior redexes involve the local wrapper name and a seed is closed. The other exterior pieces are normal. Thus reading all such seeds for the change leaves the same forest with closed threads and payloads changed within Γ. The score survives. Carry both readings of the proposed J equality to the common forward descendant. At the initial labels the scores are just the input weights. Taking the indicator of one input proves cancellation.

### Cutting against the larger equivalence

In the [bounded test](delayed-observations.md#actual-histories) for W(i,k), now search for Γ equality of different positions with nonnegative times. Use the same literal program with this new test. Γ is defined independently of the history code, and a finite trace of its enumeration can be checked within the stage bound. The construction of texts from the proposed test index is unchanged.

If the first hit is at stage n, each W(i,k) with k ≤ n is β-equal to F raised to n−k on the i-th projection. These positions are distinct even in Γ, by cancellation and the projection test. Hence every test misses. This gives the required clean positions, now pairwise distinct in Γ. As before this extends to all integer times by cancellation. None can be Γ-equivalent to an F-periodic point, since iterating F would identify different times in Γ.

If two different normalizable tags of the tested H agreed at S_H, their normal forms would qualify H for the construction of Γ. All H-periodic points would be identified there, so the two observations would agree there too, contrary to the choice of histories. This proves the observation theorem.

**Limit.** The test cannot include *all* complete H histories in place of periodic points. Again take H = F with the upper bound of two, and observe by the identity. This time the very histories constructed here give the counterexample. The enumerability of periodic inputs matters to the construction. Nor can we infer the required observation just from a difference between fixed points. The whole proof allows different points in one Γ-class.

## 5. The exact loss at two axes

Take any closed B and F-fixed V with

    B(x,V) = Fⁿ x = B(V,x)                  for all closed x,   n ≥ 1.

Then V is printed, and **for arbitrary unprinted x,y**

    B(F x,F y) is outside im(Fⁿ).                                    (4)

This includes x = y. They need have no history. In particular at the two-list candidate V = S. With two reserved S to Ω links in G, the bound is sharp at every n. This is a test on **all** witnesses to the axes, including [C012](../research/claims/C012.md), independent of their construction.

Indeed use the two axes with different input positions W(i,k), W(j,l). The answers are different history positions. Hence §3 gives a capture for each test. It must be on the moving coordinate since the predecessor of V is fixed. By absence of repetitions the offset h in each test is n. In the common open term

    B(L(z),L(w))

we have two displays of length n+1, one to each variable. More precisely **one step before the end**, at depth n, the selected subterm has a pair head with first field exactly G[z], respectively G[w], up to β. This is the whole-stage restoration of §1. These two open subterms cannot be equal, by the multiset at the first field. Distinct free names are unprinted.

Suppose the filled result at x,y is in im(Fⁿ). The selected terms at depth n and all their ancestors are unprinted after filling, since the last children x,y are. Thus each of the first n steps has to follow the predecessor in the proposed n layers. At any such step if the two selected open children differ up to β, their unprinted classes both occur in the same open multiset. They still contribute at least two occurrences after filling, impossible at a literal F layer. Consequently the two open classes agree at every depth through n, contradicting the depth-n comparison. This proves (4). If V were unprinted, take x = y = V and obtain the same contradiction.

**Attaining n−1.** Reserve the S to Ω link at levels zero and one in G. This can also be done at the start of Key feedback before the trial enumeration. Keep the J prints, all equal S. Under each list binder form a stage with old payload x followed by a single child with old payload y, then the empty tail. The child is the initial forest at level one. Use the installed thread throughout J. Abstract each list binder and pair the results to obtain C(x,y).

At x = S the front expansion of the initial stage with payload y gives this term in each field. At y = S use the back expansion on x. In G the child coming from the back has Ω, convertible at the **child forest** to the one carrying S by the next link. In J that child already carries S up to β. This gives both axes at n = 1. For larger n use Fⁿ⁻¹ on the result of C. Every value then belongs to im(Fⁿ⁻¹), and (4) applies. The loss of one level relative to the axes cannot be improved uniformly.

### All inputs except the default

For Key feedback, choose the normal J code in the front pair headed by its index variable, using the outer guard just as in G. There are just two G print classes S,Ω. Then (4) holds for **every x,y different from S**. Thus the precise test for B(F x,F y) to belong to im(Fⁿ) is x = S or y = S. Sufficiency follows from the axes and S fixed. The extra case for necessity is an argument Ω.

In each test with a moving coordinate, expose the first n layers of the answer along G, then at that same node expose **both** G and J. In both selected payloads continue along G to a clean terminal. This common finite display can be chosen cofinally, using the same waves with both selected payloads developed, the J thread developed independently, and all other slots unrestricted. Use positions with nonnegative input times, if needed, so the two children at that node have their literal history programs available. The first n steps have no capture by the time calculation.

Here are details for the J branch. In the absence of a match at its stage, replay with changed inputs still gives a finished J forest with arbitrary payloads and threads. The protected boxes a M stay boxes. When compared with a genuine J label, each thread must equal the installed B of Key feedback. Indeed complete a join to a finished forest and use the six-step and four-step readings. Each initial thread at an old stage or terminal has a surviving copy in a stage or terminal, where the genuine reading has a reduct of the installed key. This works also with local names left free. Thus all prints in that comparison agree with S and the first-list multiset argument works with S as the only printed value.

A capture strictly below this J step would contradict the time comparison on the original history. Without a capture anywhere on this branch, change to the opposite axis test. Its genuine n layers lead to a different position. More explicitly, below the J step the selected payload still has a G display to the same terminal, so cannot equal S. If the J forest equals J[S] this is impossible by the preceding comparison. Thus the depth-n pair cannot be S or Ω. The first n layers must follow the actual inputs by (1), forcing this J forest to be the genuine field of the other position. By the same comparison the selected child is its actual predecessor. Following the remaining G steps gives the wrong history position. These arguments use the selected payload on this branch even if the other branch also has a mark.

Therefore both stages at depth n are matches. For J only its own six-argument stage can match. In its normal generator compare the term

    θ* ⟨c,code(t)⟩ →* a ⟨c,code(t)⟩

at fresh c,t. As in §1 replace the normal t-headed code by a fresh v. It must survive to supply t, and the target has only one possible site. Replay to the normal target with arbitrary replacement inputs. Thus the new wrapper θ satisfies θ ⟨c,v⟩ = a ⟨c,v⟩ openly. This suffices to restore both generators, since their wrapper arguments are pairs. Either original input is a pair, so the old box restores there too. Comparing with the actual J field at that position forces its unprinted predecessor as the argument. Thus the J match also comes from the moving coordinate. At a general input z leave the whole old field θ z. The other field of this depth-n pair has first-list label G[z] by the G match.

At z = Ω the depth-n pair still cannot be S. Otherwise the J comparison forces θ Ω = a S. To see this, use the [whole-field score](open-payloads.md#1-applied-labels) with a variable wrapper a and arbitrary old field. Both generators are restored, and all whole prints equal a S. The score at the one old field must agree with the score at a S for every β-class indicator. But after setting a to I and applying to the first projection, θ Ω would give the binder-producing first label of S. This binder observation persists on replacing just the final operand Ω of θ Ω by ⟨c,v⟩ since Ω can never supply a binder. Keep θ itself fixed, including any Ω in it. On this pair the open test gives the free c, impossible by confluence. Surrounding names are kept fresh in this test.

Hence for every input other than S the depth-n pair stays unprinted, including at Ω. The two distinct open first fields still give the contradiction in (4).

**Question for β.** With a single unprinted fixed P, the open body of F itself gives a capture at a later layer on the path to P. The time equation of §2 no longer puts that capture at the root. Can fixedness and coverage of the other solutions force a second route with a different displacement, or forbid a later capture that remains compatible at every unfolding? The present argument uses absence of *any* time repetition at W.
