# Observing one fixed point through the lists

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7793487360) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7793574163) · [Chains](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7793878624) · [Shifts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7793944406) · [Review and checks](../reviews/delayed-observations.md)

Can one merger force collisions at arbitrarily long delays? In the [stopping test](stopping-printers.md) this could refute the merger. We rule out using a closed operation which, on two given fixed input tuples, gives different answers at a sufficiently large delay, one with a normal tag. Even the operation can vary with the delay. Encoding the **input** in the tag behaves differently.

In the [two-list construction](key-feedback.md), if the count is two, we can classify **all partial tables of fixed answers** of closed operations on those points. In particular the total operations are just projections and constants. We also exclude every eventually periodic answer on the fourth corner of an axes test. The [earlier obstruction](fixed-changes.md) used a different F with infinitely many fixed classes. Here **separation remains a hypothesis** for the application to finite count.

Without that hypothesis, §§6–7 construct a directly indecomposable extension with infinitely many new fixed classes for this same F. It retains cancellation by F. We give its exact effect on the chosen histories and prove that no position is an original periodic point. [TLCA 25](../research/problem.md) remains open.

Ordinary proofs, finite untyped terms, pure β. Write = for conversion, →* for reduction and Δ for a complete parallel development. The entries of a tuple and the answers need not normalize.

## 1. Hypotheses

Use ⟨u,v⟩ = λs.s u v at a fresh s. Take a closed F with

    F x = L(x) = ⟨G[x], J[x]⟩

at a free x. The square brackets specify literal installation. G is the [five-step list](finite-without-return.md#2-normal-generators), with Church indices, zero start and the normal guards there. Require the front program E(t) in the stage generator to be normal and **headed by t**, as obtained by guarding the outer application with t I I. J is the [six-step list](key-feedback.md#2-making-the-keys-visible), with one extra parameter threaded through the generators. We use these properties of the literal syntax.

* Under the common wrapper binder λa, the initial body is a stage with five or six arguments. The two generators are normal with a free, and use a only as the operator of a box a M. The old payload x occurs in the initial a x.
* These bodies remain without weak head normal form even if a is replaced by any term. Each head block returns to the stage at the same index, pushing the old box into a child. There is no inspection of the boxes. After the first argument f of the stage generator has been supplied with the generator itself, the body under any remaining binders has infinite head computation too, even with the other arguments still variables.
* Every G print (front or back at a numeral) is either fixed by F or incompatible with **every pair head** λs.s M N, even allowing s in M,N. The examples use Ω for the latter, with Ω = (λv.v v)(λv.v v). There is no such condition on J prints.

A class is **unprinted** if it contains no G print. A fixed U has a clean presentation if some closed T = U satisfies

1. ΔT →* ⟨G[T],V⟩ for some V.
2. Each subterm of T can reach a binder or a variable head, keeping its surrounding names free.

These conditions are needed for the one observed answer only. The gate P = Q E of [Key feedback §2](key-feedback.md#2-making-the-keys-visible) is clean. The halves are normal, so Δ contracts just their application. In (1) there reduce the two occurrences of R to literal P, decode the first program to the abstraction for G and install it. In the construction of §1 there all approved prints are fixed and equal S. The additional link is S to Ω. Thus **if P differs from S**, P is unprinted. We do not infer this from cleanliness.

## 2. Counting paths

A display in a term, possibly open, is a finite path. Each step exhibits up to β a pair whose first field is λa followed by a finished G forest at zero. Select a structural payload box a M in that forest (never a box in a generator or inside a payload) and continue at M. Keep all surrounding variables free in the subproblem. Allow dependencies on them in the payloads and in the second field. In particular the pair syntax at this step allows its selector to occur free in either field before abstracting. At the end exhibit a specified term up to β. Length zero is allowed. Use fresh names throughout.

**Multiset.** At a displayed step the multiset of **all unprinted payload classes** is determined by the starting class, up to the choice of fresh local names. In fact the pair head and wrapper binder cancel by confluence. Use the [A123 score](finite-without-return.md#reading-a-finished-forest) with weight the indicator of any single unprinted **open** class. All corrections are zero. The proof works unchanged with local names kept free. Boxes remain protected under a, and cofinal expansion and the complete head blocks use no test on their contents. The literal first field of F y gives just one copy of y if unprinted, otherwise the empty multiset.

Every display ending in an unprinted term passes only through unprinted terms. Work upwards. A displayed parent has a pair head. A printed fixed parent y gives the empty multiset. Thus neither sort of print works.

Suppose now a display ends in an unprinted fixed U. If the starting term is periodic, then it equals U. Indeed a periodic term has a periodic predecessor. At a step that predecessor has to be the selected payload by the multiset assertion. Iterate, then apply F back up. The same conclusion holds for an eventually periodic starting term. Prepend enough F layers, and repeat the comparison from the periodic result, which sees the starting term on the way down.

**Two variables.** Take two displays from the same open term to distinct free variables zᵢ,zⱼ. Fill the variables by closed terms giving unprinted fixed values at both those positions. The result cannot be eventually periodic. Otherwise all selected children are unprinted after filling, and hence before. At the first step the open multisets agree. If the selected open classes differ, both occur together in the first forest. After filling this gives at least two unprinted occurrences, even if their classes have merged. This contradicts the singleton comparison with a periodic predecessor. If the open classes agree continue with those children. A zero length display cannot meet a positive length one, since a variable cannot be equal to a pair. Two different variables cannot agree either. As above, if needed prepend a common number of F layers before starting. This argument needs no simultaneous normalization of the two paths.

## 3. Lifting an observation

Let H be any closed operation and Xᵢ arbitrary closed terms. Suppose

    H(L(X₁),…,L(Xₘ)) has a display to U

for an unprinted fixed U with clean presentation T. Then

    H(L(z₁),…,L(zₘ))

has a display to **literal T** or to **one zᵢ where Xᵢ has a display to U**. In fact we get a forward reduction to a whole display. The same display, after any closed substitution, still has the indicated end with that substitution applied.

**Following the answer.** Compose the finitely many exhibits. By congruence the observed term equals a literal nested display ending in T. Make cofinal reductions from this display. At each wave develop the terminal by §1, making the old payload T of its initial G forest the new terminal. At earlier layers take a wave of [finished expansion](finite-without-return.md#cofinal-finite-forests), always following the old selected payload at its new position. Develop all side payloads and second fields by Δ. Each resulting top term extends Δ on the previous one. Indeed the only exterior redexes in a finished forest are the initial generator redexes, and the expansions carry an old payload whole exactly once. Thus by the triangle argument there we can join the observation to such a display. At each layer its selected payload has a display to U. By §2 that payload is unprinted.

**Keeping an applied field.** Use formal unary symbols for the initial bodies under the G and J binders in the inputs. A field starts as λa.Cᵢ(a), with the kind of field understood in C. Expanding the symbol on θ inserts the appropriate literal initial body for Xᵢ with wrapper parameter θ, recursively expanding symbols inside θ too. This is capture avoiding. Keep the displayed binder itself ordinary.

Along the reduction from the observation, maintain an exterior term with these symbols. Each outermost symbol stands in the actual term for some reduct of its expansion. Steps inside that reduct are ignored. Every other step replays on the exterior term. Indeed the hidden term can never become a binder, and when substituting into a saved argument the old reduction remains valid by substitution, reducing any inserted copies to the actual readings. More explicitly, if the exterior argument W expands to W* →* w, and an old marked reading comes from V* →* v, then V*[u:=W*] →* v[u:=w]. This includes duplication or erasure of nested symbols. Hence the same exterior reductions work with open zᵢ for Xᵢ in all the expansions, taking **no** hidden reductions.

**Where can a symbol survive?** Consider the outermost symbols at the chosen display. Their actual readings have no weak head normal form, so none can occur within T, normal generators or normalized indices, at a pair head or a box head, or at a proper partial application of a stage or terminal generator on the forest spine. Those partial applications can expose binders. Ignore all positions inside second fields and side payloads.

A marked body cannot reach a nonempty tail. By [exact weak-head factorization](../research/claims/C019.md) every reduct still has an immediate operator able to reach a binder. At any stop in the head blocks this holds by supplying all but the last operand, and it survives the restricted suffix by confluence. A nonempty tail has a forest as its immediate operator, with no binder reduct.

For a finished stage or empty tail the leftmost binder on its spine is a **normal** generator. A stop partway through a block cannot give this. At such a stop the remaining abstraction has no head normal form by §1. On the restricted suffix the leftmost binder, possibly changed internally, stays there and the number of arguments is preserved. Thus only complete blocks are possible. The empty tail has three arguments and J has six at its boundaries. The only match is a G stage from G. Its index at a block boundary is still zero, so this must be the root of that layer.

**Restoring the wrapper.** Let the first such match on the path have exterior symbol Cᵢ(θ) and write θ* for its expansion with the original inputs. The normal stage generator at this position is reached from the same generator with θ* in place of a. In the body of its outer five binders the subterm using the front program must give

    θ* E(t) →* a E(t)

with t fresh. Indeed the surrounding applications there have variable heads. E(t) is normal and has head t, so in this reduction its copies can be tracked as opaque arguments, even when applied. The only free t in the source is in that argument. At the target at least one copy must remain and the only possible position for a whole copy is E(t) itself, by size and freshness. Replace it throughout by a fresh w. Thus θ* w →* a w. Replay with the symbols inside θ by the exterior argument above. **No** symbol can remain at this normal target. For θ° expanded with the open z's we therefore have θ° w →* a w as well.

With either expansion the initial G body using θ can now be reduced to the initial G body using a, including inside its generators. Every occurrence takes an operand and we substitute that operand for w. No η is used. In the original reading the first field thus equals G[Xᵢ]. By §2 its selected unprinted payload has to equal Xᵢ. This gives a display from Xᵢ to U. With open variables this gives the literal initial G field with payload zᵢ. Use it to stop the display there. If there was no match, the exterior replay already reached T on the chosen path. This proves the lifting claim.

## 4. Consequences for equations

For a set D of unprinted fixed points with clean presentations, say a term reaches D if it has a display to some member of D, including length zero. This is a property of β-classes. On eventually periodic terms it is precisely membership, by §2.

Suppose a ground equation identifies two closed fixed inputs, both in D or both outside it. In **any context** replacing one by the other preserves reaching D. Indeed write the input as L of itself. In §3 an observed path either lifts to the same end independently of that input or requires that input in D. In the latter case the very same path can end at the new member. Use both directions. Free variables of the context cause no problem in §3, or one may close a whole intermediate chain by the same substitution. A λ-theory generated over β by such ground equations consists of chains of contextual replacements and β-conversions, since these already respect substitution. Thus the assertion passes even through nonfixed intermediate terms.

In particular **every partition of any family of clean unprinted fixed classes** can be imposed by ground equations with exactly the prescribed identifications on that family. No member is identified with a different eventually periodic class outside its part. Use each part in turn as D. One can simultaneously identify any fixed classes outside the family among themselves.

### After a stop

Use the [stopped first list](stopping-printers.md#2-a-stop-on-the-first-list) with the threaded J of §1. Require the finitely many earlier G prints to be fixed or incompatible with pair heads, as in a stop of the negative trials with the default retained. Use the [delayed probes](stopping-printers.md#1-delaying-a-tagged-solution) X_g(t) with σ the identity and with literal output L. At every sufficiently large g they inject **all** closed tag classes, and avoid every print. Moreover they avoid any given finite set of fixed classes, taking g sufficiently large for that set. Indeed add representatives to the finite M there. Reading still gives an old input or an original raw print. For each extra member y take z = y and include d(y,L(y)) in the finite maximum.

For normal closed t the probe is clean. The initial Δ takes the first guard, the only old redex. Finish the remaining guards and undo the normal program encoding, reaching L of the same literal probe. All pieces are normal except spine prefixes, which can reach a binder. Thus **no equations among the given finite set of fixed classes can identify even one such probe with a different periodic point**. Neither the derivation nor its contexts need be uniform in g. In particular after a signal one cannot use just the detected merger as an extra equation to deduce agreement of these probes. This leaves open a proof exploiting how the trial program changes on receiving that signal.

Here is why the restriction on the tag matters. Use any two different fixed classes A,B, taking the delay still larger if necessary to avoid both. The closed operation taking x to X_g(x) sends them to different fixed points, identified after imposing A = B. In this example the tags themselves are fixed terms. None can normalize, since its first field contains an installed stage with infinite head computation.

## 5. The partial tables

Assume now that the entire fixed set is S,P with P unprinted and clean as in §1. Consider prescriptions of **fixed** outputs on any subset of the m-ary fixed input table. Ask only for agreement there. The exact possibilities for a closed operation H are

* constant P, or
* choose a subset of the coordinates. On each prescribed row at most one selected entry is P. Return P if there is one, S otherwise.

For necessity use §3 at each P answer, with fixed inputs written L(Xᵢ). A path to literal T forces every prescribed answer to be P. Otherwise take the union of the selected indices i. Each P answer has one, and each such selection forces P on every prescribed row having P at i, by §2. Two selections at once exclude even an eventually periodic answer.

Conversely [C012](../research/claims/C012.md) and finiteness give a binary B with B(Y,x) = x = B(x,Y) on the fixed set, for some fixed Y. If Y were P, the all-P answer would be P with both single changes returning S, contrary to necessity. Hence Y = S. Fold B over the selected coordinates starting at S. Induction gives the desired answers whenever at most one selected input is P, including the empty selection. A constant term realizes the other case.

Total operations are therefore constants and projections. For the fold itself every simultaneous change at two or more selected positions gives an answer **outside every eventual cycle**. Each singleton change from the all-S input to P supplies a display at that very position since a literal end would contradict the all-S value. Apply §2 at the multiple change. The same exclusion holds for any operation agreeing on these tests, including postcomposition by any closed operation fixing P,S. No appeal to an assumption that periodic points are fixed is needed.

For the unrestricted negative trials in [Key feedback §1](key-feedback.md#1-the-two-lists-and-the-upper-bound) the only hypothesis still needed here is P ≠ S. None of these table constraints proves that hypothesis or refutes it.

## 6. Cancellation after adding equations

A second result uses no separation hypothesis. Require every J print at the installed thread B to equal one fixed closed S, as in Key feedback. This includes **every** certified row member, by the row equation and the forward J links alone. We need no clean presentation for this section.

Let R be the λ-theory generated over β by any ground equations

    F x = F y

such that x R y for each generator. This condition is on the generated theory itself and will follow from the next shift in §7. Then **F cancels modulo R**, on arbitrary closed arguments. Taking no equations gives β-injectivity.

**Score after application.** From F x take the second projection and apply it to I. Use the [whole fields](open-payloads.md#1-applied-labels) of the applied J forest, with the I wrappers contracted in both generators and on x. These generators are normal, since their fields are now the literal normal pairs containing the thread variable and the guarded programs. Call the resulting zero-level forest D(x).

Use any integer weight w on open R-classes. Allow arbitrary whole fields and, at every stage and terminal, an independent thread c with c R B. This includes occurrences under open names. Sum the weights of all whole fields and subtract w(S) per child. The result is w(x) on D(x). It is well defined up to **β** on terms with such a forest representative.

Indeed both head expansions add one child and one new field in the R-class of S. For a comparison, normalize indices and carry out full development inside old whole fields and thread arguments at each wave. This gives cofinal finished forests as before. The six-step stage and four-step tail readings are as in §3. Complete blocks pass a field whole and only copy the thread. Each thread remains R-equal to B. No field or thread is used as operator by these blocks. The restricted suffix reduces them internally. The [forest induction](finite-without-return.md#reading-a-finished-forest) therefore preserves the score, using the two smaller targets at a tail application and the smaller tail at a stage.

**One contextual replacement.** Suppose H(F x) has such a representative. Continue a join to its finished form. Use the exterior replay of §3 for H(L(x)), comparing with H(L(y)). In the finished target, whole fields and threads may contain markers. Restoring the corresponding expressions with y in place of x changes them only within R by congruence and x R y. So if all surviving markers are there, the new reading still has a forest of the same score.

Otherwise the only possibility is a J marker on the entire stage at index zero. Indeed arities at boundaries exclude G and the four-argument terminal. The other exclusions of §3 use only generator normality, divergence under the pending binders and the head blocks. At this match the **two** generators of the marked initial stage with wrapper θ* reduce to the two normal generators at I. Both generators survive at each complete head boundary as the first two operands. Replay these normalizations with y, as in §3, since no marker can remain in a normal target.

Thus with either input the marked body has a finished initial representative. Use those normalizations on every generator occurrence there, including in the tail. Leave the whole old field θ* x on the first reading and the corresponding θ′ y on the second. They agree in R and the scores agree. This argument never infers agreement on arbitrary operands from agreement on printed pairs.

Each replacement in either direction preserves possession of a representative and its score. If F u R F v, projection and application give D(u) R D(v). Along the entire chain the score stays w(u), so w(v) = w(u). Use the indicator of the class of u. This proves cancellation. Compare [Local erasure §6](local-erasure.md#cancelling-a-list), where cancellation used the diamond of changes from tagged calls.

## 7. Infinitely many fixed points after adding shifts

Take the hypotheses of §§1 and 6. **Regardless of separation**, F has a proper computably enumerable, directly indecomposable extension of β in which it still cancels and has infinitely many fixed classes disjoint from its original periodic part. More precisely we can prescribe identifications on countably many complete aperiodic histories, subject only to invariance in both time directions. Compare [A018](../research/approaches/A018.md) and the [test with cancellation](boolean-extensions.md#1-result). Here even one original fixed class suffices.

### Actual histories

Construct effectively closed T(i,k) for natural i,k such that

    ΔT(i,k) →* L(T(i,k+1)),

all their subterms can reach a binder or variable head, and the terms at distinct positions are β-inequivalent. The following cutoff is the [missed point argument](complete-orbits.md#1-extending-an-action-on-names) with literal syntax specified.

At stage k search for a β equality between different positions. Check all certificates through size k for positions with both coordinates at most k. On any hit return the normal form qᵢ = λx₀ … xᵢ.x₀ at row i. On a miss return L of the next position. The qᵢ are pairwise different and outside the image of F by their head shapes.

For precision, let A = λr p u v.p J₀ r p u v, J₀ = λm n.m n. Use normal C and literal

    T(i,k) = A A C ī k̄

on Church numerals. As in [Stopping printers §1](stopping-printers.md#1-delaying-a-tagged-solution), C J₀ restores a program λr p u v.…, guarding every application by the fresh head variable in C. Its body branches on the test at v. The true branch computes the projection at u. The false branch is literally L(r r p u (succ v)), with the usual Church successor. Thus on a miss we can perform the test on its own, keep the false branch intact and normalize the next numeral before any step in the recursive call. On a hit only the projection is needed. Represent the bounded Boolean test on numerals, using a universal program at a fixed index e. From a proposed index e one constructs C and all the term texts effectively. Take the index by the recursion theorem so the computed test uses these very texts. The construction of a text never invokes the test.

If a first hit occurred at stage n, every position (i,k) with k ≤ n would equal F raised to n−k on qᵢ. These are distinct at distinct positions, by cancellation in β and the missed points. This contradicts that very certificate. Thus every test misses, and any true equality would eventually have been found. A A is the sole old redex. After it the specified miss computation is available. Every proper spine prefix on the application chain starting with A A can reach a binder, and the full call reaches a pair. All other pieces are normal. This proves the asserted properties.

Extend to k in ℤ by putting T(i,−m) = Fᵐ T(i,0) for m > 0. Thus F T(i,k) = T(i,k−1). All positions are still distinct by cancellation after moving both positions far enough back to nonnegative indices. Here and below we speak of β-classes unless giving a literal reduction. Each position is a nonperiodic pair and is unprinted by §1.

### Time in a display

Let E be any equivalence on the positions (i,k), k in ℤ, closed under translating both times by any integer. Let R be the λ-theory generated by the corresponding identifications of T terms over β. Each generator is a pair of F images with the inputs also identified, by translation by +1. So §6 gives cancellation. R is enumerable when E is.

For a display of length d to T(i,k) with k ≥ 0, record the E-class of

    (i,k−d).

At a position T(j,l) the only possible record is that of (j,l), and this occurs. Indeed a step must take its actual predecessor. This follows from §2 since the end and all ancestors are unprinted. For existence take enough steps to reach a nonnegative index. At an originally periodic point there is no record, since each step from such a point would preserve periodicity.

The **set of records** is invariant in R. It suffices to consider a contextual replacement T(j,l) by T(j′,l′) at one occurrence. Use L of the next position for each. Repeat §3, with the terminal now T(i,k). Each wave increases k and d by one together. All the exclusions in that proof use the same syntax, and each selected payload is unprinted. If there is no capture the record survives unchanged. Otherwise suppose a J or G body is first encountered on the selected route after h complete layers. As in §3 this must be G at the next root. Its selected payload before replacement equals T(j,l+1) by the multiset argument. The remaining d−h−1 steps therefore give

    i = j,      k − (d−h−1) = l+1.

Here k,d include the cofinal waves. Thus the record was that of (j,l−h). After replacement the route has h layers and then a step to T(j′,l′+1), by wrapper restoration. Continue along that history if necessary. The record is now that of (j′,l′−h), in the same E-class. Use both directions of replacement. This proves invariance even along arbitrary chains. In particular R induces **exactly E** on the positions and none becomes equal to any original periodic point.

### The theory

All positions have the same [finite weak-head views in contexts](../research/approaches/A060.md#1-a-collision-preserves-observations-in-all-contexts) as each other. A view descends only below an exposed binder or through arguments of a variable head. Indeed after reaching the pair the two field abstractions have bodies with no weak head normal form, even under arbitrary application of their first binder. Equivalently mark the bodies as in §3. In a reduction witnessing any finite successful view, no marked body can provide a binder or variable head. Exterior steps replay with the other input, and the same holds at all observed subpositions. Thus the theory of agreement on these views contains R. A term R-equal to I must already have normal form I, which is a finite view.

It follows that R is consistent and directly indecomposable. Any closed e satisfying λz.e z z = I in R satisfies the equation in β and is one of the two projections by the [binary projection test](boolean-extensions.md#2-selectors-and-products), renaming z fresh. In a nontrivial direct product the two different projections, taken one per factor, would give another such element.

Take E to identify all times separately within each row. This gives the promised proper extension with countably infinitely many new fixed classes. It is also the **least F-cancelling extension** imposing just T(i,0) = T(i,1) in each row, since cancellation forces the other shifts. For a single row make the same choice only there, leaving other positions singletons. This gives the least cancelling extension for a single such equation. The new fixed point still avoids all original periodic classes. If P and S differ in Key feedback they remain different. Indeed the property of having a display to P survives each replacement by §3, since no position can have such a display. Take the unprinted predecessors down to its proposed end for the latter assertion.

**What remains.** The actual histories have no pure β returns. Even when the original count is at most two, the same F can pass the extension test for infinitely many points. The [reduction using ground rules](boolean-extensions.md#4-requiring-rules-by-cancellation-of-one-closed-term) changes the operator and uses links with genuinely different endpoints. Our applied score for J requires agreement of its two prints. Can one preserve enough of the display invariant when those ground rules are present, or do their unequal endpoints admit a proof identifying a history with an original point?
