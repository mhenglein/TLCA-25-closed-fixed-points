# A cost bound when the recursive input can supply a function

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7818512515) · [Cycle](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7818849472) · [Prefix correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7818867711) · [Joint erasure](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819017656) · [Failed extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819050373) · [Infinite path](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819277959) · [Review and checks](../reviews/active-arguments.md)

A recursive call can take an argument. Its result can even be a function used elsewhere. For example let I=λv.v, K=λa b.a, S=λa b.b and

    D = λd x.d d x,           R(x) = D D x,
    F z = λs.s (R(z S z (z I))) K.

At a fixed A the function A S returns K. Keep that first call and vary the other two copies of the input. This gives

    E(x) = λs.s (R(A S x (x I))) K = λs.s (R(x)) K.

In the first presentation one x is used as a function. That occurrence can be erased. In the second every reduct has just one x at bounded application depth. The body of R(x) stays at a divergent head forever. The test below proves that the explicit delayed fixed points of this F have infinite range. It also works with several live copies, with unboundedly many dead copies and when the active argument is an arbitrary computation. Fixed values need not be zeros, so the [earlier test](finite-sites.md) does not apply directly.

## 1. Result

Use finite λ-terms and β alone, with arbitrary closed F. Take I as above, any closed normal Q with Q I →* F, and the [literal restarts](finite-sites.md#1-a-literal-restart-after-a-chosen-delay)

    Pₖ = λu₁ … uₖ s h.h Q I (h s Iᵏ s h),        Wₖ = I Pₖ Iᵏ Pₖ I.

Here Iᵏ means k separate operands. All Wₖ are closed fixed points. Fix a class A that occurs among them. We ask how large k can be at this A. Equality of terms below permits β unless literal syntax is specified. All requirements on open terms are open equations or actual reductions with the indicated names free.

Use a finite nonempty cycle of rows or an infinite sequence beginning at row 0. Write j for the next row after i. A row observes its input by applying it to a fixed finite list of closed normal operands, possibly empty. Denote this term by Oᵢ(z). Write Aᵢ=Oᵢ(A). We also allow one common set of extra free parameters throughout, distinct from the indicated variables. Then operands may be normal terms with these parameters free and “closed” in the proof means closed relative to these parameters. None of the observations needs to distinguish two answers.

At row i choose Pᵢ(x,y), unrelated to the driver half above, satisfying

    Oᵢ(F z) = Pᵢ(Oⱼ(z), z),           Eᵢ(x) = Pᵢ(x,A).                       (1)

Thus Eᵢ(Aⱼ)=Aᵢ. The y input can be used in any way. At this row require the following.

* Eᵢ needs x, meaning that no reduct loses it. Nor does Eᵢ reduce to x under any number of unused initial binders, including none.
* Use one of the following two conditions. A free occurrence is **live** if renaming just that occurrence to a fresh name makes that name needed. An occurrence is applied when it is the immediate left child of an application.
  1. No live x in any reduct of Eᵢ is applied. The value Aⱼ can be a function.
  2. Aⱼ is a zero, meaning that it has no abstraction reduct. For **both** observations Oᵢ and Oⱼ, applying A to any proper prefix of the operand list has an abstraction reduct. Empty lists have no proper prefixes. Live x occurrences may be applied.

An application address records just the left and right choices through applications, ignoring binders. Depth is the length of that address.

**Cycle theorem.** Suppose Wₖ=A for unboundedly many k. On every cycle as above there is a row i with the following property. In **every** presentation of Eᵢ(x), even in every further reduct cone, there are reducts in which **all live x** occur at arbitrarily large application depth. More precisely, for each L there is one reduct where every live x has depth greater than L. The conclusion concerns one row for all L and all presentations.

Thus if for every proposed repeated A we have such a cycle and at each row some presentation has a live x of bounded depth in every reduct, the Wₖ have infinite range. Each class occurs just finitely often. This is a condition on the original single F. The cycles and the bounds need not be the same for different A. With the empty observation list at a single row, a single split P(z,z)=F z suffices. Under the first condition the bound is on the shallowest **live** occurrence. The older test for zeros can keep dead occurrences as well. See §6 for the distinction.

**Cost theorem.** The obstruction is more general than depth. In §2 we count different groups of positions where opening the argument of class Aⱼ in a single representative of Aᵢ gives Eᵢ, allowing unused initial binders. Let mᵢ be the supremum of these counts. It is positive. A finite depth bound L as above gives mᵢ ≤ 2^(L+1)−1. Suppose every mᵢ is finite. For each i take **any** representative Rᵢ with a maximal family, and let cᵢ bound the number of parallel rounds from each of its marked arguments needed to meet a reduct of Rⱼ. Such integers exist by confluence. The Rⱼ side costs nothing. Then

1. on a cycle of n rows, every k at A satisfies n(k+3) ≤ ∑ cᵢ,
2. on an infinite path, if k is unbounded at A then the arithmetic means of the cᵢ tend to infinity.

There need be no uniform bound on mᵢ. These are ordinary proofs. [Lean tests](../experiments/captured-arguments/active_lean.py) address the projection of one parallel step at a function value, propagation up to further reduction and the conditional comparison inequalities. They do not verify the whole result or settle [TLCA 25](../research/problem.md).

## 2. Live openings

Write Bₗ(U) for l vacuous initial binders above U. A shifted presentation H(x) of Eᵢ satisfies Bₐ(H(x)) = B_b(Eᵢ(x)) for some a,b ≥ 0. We require H(Aⱼ)=Aᵢ as well. The shifts cover only vacuous binders. No argument is supplied and no η rule is used.

Recall three facts about live names. For the first two see also [Background calls §2](background-calls.md#2-three-facts-about-live-occurrences).

* Give all occurrences different names. Recolouring these free names does not change any redex. One can erase all the dead ones together, since the individual erasures lift and the resulting finitely many paths have a common continuation. Hence replacing any of those dead occurrences by the actual argument there changes nothing up to β, even with the other names kept distinct. For each remaining occurrence its liveness is unchanged, by keeping its private name free in this equality.
* A live occurrence leaves at least one live descendant at every reduct. Otherwise erase the descendants jointly to contradict need at the source. Conversely a dead occurrence cannot acquire a live descendant. With a common fresh name for its copies, confluence still gives erasure at the reduct. Thus one can replace dead copies by actual arguments after each step and still follow a live copy of each original live position. More explicitly, for one step give every resulting copy a separate name. Erase the dead names together or replace them by actual arguments. The other private-name tests are unchanged. Regroup at the next step.
* A live applied occurrence has a live **applied** descendant in every reduct. The application with that free head cannot contract. Any copy retaining the head also retains its application. Joining two presentations now shows that condition 1 in §1 holds in all β presentations and their reducts. Adding and removing unused leading binders preserves this fact, need and the exclusion of Bₗ(x), by confluence under the common prefix. The latter exclusion uses the rigidity of the normal form Bₗ(x).

### How to mark a concrete term

A colour in R=Aᵢ is a finite group of disjoint positions of closed subterms of class Aⱼ. Cutting out the group and putting x in its place must give a shifted presentation H(x) of Eᵢ. Require each such x live. All marks are then away from the initial run of binders, since otherwise the opening would be Bₗ(x). One colour exists in Eᵢ(Aⱼ), by keeping the live positions and restoring the dead ones. There is always at least one live position by need.

Advance R along any reduction. At an interior step, including at the root of a marked subterm, update its spelling. At an exterior step a marked term cannot be the lambda consumed. It is either a zero or at a position that is not applied. The step therefore projects onto the opening. Positions in the body survive unchanged because the marked terms are closed. An argument mark has one copy per use, possibly none. These statements apply also below binders. At the end of the step prune the dead positions in the projected opening, leaving their actual subterms in place. The three facts above give a colour again, with at least one live descendant of each mark. Each retained filling is a reduct of its original spelling. The same actual step works separately on every colour. A step creating a dead applied position need not leave that position safe to mark at the next step.

In particular none of the Aᵢ has a normal form. If Aᵢ had a normal representative N, normalize Eᵢ(Aⱼ) to N by confluence. Some mark survives as a proper subterm. This gives a normal form for Aⱼ of strictly smaller size. Continue along the infinite path or around the cycle repeatedly, impossible in the natural numbers.

### Distinct addresses after pruning

Two colours are separate when their sites neither coincide nor have the following gap. For nested sites replace the inner subterm in the outer one by a fresh v. The forbidden gap is a resulting expression reducing to Bₗ(v) for some l ≥ 0. This includes a gap of binders alone. The groups need not be disjoint from each other.

Call two colours **persistently distinct** if no finite sequence of the concrete updates just defined, including the empty sequence, puts any two of their marks at the same application address. The count mᵢ uses pairwise persistently distinct colours in one R, maximized over R. This property persists along every actual path. We will prove that separation at the start suffices.

Here is the local fact needed when a descendant is pruned. Fix a live outer mark. Open some marked sites inside it, and suppose one chosen new name w is needed **inside** that opened filling. Then it is needed in the whole concrete term with just those openings. Indeed use the outer colour, changing that one filling to its opened version, with w fresh outside. If the old filling was a zero, so is the opened one, since a reduction to a binder would persist on restoration. In the other case the exterior has no live application of its marked arguments. The preceding step argument therefore still works for this changed filling. Use the following detail in applying it with w free. The current exterior always gives the original shifted expression up to β **with w also free**, because all restored positions are dead there. That expression still has no live applied x in the first case of §1, even in presentations containing w elsewhere. The exterior equation used here is only the one in x, without requiring a closed value on substitution. A live descendant of the selected outer site persists. Its filling is a reduct of the opened one and still contains w. A path erasing w is impossible.

If other positions of the inner colour outside this outer mark are opened as well, w remains needed. Otherwise restore just those other fillings along an alleged erasure. This would erase w without the extra openings. The same reasoning allows other disjoint openings within the outer mark, provided the original test of need inside was made without them.

Now track a nested pair from two colours inside each surviving copy of the outer mark. Replacing all the retained descendants of that inner site there by v gives an expression β-equal to the original gap. Exterior steps of the outer mark carry this assertion along. At a step inside it, project through the inner sites exactly as for a colour. Follow separately the descendants of the chosen inner site. Before pruning, the projection gives a reduct of the preceding gap. For an inner copy discarded as dead in the whole inner opening, it is dead also in this local test, by the local fact and its contrapositive. Give the tested copies separate names, restoring unrelated inner marks. If the outside step also copied or pruned outer marks, use the fact at the surviving outer copy **after** the step. Thus the pruning restores only dead positions of this gap. This proves the assertion by induction. If an inner site coincides with the outer one it is the only inner site there. If it reaches a position separated only by unused binders, again it is the only one. This follows just from the form of the common address. Comparable positions with the same application address are separated only by binders. Those binders are vacuous since both subterms are closed relative to the same parameters. Thus at the first equal address the gap reading to all retained copies would be literally Bₗ(v). Confluence gives a forbidden gap at the start. Disjoint positions cannot acquire overlapping descendants. So separation implies persistent distinctness. No converse is needed.

### Counting sites with several openings

Suppose a presentation of Eᵢ has a live x at depth at most L in every reduct. Take any finite persistently distinct family. We show that one can realize a mark of depth at most L for each colour at the same time. A shifted presentation first needs a common prefix of unused binders to join to the given one. Such a prefix on the given presentation preserves the depth bound. On the current opening side these extra binders are outside all the useful syntax. All steps underneath them can be done on the opening itself.

To align one colour, join its opening, with this adjustment, to the chosen presentation. Lift the reduction of the opening through the actual arguments. This works because a variable at a hole cannot provide a lambda. Keep the whole lifted path, with all descendants of the marked holes, before pruning. At its endpoint the live positions give exactly the surviving marks for that colour. One way to see the last point is to give the copies separate names at each step. A dead copy stays dead under later open steps. A concrete path lifted without entering those copies gives the same live test if they are restored early, by the joint erasure above.

There is one subtlety in aligning further colours. An actual contraction may use a **dead** argument that a previously aligned opening still displays. A previously aligned open term need not literally remain the opening of the updated marks. Keep instead for each aligned colour a reduct S of its chosen presentation, with the agreed vacuous prefix, as a record. Outside that prefix the concrete term is obtained as follows.

1. At ordinary x positions put the actual descendants of the corresponding arguments.
2. At some disjoint applications with free head x and at least one operand put arbitrary subterms, possibly using variables bound above. These exceptional positions represent a crossing that the open term could not perform. They are needed only for a row of type 1. All such head occurrences are dead.

For type 2 no crossing is possible, so keep ordinary positions only. In type 1, replacing these exceptional applications preserves the open equation and the liveness of all ordinary x positions, with the latter still open. In fact the dead head occurrences can be erased together. Their neutral applications cannot supply a binder on this path, so replacing each whole application in the given scope still permits the erasure. Restore all other dead x by their actual arguments too. The live ordinary positions are exactly the pruned colour.

To check the record after any further actual step, ignore work inside a filling or exception. At an exterior contraction that works on S, perform it there too, letting the substitutions pass also into the operands of exceptional heads. Copy or erase whole occurrences as appropriate. If an ordinary filling supplies a lambda, replace the application in the record by an exception, keeping the original free head with that operand on the S side. If an exception supplies a lambda, extend it by the next operand, again leaving S unchanged. In the last two cases every affected ordinary mark is dead, since the applied x head is dead and the whole application can be erased with every constituent. When an exterior contraction copies, restore the dead residuals as in the preceding paragraph. The liveness assertions still agree with literal stepwise pruning. Specifically, one may give every surviving ordinary position outside exceptions a distinct name, with all descendants of already dead positions kept separate as well. Restoring the old dead portions before or after the step gives the same β-test on those names. This proves the record invariant. In particular any shallow live x in S really is a shallow mark.

Align the colours one at a time. The records survive the later alignments, and persistent distinctness holds by definition after any of the actual paths. Finally each colour supplies its own address among the 2^(L+1)−1 possibilities. This proves the depth bound, using neither a prefix-free count nor a count of binder positions.

## 3. Prices with changing exterior expressions

Fix k at A. Set W=Wₖ, K₀=k+3 and G(z)=I Q I z. W takes exactly K₀ nonidle steps to G(W), with only the one redex available before the final step. Each parallel round either idles or advances one step. These [prefix calculations](finite-sites.md#1-a-literal-restart-after-a-chosen-delay) use no zero hypothesis. Moreover every proper part of an unreleased W **normalizes**. The only parts not already normal are proper spine prefixes. Give them just their existing arguments. The unused binders and s can fire, but h cannot have received I yet. The resulting body with the guard h still present is normal. This also covers the initial I and the last pending step.

Give a term at row i price at most b by the following inductive rules, decreasing b at a recursive use. Require its class to be Aᵢ.

* **Pending.** Take Oᵢ of a pending form of W after at most b steps. Allow any number of unused binders above the whole observation, subject to the class requirement.
* **Released.** Take any shifted presentation H(x) of Eᵢ with only live x. At each x independently insert a term of price at most b−K₀ at row j. Require b ≥ K₀.

This is an auxiliary set of spellings of a given class. Membership does **not** demand that Oᵢ(W) reduce to the spelling. In particular wrapping an unused binder is not a β-step. We use the prices to bound an actual directed comparison to a separate old representative. Each price is preserved by prefixing or stripping any available number of unused initial binders, whenever the resulting class stays Aᵢ. For a released term the binders stripped must be exterior. One could not already be stripping into the filling at the head, since H would be Bₗ(x). Vacuity on the concrete side implies it for the opening since no variable from that binder occurs in a filling and the exterior constructors are unchanged.

**Pending obstruction.** No reduct of an old Rᵢ with a colour can be pending at row i. It must still have a mark of class Aⱼ, below at least one application. A proper part of the pending core and each subterm of a normal operand normalize, impossible by §2. The other proper possibilities are Oᵢ spine prefixes including the core if there is a remaining operand. Each is applied, impossible under condition 1. Under condition 2 it can expose a binder, whereas Aⱼ cannot. A mark above the observed spine would violate the exclusion of Bₗ(x).

### Propagation to a further reduct

If T has price at most b and T ⇒ U in one parallel round, **some reduct of U** has price at most b+1 at the same row.

For a pending term only the one tick need be considered. The normal operands do not step, and the prefix of binders permits the same single tick. On the last tick the core becomes G(W), but we are not entitled just to declare Oᵢ(G(W)) a layer. Use the open join

    Oᵢ(G(z)) →* J(z) ←* Pᵢ(Oⱼ(z),z).

On the right mark the occurrences of Oⱼ(z) inserted at x. Each is normal with head the free z, so the steps carry, copy or erase these occurrences and are projections of steps with the whole marked subterm replaced by x. Other occurrences of z are left alone. This also works if Oⱼ has no operands, by distinguishing the free occurrences before identifying their names. On the left substitute W and follow just the displayed forward path. At the joint result the indicated holes hold literal Oⱼ(W) of price zero. The remaining exterior, with these holes opened, is a reduct of Pᵢ(x,W), hence a presentation of Eᵢ. Drop the dead marks by leaving the actual arguments there. Restore any initial vacuous binders. This has price at most K₀ as required. No inference about the origins of unrelated matches at a join is involved.

At a released term the parallel projection works as in §2. A parallel root contraction requires the operator to have been a binder **before** the round. It cannot be one of our live holes, by the two alternatives. In the root rule first advance the argument and the body, then substitute. All retained slots are occupied by one-round reducts of their original fillings. The copies can be taken through further reductions independently. By induction on b, extend each surviving filling to one available at the successor price. Prune any newly dead holes. This gives the claim. See `Active.cleanCharge` for the first alternative and [`Sites.charge`](../experiments/captured-arguments/sites_lean.py) for the zero case. In the zero case the same projection simply places each one-round reduct first, before the additional paths inside it.

Iterate this assertion with the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L45). If T ⇒ⁿ U led to a budget b+n after n rounds but an intermediate result needed further reduction, push the remaining rounds through that reduction. The same number suffices to meet a further reduct of U. Thus if T has price at most b and d(T,R) ≤ c, some reduct of R has price at most b+c. Here d is the least number of parallel rounds from its first argument to a join with the second. It cannot increase on reducing the first argument, again by the rectangle. All paths in this paragraph are forward.

## 4. Why the gap between two marks costs nothing

Take one existing colour at row i, with a marked filling Y of class Aⱼ. Let Y′ be its surviving spelling at a reduct. Let V of class Aⱼ be a new mark in the same reduct, with price at most b at row j. Suppose d(Y,Rⱼ) ≤ c. If the two positions coincide or have a forbidden gap, then

    some U of price at most b at row j satisfies d(U,Rⱼ) ≤ c.             (2)

For coincidence use V=Y′. With Y′ outside V and gap reducing to Bₗ(v), substitution gives Y′ →* Bₗ(V). Use U=Bₗ(V). Its class is Aⱼ and the shift is free.

It remains to take V outside Y′. If V is pending then, just as in the pending obstruction, Y′ must be along its initial run of binders. This time the stack is Oⱼ and the mark is from the colour at i. This is the second use of the prefix condition on that edge. Strip the indicated prefix and take U=Y′.

Otherwise take a released description of V. Use weak head factorization on the gap reduction to Bₗ(v), successively below each exposed binder. The final result v leaves no internal work. This gives a path, using just head steps and descents under initial lambdas, to Bₗ(v). Inserting the closed Y′ gives a path to Bₗ(Y′) without working inside the distinguished occurrence. One can keep temporarily opened binder names fresh and put back the binders at the end.

We claim this actual path takes only exterior steps of the released description at row j. Keep all its live holes at the start and during the path follow all their copies without pruning until the end. Up to a first entry into a filling the path also works with all these slots open. At such an entry the open head would be x with some number of arguments below initial binders. With no arguments this is excluded by the condition on Eⱼ. With arguments the head occurrence is live, since it has the rigid head x. This excludes condition 1 at row j. In condition 2 the head filling is a zero. The application has a zero operator, so the top application on this spine cannot disappear. The projected path with the distinguished Y′ replaced by v must still reach just v at this depth or expose another binder. If the selected occurrence occupies this whole spine, it has already reached v and the path stops. Otherwise the spine remains an application with a zero operator even after the replacement. Exposing a binder of that operator with v free would expose it upon restoring Y′. Neither a binder nor the sole v can then be reached. This proves the claim.

So Bₗ(Y′) is available at the same price by advancing the exterior alone and restoring dead positions. Strip the prefix and take U=Y′. We have proved (2) without requiring V to reduce to its inner filling or applying an inverse β-step to Rⱼ.

## 5. The edge inequality

For any chosen Rᵢ of class Aᵢ let pᵢ be the least price of a reduct of Rᵢ. It is finite. Oᵢ(W) has price zero and is β-equal to Rᵢ, so use propagation on a join. Suppose all mᵢ are finite and choose Rᵢ and cᵢ as in §1. The same witnesses are kept for all k at A.

Take a minimizing reduct T at row i. Every old colour persists on the actual Rᵢ path. T cannot be pending. Its released opening gives a new colour with argument prices at most pᵢ−K₀ at row j. If it were separate from all the old colours, it would be persistently distinct from them all, contradicting maximality of mᵢ. Therefore a pair as in §4 exists. Apply (2) and propagation to obtain

    pⱼ + K₀ ≤ pᵢ + cᵢ.                                                     (3)

Summing on a cycle cancels the prices and gives the delay cutoff. Summing for the first n terms of a path gives

    ∑_{0≤i<n} cᵢ ≥ n(k+3) − p₀.

For any fixed k at A the last term is independent of n. If such k are unbounded the means tend to infinity. There is no uniformity requirement on p₀ as k varies. This proves both cost claims. The depth theorem follows by contraposition and the count in §2. More explicitly, on a cycle at a repeated class some mᵢ is infinite. A single bounded presentation of that Eᵢ is already impossible, including one obtained by reducing a prior presentation.

## 6. What can really be erased together

There is a useful simultaneous erasure fact, and a tempting application that fails.

**Fact.** In a finite term cut disjoint arbitrary subterms, putting a different fresh name at each position. Suppose each cut made **alone** has a reduct losing its name, with the other subterms as originally given. Then the expression with all cuts made has a reduct losing all their names. Positions can be below binders. A cut uses a fresh variable, not a substitution of an unbound term back into the scope of the binder.

Fix one name x and its individual erasure path. Starting with all cuts open, follow that path while leaving the other names open. At any stage track disjoint regions where the individual calculation has some expression and the fully open calculation has a variable from the other cuts at the head of an argument list, possibly empty. At an interior reduction skip that reduction on the open side. If a region supplies a binder to an outside application, absorb that application into the region. On the open side this leaves the same free head with another operand. All remaining outside steps replay, including substitutions into the regions and their operands. Use the terms in their actual local scopes and fresh bound names. Discard smaller regions inside one that is absorbed. Thus all remaining x on the open side occur inside operands of other free cut heads. This assertion persists under all further open steps. The guarding applications cannot contract, and a substitution bringing in a new x carries its enclosing guard with it. Join all these calculations. If a cut name remained, a cut head outermost for this guard relation could have no guard. This contradiction proves the fact.

**Failure for newly generated copies.** Take

    D′ = λd x y t.d d x y (x (y t)),          C = K I.

At D′ D′ x y t four head steps give the same expression with last operand x (y t). At y=C the x in such a last operand can be erased, using one more expansion and the C contraction if necessary. The carried x parameter remains. At x=C the corresponding y can likewise be erased. In the fully open expression, iteration keeps prepending x y. Even the old t can never be lost when it is a fresh variable. The initial term with those variables belongs to λI, meaning every binder uses its parameter, a property preserved by β. In a λI term no free name disappears on contraction. The example does not contradict the fact, which asks for erasure of **whole current cuts**. Eliminating the contents of the last operand can first introduce further applications of the two input parameters. Individual tests on those parameters give no simultaneous licence to open them both for the rest of the computation.

In the introduction the term D D x and all its reducts have the free x at the immediate right. Indeed its head computation alternates D D x and (λx.D D x) x. The restricted suffix from weak head factorization preserves the last operand. The operator in either case has no free x, so this is the only occurrence. Thus the second presentation of E in the example has one live x at bounded depth throughout. The live-application test transfers to its first presentation by §2. Allowing the dead occurrence in that first presentation to supply a lambda in an actual calculation is essential.

**Boundary.** We have not shown that every operator admits a cycle of the indicated kind, nor that arbitrary argument changes stay in any finite set of states. The mean-cost condition applies also to genuinely changing normal stacks, but does not bound the price of aligning maximal readings at the new states. A [separate approach](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7819258076) tests varying, possibly divergent operands without that alignment by keeping one argument at an identifiable position.
