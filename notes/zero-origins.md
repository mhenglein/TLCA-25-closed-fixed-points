# Disjoint calls with prescribed histories

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826194197) · [Labels](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826219631) · [One collision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826286208) · [Cone costs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826332576) · [Two steps](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826357260) · [Provenance](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7826478816) · [Review and reproduction](../reviews/zero-origins.md)

Take e.g. an old term containing 17 closed subterms of class A. Advance any or all of the 17 by any amount. Can every new input at the next application of F be explained by one of these spellings, allowing even 100 more parallel rounds from the new input? Under recurrence the answer has to be **no**. One can put another application in a disjoint live position. Every new input, including every descendant in a finite tree, defeats all 17 sources. The old applications can stay present with their exact spellings. The choices are made on one forward path. A finite count would even allow prescribing any closed β-label at each new origin.

## 1. Setting and conclusions

Work in finite λβ. All equations between terms are β unless literal syntax is specified. A zero has no abstraction reduct. Say a name is needed if no reduct loses it, and a position is live if replacing it alone by a fresh letter makes that letter needed. Assume throughout that F is closed and

    F z needs z and has no weak head normal form.                          (1)

In the finite case above one, these hypotheses follow whenever F takes even one zero value. See [Finite sites §1](finite-sites.md#1-a-literal-restart-after-a-chosen-delay). In particular F takes only zero values under (1). We impose no further restriction on duplication, erasure, nesting, divergence, or application of z.

Take the explicit solutions Uₖ(t) in §2. Fix a class A of such solutions and use A also for a representative. An opening at a closed A subterm means replacing it alone by free z. We use [the filters on these openings](refined-arguments.md#1-refinements-of-an-input), recalled in §3. Fix **any** such filter H containing F. An opening is positive if it belongs to a filter U with

    Hʳ U = H^(r+1)       for some r ≥ 0.                                   (2)

Here F as an opening denotes z ↦ F z. We say a position is positive when its subterm has class A and its opening is positive.

**One collision.** If Uᵢ(s)=Uⱼ(t)=A with i≠j or s≠t modulo β, then there are two disjoint positive positions in a single representative of A. They persist on reduction with possible choice of copies. Thus if for each candidate A even one H precludes a pair, the map (k,[t]) ↦ [Uₖ(t)] embeds all these labels into the fixed classes. This is a computable operation on syntax.

**Repeated class.** Suppose Uₖ(t)=A for unbounded k with t allowed to depend on k. From any spelling of A, continue by reduction in finite stages. At each stage choose b≥1, any finite list of spellings Z of class A, and a minimum k. Include all the class-A subterms at the previous stage if desired. There is a new positive position disjoint from the earlier ones, which are retained with their **literal** subterms. The subterm at the new position admits this description.

* It is an actual reduct of Uₖ(t), with k at least the specified minimum and Uₖ(t)=A. It consists of one whole open layer G(z)=F z filled at **all** its z positions, including dead ones. More precisely the layer is an actual reduct of the fixed G in §2. Every child has class A and is an actual reduct of that same Uₖ(t).
* The description repeats down a finite tree. A leaf is an actual pending stage of this driver, displaying a reduct of the same tag. At every positive depth h, each node Y has cost

      d(Y,S) ≥ h(k+4),       d(Y,Z′) ≥ b for every listed Z →* Z′.         (3)

  S is one fixed target of class A for this entire stage, chosen before k. Here d(X,Y) counts the minimum parallel rounds **from X** in a join with Y. Work from Y is free. No promise on d after reducing Y on the charged side of (3) is made.
* If the total fixed count is finite, some A works for **any** sequence of labels, including choices after seeing all earlier stages. More generally this holds if at each of an unbounded set of k all the labelled solutions give A.

Opening the first children together in the whole term therefore gives C(F z) with C positive. The inner F is **unrefined**. Localizing H at one first child gives a single position with a law as in (2) with r+2 in place of r+1. If F has just one live input in every reduct, one can choose the positions with the ordinary open equation Fʳ C=F^(r+1), so the child group gives Fʳ C(F z)=F^(r+2) z. The exponents may depend on the choices.

In particular a bound on sources at such readings can disprove recurrence, even if the number of disjoint positions is unbounded. These are necessary conditions. We do not know a general source bound, nor how to remove the outer selection. [TLCA 25](../research/problem.md) remains open.

## 2. A label surviving every pending stage

Use a fresh c and fresh unused b at each abstraction. Translate written syntax by

    x* = x,     (λx.M)* = λb x.M*,     (M N)* = M* c N*,     tag(t) = λc.t*.

Take t closed. This construction both preserves and reflects β. Each original redex is simulated in two steps. For reflection, inside the outer binder use the grammar

    D ::= x | λb x.D | D c D | (λx.D) D.

The last alternative is reached after feeding the dummy b. The translation variables x exclude c and the dummy names. The grammar is closed under a step. Substitution at an ordinary binder preserves it. The other possible contraction turns the third alternative with a function on the left into the last. Read the last as an ordinary redex, forgetting the dummy in the second and c in the third alternative. Parsing is unambiguous. Each step reads as zero or one step, so a join decodes to a join. This works under binders.

Every closed subterm of every tag reduct has an abstraction reduct. To see this, a complete D without free c can reach a variable or an abstraction. The third alternative uses c. In the last, reduce the body to a variable or abstraction and then contract, using induction also on the argument if needed. The remaining partial pieces are binders or contain c. At a closed piece a free variable result is impossible. The [Lean check](../experiments/captured-arguments/origins_lean.py) verifies these properties. In particular the translation works on divergent syntax. A nonconstant closed λ-map cannot have this same cleanliness on arbitrary inputs. Substitute a closed zero for a free input. Unless the open expression can lose that input, a closed zero remains as a whole subterm by projection.

Choose a normal closed Q with Q I →* F as in [Finite sites §1](finite-sites.md#1-a-literal-restart-after-a-chosen-delay), and I=λi.i. Write Iᵏ on a spine for k separate arguments. Put

    Pₖ = λu₁ … uₖ s v h.h Q I (h s Iᵏ s v h),
    Rₖ(v) = I Pₖ Iᵏ Pₖ v I,          Uₖ(t) = Rₖ(tag(t)),
    G(z) = I Q I z,                   K = k+4.

The K head steps yield **literally** G(Rₖ(v)). This proves fixedness at every raw closed v. The phases before release are pending. A parallel round there can advance the separate v and either take one tick or keep the pending age. Indeed until the v binder fires, the driver outside the argument has just its one spine redex. After that the only recursive-looking expression is under the still-bound head h. The final h step releases both G and the restart, with the current residue of the tag. Every such restart is also a reduct of the **original** Uₖ(t), by advancing its operand alone.

A pending stage of Uₖ(t) has no proper closed zero. Each proper application prefix can expose a binder, and the remaining pieces are normal, in the tag, or have a free h at their head. The age before h still has its tag under that h. At all earlier ages v is the penultimate operand. The last age has a binder directly on the left of the final I, and all earlier ages have an application there. Literal equality of pending stages therefore recovers a common tag reduct. It also recovers k. Before s receives its argument one sees Pₖ immediately before v. After s, the remaining prefix before v is a binder, and after v there is just the last stage. In both cases the two occurrences of Pₖ inside h's body determine k by their binder count.

At **finite fixed count**, for each fixed k, Rₖ as a function of raw closed v takes just one β-value. Here is the [finite range argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/7eb71ed61b0afbcdc5c53d0781356755fc48c89d/notes/finite-sections.md#2-from-a-collision-to-an-argument-that-cannot-disappear). Otherwise enumeration of joins to a finite list of inequivalent representatives would give a decidable β-invariant set separating two closed inputs. Simulate computations returning 0 or 1, returning those two inputs respectively. This would recursively separate the two halting outcomes, impossible by diagonalization. This application uses the raw λ-map on **all** inputs. Infinitely many labels taking one value by pigeonhole alone would not suffice. Now take a class recurring at unbounded k.

## 3. Individual openings and their products

We recall exactly what is needed from [Refined arguments §§1-3](refined-arguments.md#1-refinements-of-an-input). Work with the monoid of open classes c(z) needing z with c(A)=A. Multiplication cj means c(j(z)). Every member is a zero by restoring A. A refinement h≤g is witnessed by a two-name term D with D(z,z)=g(z) and D(z,A)=h(z). A filter is nonempty, upward closed, directed downwards and here always has localization. Localization means that at **every** presentation of every member some one z position, keeping A at all others, still gives a member. Products are upward closures of products of members. There is a filter H containing F. The product is associative and has identity the singleton at z.

For use below recall why projection and localization are compatible. A closed zero cannot supply a binder. Every step either advances such a subterm or acts on its exterior, moving, copying or dropping whole occurrences. This applies separately to different cuts on **one** concrete path. Conversely exterior steps with the occurrences replaced by letters can be lifted, keeping the actual fillings. The same projection works with open zeros and fresh binder names. A live letter in such a product comes from a live exterior site and is live in its own insertion, and conversely. Give variable sites distinct names. All their individual erasures can be joined since renaming changes no redex. Hence a needed name has some live site, which in turn always has a live descendant. Erased names never return.

A position supports U if its content has class A and its one-hole exterior belongs to U. It persists along any reduction by tracking all its copies, localizing U on that common opening, and restoring the other copies to their actual updated values. This works simultaneously for disjoint positions. No individual label is put on **all** descendants.

Call U neutral if Hʳ U=Hʳ and positive if (2) holds. An exponent can be increased. For an outer position with exterior c supporting U and a nested position with exterior cj supporting V, factor V=U′B with c∈U′ and j∈B. This is [factorization](refined-arguments.md#factorization-at-a-specified-boundary), which also applies to equality of the two positions using j=z. Indeed the gap fixes A and needs its input because cj does.

* If U=U′ we have agreement. Neutral then neutral gives a neutral gap B. Neutral then positive gives a positive gap. Positive then positive gives a neutral gap. Positive then neutral gives H^(r+1) B=Hʳ for some r. These are substitutions of equations at one common large exponent. No cancellation is used.
* Otherwise [separate the filters](refined-arguments.md#separation-at-a-common-representative) by advancing c at a **free** variable. The resulting open reduct has distinct single openings in U and U′. Lift the steps with the original outer subterm at every copy. The U copy keeps the outer position. In the U′ copy keep the original inner position. Its exterior belongs to U′B=V. Thus we have two disjoint positions with the prescribed labels. When one outer contains several mutually disjoint inner positions all disagreeing, separate all the distinct exterior filters together. In a copy used for several of the inner positions these were already disjoint. Any other positions outside the original outer term persist by tracking their groups.

### Two disjoint powers from a collision

Take a collision as in §1. Follow both reduction paths to a common reduct. On each arm track the whole pending driver from generation zero, keeping the mark at a pending tick or an interior tag step. At release move it to the one fresh child at generation one greater. Exterior steps copy, move or drop whole marks. The end marks of opposite arms are disjoint by §2, since pending stages cannot agree or have a proper closed zero.

Take p≥1 at least the greatest generation on either path. At each endpoint mark of generation g put F^(p−g) x or F^(p−g) y according to the arm. The resulting term M has

    M(x,A)=Fᵖ x,                    M(A,y)=Fᵖ y.                            (4)

Restoring A gives the class of the corresponding closed calls. On the open arm the reading is preserved by release since G(F^(p−g−1) x)=F^(p−g) x. All other steps preserve it by the marked projection. Every power needs its input. Localize Hᵖ on each of the two groups in M(A,A). We have two disjoint positions supporting Hᵖ.

**Consequence if no disjoint neutral and positive pair exists at A.** Two disjoint neutrals are then impossible. Replace the content of one by a term of class A with a positive, e.g. F A. Its inner positive preceded by a neutral is positive and the other neutral remains. Also there is no filter B with H^(r+1) B=Hʳ. If there were, in each of the two positions from (4) insert j(A) for any j∈Bᵖ. Each group of j inputs now has its opening in Hᵖ Bᵖ, which is neutral by the displayed law iterated p times. Localize at both to get disjoint neutrals. This argument uses arbitrary representatives to **rule out** the two equations. It is not a step on the forward path promised in §1.

### One collision suffices

Suppose no representative of A has disjoint positives. Then it has no disjoint neutral and positive pair either, by inserting a positive at the neutral. Use the preceding exclusions.

Minimize the number of nodes in a representative of A having two **neutral** positions with contents actual reducts of Uᵢ(s) and Uⱼ(t) respectively. Root coincidence gives a witness by confluence. Disjointness and disagreement are impossible for those neutral positions. Their gap is neutral, so in a minimum one position is the root. Otherwise take the larger content as a strictly smaller representative with the same two requirements.

For either content there are two possibilities. It is pending, or it is a reduct after a first release. In the latter case it has a proper positive position with an actual reduct of **its own driver**. In fact the release was G applied to an actual restart. Project the remaining reduction through that closed zero, and localize H in the resulting layer. The selected site cannot be the root by (1). A positive thus chosen inside the inner neutral position is also positive relative to the whole.

The outer content cannot be pending. It cannot properly contain a closed zero and, at equal roots, two pending stages would have to agree or the other content would have a proper closed zero. If just the inner content is pending, compare its neutral position with the outer content's positive child. Disjointness and disagreement are excluded. The pending term cannot properly contain the child. The other order, including equality, gives the excluded equation H^(r+1) B=Hʳ.

Thus both are released. Their two positive children have to overlap with agreement, or they give disjoint positives. Their gap is neutral. Now take the larger **child** as the new representative with two neutral positions, one its root. It is strictly smaller since both children are proper. Each child already came with an actual path from its own driver. We did not infer a join of the drivers at either child. The minimized witness expressly allows two nested positions. This contradiction proves the first conclusion.

## 4. Extending a finite family on a forward path

We first keep only the positive outer positions, with no requirement as yet on their contents other than class A. Once allocated, each may be independently advanced inside before it is held. This is the only use of the next argument in §5.

### With a disjoint neutral and positive pair

In the starting cone join forward to a representative with such a pair. Track both positions on that representative's arm. Inside the current neutral reserve join its actual content forward to the same pair representative, and localize the two surviving positions there. Prefixing their labels by the reserve's neutral label gives one more positive and the next neutral reserve. All earlier positives were outside the reserve and remain literally untouched. This construction can start with an empty family. It need not preserve an arbitrarily prescribed initial family that did not leave a reserve.

### Without such a pair

We can start with any finite disjoint positive family. For the empty case obtain one by joining to F A and localizing. Suppose now there is at least one position. We have the exclusions of §3 by taking two distinct delays at A.

Use **one-child price** from [Refined arguments §4](refined-arguments.md#4-disjoint-positive-positions-at-unbounded-delays), with d=1. For a chosen U=Uₖ(t) of class A price a term at q by either

1. a neutral exterior with one literal hole containing a pending stage of age ≤q, with any actual reduct of tag(t) in that stage, or
2. a positive exterior with one literal hole containing a term priced at q−K, where q≥K.

These prices do **not** require the whole priced term to be a reduct of U. Adding a neutral exterior preserves price by multiplication. Stripping one also preserves it. Compare its position with the child of the certificate. Disjointness and disagreement are both excluded. In case 1 the cut cannot be properly inside the pending term. The gap down to it is neutral. In case 2 a positive outside the neutral cut is impossible, even at equality. The gap down to the child is positive. Thus the inner term exposed by stripping has the claimed certificate.

One parallel round from a term priced at q has some further reduct priced at q+1. Project the round through the one child. All its copies received a one-round reduct. Localize the old label at one copy, restoring the others. In case 2 use induction on price within this copy. In case 1 use §2. At release we have exactly G at the new restart. The input of G supports H and this restart has price zero, even after the tag advance in that round. Prefix the surrounding neutral freely. By the [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L45) the same upper bound q+j holds up to further reduction after j rounds.

Write φ(X) for the least price attained **somewhere in the cone of X** for X of class A. It exists by joining to U and propagating from price zero. For any neutral one-hole N and any X,Y of class A we have

    φ(N(X)) = φ(X),                   φ(Y) ≤ φ(X) + d(X,Y).                (5)

For the first inequality from left to right use a minimizing reduct inside X and add N. Conversely take a priced reduct of N(X), project its path through X and localize the same neutral label on a surviving X′. Strip its exterior, giving a priced reduct of X. For the second assertion start from a minimizing reduct of X. Push the charged rounds through the path to it. Propagation lands in the cone of Y. In particular (5) holds along arbitrary chains of these comparisons with neutral insertions and removals free, adding just the paid costs.

Write R for the current whole term. Choose k with Uₖ(t)=A and K greater than d(Z,R) for every old positive content Z. Use this k to define φ. At a minimizing reduct T of R follow the old family and localize. Each retained Y is a reduct of its original Z. The pending certificate is impossible by comparing its neutral with any old positive as in §3. Thus a new positive child X is priced at φ(R)−K. By (5) any chain from X to R costs at least K. If it met any selected Y with agreement, the gap would be neutral. Since d(Y,R)≤d(Z,R) by the rectangle, (5) would give a cheaper chain. Hence every meeting disagrees.

Now use the simultaneous separation of §3 on this actual T. If an old position contains X use that exterior. If X contains several old ones use X's exterior for all. Otherwise there is nothing to separate. We obtain a forward reduct W with a new positive disjoint from the selected descendants of all old positions. This step alone need not retain the earlier spellings.

### Hold only the selected old descendants

On the full trial path R →* T →* W track **all** copies of every old position of R. The final selected old positions are among them, by construction. Replay the path, omitting only steps inside those old boundaries and their copies. Each skipped interior path is recorded. An exterior step can still be taken since a closed zero can never be its operator binder. An erasure deletes the corresponding record and a copy duplicates it, with later internal steps possibly different. At the end, on every copy except the selected old ones, perform its own postponed path. This includes any surplus old copy that contains or lies within the new site. The resulting term W₀ is reached from R, agrees literally with W outside the selected old positions, and W₀ →* W by the remaining interior paths.

The selected old positions in W₀ have their original contents and all the required exterior memberships since other retained contents changed only up to β. The new disjoint site is literally as at W and its exterior membership also persists. If two old positions had the same term, the records still distinguish the two occurrences. There is no claim that W₀ lies in T's cone. This proves the extension. The calculation has used only forward projection and replay, including when a different copy of an old position was needed to create the new one.

## 5. Fill a newly allocated position from one driver

We now leave the one-child price entirely. Fix the new positive position of §4. Work inside it alone. Its class is A. We have a finite list of earlier sources Z, chosen before this part. Join the current content forward to F A, obtaining S. Every reduct of S has a proper closed zero. Indeed on the F A arm keep a boundary on A and follow it. The open layer still needs its letter, and cannot reduce to the letter itself by (1). Thus some proper zero remains. **Discard this marking.** We use S only as a target. Choose k large enough in the repeated class, with the requested label if applicable, so that

    K = k+4 ≥ b + d(Z,S)            for every listed Z.                      (6)

Put U=Uₖ(t) for this choice. Independent of §4 use [all-child price](finite-sites.md#2-paying-only-for-restarts). A term of price q must now be an **actual reduct of U** and have one of the following certificates.

* A pending stage of age at most q, with a reduct of tag(t).
* For q≥K a reduct of G(z), with **every** z occurrence filled by a term of price q−K.

The identity of each tag is inherited from U, but the fillings can differ. One parallel round advances this price by at most one at the actual endpoint. For the first case use §2, including release with tag work. For the second project through every one of the closed zero fillings. A root contraction substitutes after the parallel substeps. Each surviving filling receives just a parallel substep on its own original filling, even if duplicated. This is [the layer computation](../experiments/captured-arguments/sites_lean.py), where the exterior syntax also advances by a genuine parallel round. Apply induction on price inside the fillings. Every reduct of U has some price by propagation starting at zero.

Minimize this second price q among actual reducts of U also reached from S. There are such terms by confluence. Take a minimum term T with a witnessing tree. By §2 and the proper zero in every reduct of S, the root has to be a whole G layer. A node Y at depth h is priced at q−hK **from U**. If d(Y,S)<hK, propagation would give a cheaper term in this same intersection. Hence

    hK ≤ d(Y,S) ≤ d(Y,Z′) + d(Z′,S) ≤ d(Y,Z′) + d(Z,S).

For the middle inequality push the rounds from Z′ through its reduction on the first join and concatenate. For the last one use Z →* Z′ and the rectangle again. Together with (6) this proves (3). No common descendant of the different Y's is required. All children are read on the driver's arm of the join. No child on the F A arm has been matched to one on the driver arm.

Put this T at the new site using its path through S. It is disjoint from all old sites. This completes a stage and can be iterated. With exterior C∈U₀ satisfying (2), the whole group gives C(F z) since the inner layer has open class F. Localize H inside the layer if desired. The resulting single opening belongs to U₀H, with Hʳ U₀H=H^(r+2). These memberships say nothing about arbitrary other fillings of the same holes.

**One live input.** Run §§3-4 directly with ordinary open equations instead of filters as in [Nested arguments §2](nested-arguments.md#2-two-laws-for-an-opening), taking E=F. A neutral or positive opening then has one live input in every reduct. Two would persist in the equation after adding the required power and contradict that property for a power of F. This also applies to the power readings in (4). Thus retain the unique live copy at every selection, with no change of the open equation since the other copies can be erased jointly. In the gap calculation there is always agreement. In §4 without a pair every intersection is therefore already impossible before separation. In the reserve case just use the ordinary neutral and positive laws. This gives the claimed exact equations, separately from the general filter conclusion. It does not infer equality from membership in a filter.

## 6. What this tests

For instance, to exclude finite count above one under (1), it suffices at each candidate A to find H and a starting cone where every disjoint sequence of such positive positions, with their earlier contents held, eventually has a stage whose **every** whole F reading has some first child within a fixed budget of the descendants of one of finitely many earlier class-A terms. The theorem permits a finite source list and budget chosen at each stage from the history before the next allocation. A bound just on the syntax of F or on the number of kinds of subterms is not such a hypothesis. The charge concerns actual finite starting terms, not an upper bound on their generation by an unrestricted program.

The bet on disjointness can be tested another way. A single missing pair at every candidate gives the embedding of §1 regardless of the size of the older power bound. Neither test currently handles an arbitrary program making unboundedly many fresh origins. In particular a closed zero can be β-distinct from another even if their observable behavior is identical. The arguments here compare actual finite conversions. A next question is whether one can force the labels to occur already in the open F z itself, independently of which refinements are available.
