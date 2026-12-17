# Independent changes in one application

17 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7815423565) · [Removing powers](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7815759346) · [Equal delay](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7815851939) · [Separate sites](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7815943513) · [Nested control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7816271325) · [Checks](../reviews/background-calls.md)

Use finite pure λβ. A zero, also with parameters free, has no abstraction reduct. Say an occurrence of a free name is **live** if, after changing just that occurrence to a fresh variable, no reduct loses the new variable. Count separately even copies of the same name.

Suppose a closed F takes a zero value and has at least two closed fixed classes. Here is one alternative.

* An explicit sequence of closed fixed points consists of pairwise β-inequivalent terms.
* Otherwise there is a fixed zero A satisfying the restrictions below. In particular they are necessary for a finite fixed count above one.

**At one application.** In a reduct of F z there are proper closed subterms of class A. Changing a group of these to a fixed B before putting z=A can change the answer for **every** B ≠ A. One finite list of such tests suffices, with a possibly different successful test for each B. There are arbitrarily many disjoint groups passing each test separately, even after arbitrary further reduction (§3). This comes from one finite tree of substitutions. It extends the [test inside a particular passive recursion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/passive-recursion.md#5-what-a-passive-recursion-would-still-have-to-do).

**Individual sites.** Suppose in addition every reduct of F z has only one live z. There can be many occurrences and no bound on temporary duplication. There are an integer a ≥ 0 and a template C(x,y) with just one occurrence of each variable, satisfying **openly**

    C(x,A) = F x,                 Fᵃ C(A,y) = Fᵃ⁺¹ y.                    (1)

One can take a=0 if F(Q z) = F z openly and Q A = A imply Q z = z openly. In particular this holds for F injective on closed classes. There is no injectivity assumption in (1). For some fixed e,b, in **every** reduct of D^(e+bj)(F z) there are at least 2ʲ disjoint individual closed occurrences of class A. D is complete development of the redexes present at the start, inside first. Change **any one** of those occurrences to y, then put z=A and apply Fᵃ. The result is F^(a+1+j) y openly. Thus the same delay recovers **every** fixed input by one change. We even get the open template on changing all these sites independently (§5). There is no claim that the simultaneous result is fixed.

**A width test.** At n, take directions for following one path in a term, with a left or right choice at each application. Suppose a finite set of such paths suffices to find z in every reduct of Fⁿ z. The set can depend on n. In the second alternative its size must be at least 2^⌊n/p⌋ for a fixed p. Under the single-live-occurrence hypothesis it must be at least 2^(n−a) for n ≥ a (§6). Failure, for example a subexponential bound along any unbounded subsequence, gives the explicit infinite sequence. This counts paths in **syntax across reductions**, separate from [dynamic supply width](captured-arguments.md). Section 7 gives a rightmost-path example which passes the [two noncoincident readings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/updated-calls.md#1-two-readings-of-the-same-term) for every fixed A but fails even two disjoint readings at every power. Nested marks really can be different from disjoint ones.

These are ordinary proofs. The general problem includes operators with no zero value, operators having several live input occurrences, and unbounded width. We have not ruled out a finite count above one. [TLCA 25](../research/problem.md) is open.

## 1. Where the two open readings come from

Choose a closed normal Q with Q I →* F, where I = λx.x. For example translate F by recursively putting a fresh j in front of each application and abstract over j. More explicitly an application M N becomes j M′ N′. Setting j=I clears all these guards. With fresh binders take

    L = λd q a v w b.q I,     Pₜ = λx.x L Q t (x x),     Uₜ = Pₜ Pₜ.

The first step gives Pₜ L Q t Uₜ and the remaining setup gives Q I Uₜ. Thus Uₜ is fixed, even for arbitrary closed t. Choose the sequence indexed by distinct Church numerals. We will need only a collision for **some two different closed normal tags**. If there is none the indicated sequence is injective. Do not infer the same for arbitrary tags from this argument.

Here are details of [the bare-cut argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/replication-rate.md#1-calls-and-two-ways-to-use-the-input). Follow the two histories to a common reduct. Mark the whole initial call at generation zero. It has no proper redex. When it contracts, mark its successor in the first step and increase the generation. Other steps copy or erase whole marks. Opposite marks at the end are disjoint, since they are different redexes with no proper redex. With p ≥ 1 at least the greatest generation on either path, replace the two sets at generation g by F^(p−g) x and F^(p−g) y respectively. If A is the common class, this gives

    M(x,A) = Fᵖ x,                   M(A,y) = Fᵖ y.                       (2)

Indeed inserting A restores the corresponding calls. On the other side replacing a call by the prescribed power commutes with an exterior step, and respects activation by Pₜ L Q t w = F w. All equalities here are β-conversions with the indicated name **free**. We will call such an M a witness at p. We may take any witness and later minimize p. The two names in M are separate leaves. This distinction will matter.

No power Fⁱ z can lose z. A closed reduct would give the same answer on the two fixed classes. F z cannot reach a binder, since such a binder would remain at a zero-valued input by substitution and confluence. Substitution of a zero for z cannot supply a binder across its boundary. Thus F takes zeros to zeros and all Fⁱ z are zeros. In particular all Uₜ are zeros. For this last conclusion one must check the input itself. Weak head reduction of Uₜ uses the finite setup before looking for the head of F Uₜ. A weak head run at free z in F z either goes on forever or first reaches z with some arguments. In the latter case it re-enters Uₜ before reaching a binder, with the extra arguments still pending. In either case it never reaches an abstraction, by [head factorization](../research/claims/C019.md). Under actual finite fixed count, variable head is excluded separately by [C002](../research/claims/C002.md). The proof does not require that exclusion.

## 2. Three facts about live occurrences

We give the details since the tests concern ancestry and do not assume a normal form.

**Keeping substitutions separate.** In a substitution of zeros for variables, keep a boundary on each inserted subterm. Follow any reduction. A contraction inside a boundary advances just that copy. A contraction outside copies, moves or erases whole boundaries. There is no third case since no copy can reach a binder. On deleting the interior steps one gets a genuine reduction with variables in place of the copies. In the other direction an open reduction works with the possibly different residues at each occurrence. Rename all local binders freshly. For open inserted terms the names they bring are never captured. This proves both statements also under binders, and applies to nested **layers** by keeping one layer at a time.

In particular start with a two-variable M as in (2), or any reduct of it. With y filled by A, join the first reading to Fᵖ x. Project back with y free. The new first reading has the form of an actual reduct of Fᵖ x, with the y occurrences each holding possibly different reducts of A. Do the same for the second reading with x filled by A. The second open advancement lifts on the first reading with its existing fillings. Thus we have one two-variable term T with both actual reducts at once. This works with any fixed finite list of readings, one name open per reading, all others filled by closed zeros. See the Lean check `Background.together`. It allows a prior reduction and arbitrary erasure and duplication. No arbitrary equality on closed inputs was lifted to a free variable.

**Dead occurrences.** Give each occurrence in question its own fresh name. An erasure of one still works with the others named independently, since using distinct variables does not affect redexes. A finite family of such erasures can be joined by confluence, and absent names stay absent. In particular a needed name has at least one live occurrence. One can change all dead occurrences independently to arbitrary terms without changing the β-class, by the joined erasure. An individually live site always leaves at least one live descendant. Otherwise first perform the given reduction with that site named, then erase all its descendants together. Liveness of a variable site in an exterior template is unchanged by filling other variables with zeros, by the first fact applied in both directions. These statements concern **variable leaves**, not arbitrary nested pieces.

**Decomposing a power.** Write Fᵖ z by putting the open zero F^(p−1) z into F u. By the first fact every reduct is an actual reduct of F u with its free u's filled independently by reducts of that child. Each child still contains z. Repeating yields a finite tree of p layers, with leaves z and possibly many children per node. A variable site inside a particular child is live at the root exactly when its own site is live inside the child and the exterior position receiving this child is live. For sufficiency, a path erasing the named site would have to erase all copies of that exterior position or lose it inside a copy which survives. For necessity, replay either erasure. The same proof works at all levels. The boundary of a child has **no dependence on its enclosing binders**, even where it occurs under many of them. See also [the multiplicative live count](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/periodic-retraction.md#1-count-the-surviving-copies).

Consequently under the extra hypothesis of (1) there is one live branch, with one live child per layer on it, in any such reduct. Temporarily duplicated children with no live occurrence at the root need not have disappeared from the syntax. Leaving them at their concrete values in a reading is legitimate by the joint erasure, not by counting syntactic copies.

## 3. Effective groups in one application

Take the common term of §2 at (2). In its first reading consider the closed A marks at the occurrences of y. No mark can contain a whole active or inactive child Fⁱ x or any of its reducts, since each contains x. Any two subterms that meet are nested. Thus each mark is in the background of a **single node** of the layer tree, outside its immediate children. For each node take the actual reduct of F u there, reverting the children to u. Call the result with this node's own marks replaced by w the test Cᵢ(u,w). It has no other free variables. In particular

    Cᵢ(u,A) = F u,
    if Cᵢ(A,W) = A for every i, then Fᵖ W = A.                            (3)

For the implication set x=A and y=W in T. At the bottom the children receive A. If all tests agree, bottom-up replacement using congruence gives A at every node, even though different child copies have different histories. The second axis of (2) gives Fᵖ W. This works with arbitrary W, not just fixed inputs. Thus for any fixed B ≠ A at least one group of actual disjoint closed A occurrences in a reduct of F u changes the value at u=A. The new value need not itself be fixed. The tests need not start from the same reduct, but can be moved to a common one by confluence, tracking each group separately. No mutual disjointness of groups from different tests is asserted.

Here is uniform amplification. In any one successful test, replace each selected occurrence by the same full binary tree of height j, using M in (2) at every branch and A at the leaves. A variable of M may occur several times. Give all copies at the same left/right address a shared name, leaving the 2ʲ addresses independent. At all-A this restores the test. Changing one address to an arbitrary W in every selected occurrence gives Cᵢ(u,F^(pj) W) by induction using (2). For a fixed B the original change is therefore preserved at every address. More generally one of these new groups changes the value whenever F^(pj) W fails that test. This is about **groups**, not yet individual sites.

These assertions hold in real reducts of F u with uniform costs. For each original test choose e so its version with the actual A spellings replaced by one literal A reaches Dᵉ(F u). This is possible by confluence and the triangle property. Choose b with M(A,A) →* Dᵇ A. At the next stage expanding all the leaves once gives a term reducing to the preceding template with Dᵇ A at each old leaf. That term reaches Dᵇ of the preceding template by advancing the exterior too. Equivalently apply b parallel rounds, contracting just the exterior redexes and using monotonicity of substitution on the inserted leaves. Here and below use the following more explicit justification to avoid a boundary issue. If E is the old open template, then

    E[Dᵇ A] →* (Dᵇ E)[Dᵇ A] = Dᵇ(E[A]).

The equality follows by structural induction for one complete development and then iteration. None of the inserted terms at any round is an abstraction, so substitution creates no additional initially present redex across the boundary. The same calculation works with a list of holes. By monotonicity of D under reduction the stage-j template reaches D^(e+bj)(F u). For cofinality and monotonicity see the [parallel comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/replication-rate.md#4-comparison-costs). Use maxima over the finite list if desired. Follow all labelled A sites into any further reduct by §2. Reopening **all descendants** of each selected leaf label at once therefore restores the open tree template up to β. None of the 2ʲ groups can be empty in a successful test.

## 4. Removing the power inside one layer

Assume from now through §5 that F z has just one live z in every reduct. Take the **least** positive p for which there exists an M as in (2). This minimum is over all two-variable terms, not the costs of two particular histories.

Advance the two readings simultaneously as in §2. In T there is one live occurrence of x and one of y. Indeed each reading is an actual reduct of the corresponding power and filling the opposite variable by a closed zero preserves liveness. Leave just these two leaves and put A at every dead occurrence, preserving both open equations by §2. We still use the layer **positions** from the preceding actual reducts. The cleaned term itself need only be convertible to the old one.

We detail how a boundary is read. On the x side let R at depth d be the whole subterm on the live line after d complete layers, for 0 ≤ d ≤ p. Depth zero is the entire T, and depth p the free x leaf. Before the dead sites were changed the distinguished subterm came from F^(p−d) x, including any fillings on the y side. No ancestral boundary on the live x line can be strictly inside a y filling, since that filling was closed. Thus the subterm has a corresponding root in T itself. It is free of all enclosing local names, since the child in the decomposition was independent of them and removing closed y fillings cannot introduce them. Changing dead x leaves **inside** the distinguished child is sound there too. All its ancestor positions were live, so these sites were dead in that child by the product rule. Changing y fillings in the x reading merely changes spellings of A. With R now denoting the subterm of the cleaned T we get

    R(x,A) = F^(p−d) x,                    R(A,A) = A.                     (4)

In the outer d layers replace this whole subterm by fresh v and set all remaining y to A. The result is Fᵈ v openly. Indeed at each layer all other children occupy dead sites and can be filled arbitrarily by the erasure argument. With just the live child left, inserting v gives F v at that layer. Compose upwards. The symmetric statements hold for the y line. The argument prunes only **leaves**. Deleting a whole dead child across both readings could delete the unique live leaf of the other colour.

### One common delay

At p=1 use the cleaned T itself. Otherwise compare the roots of the two **innermost layers**, at depth p−1. They cannot be disjoint. If they were, replace those whole subterms by x and y respectively. Each contains its own tip, and at A each restores to A by (4). The outer readings would give (2) at p−1. This contradicts minimality.

Hence one innermost layer contains both tips, allowing equality of the two roots. Exchange colours if necessary and call the outer of these two the x layer C(x,y). By (4) it gives F x at y=A. Nothing free is left outside C. Its exterior is F^(p−1) on a variable, again by (4) and the outer reading. Reading the y axis through this exterior proves (1) with a=p−1. No cancellation has been made. In particular, a failure to find an actual zero-delay pair does not refute (1).

### When the delay vanishes

Suppose the only closed Q with Q A = A and F(Q z) = F z at a free z satisfy Q z = z. If p>1, now compare the two **first children**, at depth one. If disjoint they already give a witness at one by the same cut. Otherwise let R be the x child containing the y child S. Write the part from R down to S as H(x,v), replacing S by v. It cannot contain y outside S. Both roots are independent of outside binders. Then

    H(A,A) = A,                   F(H(A,v)) = F v.

The second equation reads the two exteriors at depth one, with the tips elsewhere set to A. Hence H(A,v) reduces to v by the hypothesis and confluence. Because A is a zero, this reduction lifts to H(x,v) →* v. The final variable cannot be a reduct of any inserted closed A. Thus R(x,y) = S(x,y) openly, with S carrying both axes. More explicitly S cannot have missed x because then R(x,A) would lose x, contrary to (4). We obtain S(x,A) = F^(p−1) x and S(A,y) = F^(p−1) y, again violating minimality. This proves p=1.

For the stated hypothesis it suffices that F separate each of Ω and I from every other closed class, even if not injective elsewhere. Specialize the open equality at those two probes. Then Q Ω = Ω and Q I = I. The [two-probe lemma](../formal/FrontierResearch/Probes.lean#L117) gives Q z →* z. This argument does not use an ω-rule.

## 5. All sites can be changed individually

Take C from (1). Write T₀=A, Tⱼ₊₁=C(Tⱼ,Tⱼ), with different variable labels available at each leaf before filling. Consider C(z,Tⱼ). It restores F z. After setting z=A, change just one leaf to w. At each branch along its path all unaltered siblings have class A. After applying Fᵃ, either choice of branch can be removed at the cost of one extra F in front of the child, by (1). Formally for any v

    Fᵃ C(v,A) = F^(a+1) v = Fᵃ C(A,v).

Induction on the path gives F^(a+1+j) w. No increase in a is needed when a branch goes right repeatedly. The same development argument as §3, now with C and C(A,A) in place of M and M(A,A), gives the uniform e+bj bound.

In any subsequent reduct, open **all** the leaf labels at once. The resulting template with z still free is convertible to C(z,Tⱼ) with independent variables at its leaves. Each label has just one live occurrence there. For the upper bound, specialize the other labels and z at A and put Fᵃ on the outside. This preserves every live occurrence of the chosen label. Indeed A is a zero, and the entire argument of Fᵃ is also a zero since at w=A it gives A. The exterior Fᵃ needs its input. The result is convertible to F^(a+1+j) w, which has only one live site even after any further reduction. Two live sites in a convertible term would have separate live descendants at a join. For the lower bound, erasing all sites would erase w in the same test. Thus there is one. Put the actual closed residues back at all dead occurrences, jointly by §2. Each selected live occurrence is an actual closed subterm of class A before opening, and they are disjoint. This proves the simultaneous template assertion and the individual tests.

## 6. An exponential test on finite syntax

A route is an infinite string of left and right choices. At an application follow the next choice, at a binder go to the body without consuming a choice, at a variable stop. Use bound names, or keep track of the corresponding binding in nameless syntax. Only a stop at the indicated **free** variable succeeds. Neither the length of the finite part used nor the size of the reduct is bounded. A cover at n is a fixed finite set of routes, at least one of which succeeds on **each** reduct of Fⁿ z. If no such set exists, its minimum size is taken as infinite. No computability of the strings is required.

Suppose a finite open template in k names gives Fⁿ z in every single-name reading, the other k−1 names filled with A. In the i-th reading use the i-th free name for z. Advance all k readings together by §2 so that each is an actual reduct of the respective power. A route succeeding in one of them follows exactly that same path in the common template to the corresponding free name. It cannot have entered any of the closed fillings, which would have no free name there. A single route therefore succeeds in at most one reading. Every cover has size at least k. The argument would also allow a rule choosing a child from the constructors strictly on the path so far. Reading the siblings, or searching the term for z, is not allowed.

For (2), iterate the M template in a full binary tree of height ⌊n/p⌋ with independent variables at the leaves. A variable used several times by M still names just one child. Fill all but one leaf by A. At every step on the path to the remaining leaf, the sibling reduces or converts to A. The root gives F to the power p⌊n/p⌋ on that leaf. Supply the missing F's at the root. This gives the first lower bound. For (1) use a full C-tree of height n−a and put Fᵃ outside. The path proof in §5 gives the second bound.

Equivalently, if a probability distribution on routes gives probability at least ε of success on **every** reduct at that n, then ε ≤ 1/k by the same disjointness. This includes distributions depending on F and n. The event of following a finite successful path is a cylinder, so finite addition suffices. At the default equal left/right probabilities, the mass of the z leaves is the sum of 2 to the power minus the number of application ancestors of each such leaf. It can already be small in examples with one rigid successful route. The uniformity across reductions matters.

### A limitation of the upper bound

In fact the following [dichotomy](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7816539890) does not require a collision. For literal iteration either the all-right route always works, or for a fixed d ≥ 1 the cover size at n is already at least 2^⌊n/d⌋.

If all-right works on all reducts of F z, apply the decomposition in §2 inductively. Otherwise take a reduct on which it fails after d choices. A failure at zero choices would end at a different variable or under an initial binder, impossible. Substitute F^(d−1) z in this reduct. The failing path still fails for **every** route beginning with d right choices. The other option is literal Fᵈ z, on which a successful route **has** to begin with those choices. These are both reducts of Fᵈ z with disjoint sets of successful routes. Insert either option independently in each successive block of d levels, making the same choice at every copy of a block. Use any remaining levels at the bottom. Each fixed route succeeds for at most one of the 2^⌊n/d⌋ choice strings. Indeed success requires it to find a substitution site in the top block, and then the unspent suffix must succeed in the next. Thus subexponential size even along a subsequence works exactly when a single uniform route works. This explains why the [collision bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7816479028) needs more than a pointwise finite cover to give separation.

## 7. Two controls

### Noncoincident but not disjoint

Take any closed N, with no normalization requirement. Put

    D₀ = λs n z.s s n (s s n z),           H = D₀ D₀,          F = H N.

Then F z →* F(F z). The fresh z is always at the end of the rightmost application path in every reduct, even in Fⁱ z for arbitrary i > 0. Here is an explicit grammar. Write a chain ending at v for v preceded by zero or more unary applications B(−), with operators of the forms

    B = H′ U               or               λw.chain ending at w.

The body of the latter contains at least one link. H′ is H or a term λn w.chain ending at w with at least one link in its body. All U's are arbitrary terms in the appropriate scope. For the outer chain the distinguished terminal variable is absent from every U. Inside a w body likewise keep w out of U. Bound names are fresh. One can equivalently build the grammar inductively, allowing the n names from enclosing H′ binders in U.

The initial chain has this form. H contracts to a two-binder form with two links. Applying such a two-binder form to U gives a one-binder form by substituting only into data positions. Applying a one-binder form splices in its nonempty chain. Internal contractions in U are unrestricted. These cases also apply beneath binders and preserve the unique terminal and a nonempty outer chain. Thus F z has one live z and no abstraction reduct. Substituting any closed term still leaves a nonempty chain above it, so every output of F is a zero. The one all-right route succeeds at all powers. By §6 there is no disjoint witness (2) for any fixed A at any p. In particular the normal tagged calls supply an infinite sequence.

Yet at **every** fixed A, the term F(F A) has two separately valid readings of F z. Mark its F A and its innermost A. The marks never coincide under any continuation. Coincidence would lift to F z →* z by projecting out the inner closed zero, impossible by the nonempty chain. This is precisely the nested possibility in [the noncoincidence test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2814db686a2ed6cbe7afd20aafdc1a5a0cd69277/notes/updated-calls.md#1-two-readings-of-the-same-term). It does not suffice for the disjoint conclusion. The power identity itself already excludes a finite nontrivial count by other tests.

One can take N to be the [C007 generator](../research/claims/C007.md). Every reduct of F z then still contains a reduct of N. For the additional detail keep one outer link. Reducts of H have only the bound n as data before it is supplied, with at least one use. After supplying it every top-level link carries a copy of N or its reduct, either as operand or inside a one-binder operator. Contraction copies or advances these data and never removes a last one. Thus the example can keep generating all closed terms without changing its unique rightmost route.

### A one-level cover of size nine

Use the following finite transposition, where brackets denote one explicit abstraction and I is the identity.

    [x] = λk.k x I
    P = λd a b.b (λy h.a (λx g.g h d d [y] [x]))
    R(x,y) = P P [x] [y]
    D = λd.R(d d,d d),      A = D D,       F = λx.R(x,A).

With variables x and y, eleven head steps take R(x,y) to R(y,x) without reducing x or y. Thus R has no weak head normal form even at arbitrary fillings. A unfolds to R(A,A), so F A = A. Also C(x,y) = R(x,y) has both axes at p=1 for this A, each with just one occurrence.

Here one can enumerate **all** open reducts of R(x,y), using bound indices, and verify the resulting finite graph is closed under every single contraction. The [check](../experiments/captured-arguments/background_check.py) and [full set of paths](../results/captured-arguments/background.json) give 54 terms, 86 one-step contractions including under binders, exactly one x throughout, and 15 words to x. Nine are maximal for the prefix order. Each has length at most seven. This finite calculation applies to F z because A is a closed zero, so projecting it always returns such an open reduct, and advancing under the initial λ before the first contraction gives the same possibilities. The initial stage also allows the path R (one right choice), already a prefix of a maximal word. Conversely every word in the open graph occurs by reducing with A inserted. Every reduct therefore has exactly one live z.

The minimum cover at one application is nine. Extend the nine maximal words arbitrarily, and use their pairwise incompatible prefixes for the reverse bound. At n the minimum lies between 9ⁿ and 16ⁿ. For the lower bound, independently concatenate n maximal words by inserting the chosen next reduct at each variable. For the upper bound concatenate words from the 15 plus the single right choice and extend the results arbitrarily. This time use §2 to cover all reducts. Thus even uniformly short paths at one level need not yield subexponential covers.

## 8. What is still missing

The measure in §6 counts a different kind of width from many incomparable dynamic suppliers of one receiver. We proved no subexponential upper bound for all operators. At the other extreme, the disjoint changes of §5 recover each fixed value **separately**, after the same delay. A computation taking two such changes together can leave the periodic set. Turning the certified variable sites into new periodic inputs is a separate problem. An implication from that width alone must first survive examples with deliberately programmed collisions.
