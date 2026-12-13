# One doubled binder and independently usable groups

13 December 2026 · TLCA25 / duplication-groups · [issue 80](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/80) · base d726166ec9ef48ca8252fef555a16a527b99747e, including 7d54198

## Route before implementation

Use [Q001](../research/questions/Q001.md), [A043](../research/approaches/A043.md) and [A046](fixed-descent.md). Work in finite pure β on all closed untyped solutions. First distinguish the number of different indices from the number of separately usable groups, allowing an index to repeat. Abstract two selected sets of sites. Look for a binary term with the repeated class as a two-sided identity on fixed inputs. Test the converse by repeated substitution and copying one site. Replay labels through arbitrary further reductions. Test identity as a negative control and a literal classifier as a positive control.

For the restricted syntax, use [the separation argument in issue 79](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cd49eb9d20c4398c43b406779b6900639504ff9c/research/approaches/A047.md). Compile the actual order-three image of a classifier. Generate its projection and its padded code from a finite description. Prove a forward unfolding independent of the tag by following the two supplies in A043. Make the classifier link the projected points. Check the direction of the bounded comparison, the original syntax of the tags and reflection on all solutions.

Separately test [C022](../research/claims/C022.md) and order-three transfers. Try a constant replacement for canonical seeds at a fixed argument using open terms and renaming to separate copied occurrences. Distinguish a rule valid in its application context from a free-standing seed equation. Keep ordinary proofs, Lean verification and finite checks separate. Bounded failures are UNKNOWN. The paired-return search is outside this investigation.

## Result

**The syntax does not bound the groups.** There is a closed normal G of simple order three, with the input used once, one binder used twice, one unused and all others used once, such that

1. all the actual padded solutions of G in A046 lie in **one** class X,
2. G has countably infinitely many other closed fixed classes, and
3. at X any finite list of indices works, **even with repetitions**. One can obtain all the separately usable groups of a repeated index by copying one marked site. At every other fixed class no group works for the identity observation. Yet every fixed representative eventually contains every one of the same seeds permanently.

There is another G under the same restrictions with countably infinitely many classes and at most one group per class for the identity observation. That bound is attained. Thus unbounded multiplicity at one class is consistent with infinitely many other classes. It does not decide [Q001](../research/questions/Q001.md). Neither example bounds or enumerates the fixed points by restricting the solutions to typed terms.

**For the unchanged A043 image of C022 the answer is zero at the lifted canonical class.** [Section 8](#8-no-padded-tag-of-the-unchanged-image-is-canonical) proves that no actual padded solution projects to that class. [Section 9](#9-testing-the-known-escape-classes) excludes the known escape family too, even with arbitrary closed tags. [Section 12](#12-the-projected-padded-points-are-pairwise-distinct) proves that different indices give different projections. At each hit the sharp bound for direct groups is one. [Section 13](#13-testing-the-projection-against-direct-c022-tags) shows that the projected family and C022's own direct padded family are disjoint.

**Both maps are unique on fixed classes.** [Section 16](#16-changing-the-inverse-maps) proves that every pair of closed inverse maps gives the same answer at each index, and indeed on every closed fixed input. The reason is specific to C022. Any closed term that reaches every C022 fixed class from fixed inputs acts as identity on those inputs. [Section 20](#20-exact-seeds-and-controls) gives the exact criterion across programs and an injective counterexample when coverage is dropped.

**An injective closed self-map cannot fix one direct padded class and move another.** In fact, [§23](#23-one-padded-output-forces-identity) shows that reaching even one direct or projected padded class from any fixed input forces identity on the entire fixed set. This includes the canonical class. Without injectivity a constant map gives the requested split.

Sections 1 and 2 give a general test and the sharp bound for the identity example. Sections 3 and 4 construct the unbounded example. Section 5 tests C022 itself. Proofs use pure β, capture-free substitution, fresh bound names and finite terms up to renaming. Application associates left. Arrows →* allow zero or more steps anywhere. Write ≃ for β-conversion.

## 1. Which sites count together?

Use the literal [A046 seeds](fixed-descent.md#two-changes-to-one-value). For closed F put P = (λz.F) U₀, with [the original generator](../formal/FrontierResearch/AllPoints.lean#L41), and q(P) the normal [Church tree](../formal/FrontierResearch/Factor.lean#L117) of the compiled syntax. Define

    r = λz q.q J S K I z       J = λu v.u v        S = λa b c.a c (b c)
    K = λa b.a                 I = λa.a            uᵢ = λx.x(x(…x))   (i+1 copies)
    Vᵢ = λv p y.y (v v uᵢ r q(P))                  Rᵢ = Vᵢ Vᵢ
    readᵢ(a) = a uᵢ r q(P)     Tᵢ = readᵢ(Rᵢ)      A(Y) = λp y.y Y.

Thus Tᵢ is exactly Sᵢ(P) in A046. The halves Vᵢ are normal, Rᵢ → A(Tᵢ), and readᵢ(A(Y)) →* P Y → F Y. In particular Tᵢ →* F Tᵢ. This uses forward decoding, including [forward bracket abstraction](../formal/FrontierResearch/Generator.lean#L38). Write Fix(F) for **all** closed Y with F Y ≃ Y.

Take a closed observer H and W ≃ H X with X fixed. A group at i is a set of literal Rᵢ sites in W. Replace exactly that set simultaneously by A(Y). Require the result to be convertible to H Y for **every** Y in Fix(F). Select sites before Y. For several groups require pairwise disjoint sites, testing each group alone. Distinct indices cannot overlap, since the halves are normal and the seeds are distinct redexes. Repeating an index requires separate sets of positions. If H separates two fixed points, no successful group is empty. We count nonempty groups when giving bounds for identity, always assuming at least two classes there.

At i this test forces W ≃ H Tᵢ by choosing Y = Tᵢ. Conversely starting with H Tᵢ the argument seed works. Confluence and propagation below give a successful group eventually from every representative W ≃ H Tᵢ. This is [Live.exactClass](../formal/FrontierResearch/FixedDescent/Live.lean#L87). A regenerated copy is not by itself evidence of this property.

**Propagation with repeated indices.** Give each group its own free variable, abstracting all its sites by that variable. Substitution of the original seeds recovers W exactly. Along any reduction the same template construction can be continued, with one variable per group. An outside contraction performs the corresponding substitution on the template, possibly copying or deleting variables. An inside contraction must unfold a whole seed. Replace just that occurrence of its variable a by A(readᵢ(a)). The original substitution gives the true reduct. Every tested substitution preserves its value up to β, because both Rᵢ and A(Y) satisfy

    a ≃ A(readᵢ(a)).

This accounts for different generations of the same label at once. It never assigns an unmarked identical copy to a group. The new positions are disjoint because they are variables of a single term. This includes steps under binders. The [Lean argument](../formal/FrontierResearch/DuplicationGroups/Copies.lean) covers parallel steps, with renaming under each binder, and their finite sequences.

If one representative works, join it with any other representative. Start the groups on the first side and propagate them to the join. They work in every reduct of the join. This statement does not prescribe the groups before the join on the other side.

## 2. The exact test for repeated copies

For a fixed X call b a binary context with identity X on Fix(F) if b has two free slots and

    b(Y,X) ≃ Y ≃ b(X,Y)       for every Y in Fix(F).              (1)

This imposes no law on b(Y,Z) away from these two lines. The following alternative is for the identity observation at a fixed class X. It allows the choice of a representative and counts groups, including repetitions.

* If no Tᵢ represents X, the maximum is zero.
* If some Tᵢ represents X and (1) fails for every b, the maximum is one.
* If some Tᵢ represents X and (1) holds, there is no finite bound. Any finite list of indices representing X works. The conclusion holds after applying **any** H and starting at **any** W ≃ H X, eventually in every further reduct. For a constant observation the tests may be vacuous.

**Proof.** Given two groups in W ≃ X, the test in §1 places both indices in X. Replace their sites symbolically by A(x), A(y) with fresh x,y. This defines b. Inserting X in either slot restores all the corresponding seeds up to β. Changing the other slot alone proves (1).

Conversely build a binary tree from b with one leaf per requested group. At the leaves put the indicated Tᵢ. By (1) the value is X up to β. Changing one leaf to Y gives Y, by induction along its path. All sister subtrees still give X. Use separate labels for the seeds from separate leaves, retaining the label on every copy introduced by substitution into b. Apply H outside. Now use propagation and confluence from §1. The empty list needs no sites. A single leaf works without b.

For a list repeating i, replace every leaf in that tree by readᵢ(a) for **one** fresh variable a. Bind a around the resulting observed tree and apply to Rᵢ. The single marked argument is copied by one contraction. Split the copies by their leaves after that step. This gives arbitrarily many separately usable groups from one original occurrence. It does not say that replacing the unsplit argument before contraction has the same effect. Such a replacement changes every leaf at once. The proof uses no diagonal law b(Y,Y) ≃ Y and gives no rule for arbitrary joint changes.

A collision Tᵢ ≃ Tⱼ with i ≠ j already gives (1). Apply [Probes.axes](../formal/FrontierResearch/Probes.lean#L330) to P at one sufficient depth. Restrict both inputs to fixed points, on which every iterate of P acts as identity. Thus the same example supporting many different indices also supports arbitrarily many groups **of each one**. See [Width.lean](../formal/FrontierResearch/DuplicationGroups/Width.lean), in particular `twoIff`, `extract`, `fromOne` and `many`. Its parameter n counts labels 0 through n inclusive.

**Consequence for finiteness.** With at least two classes, a finite maximum at a class hit by a tag forces the maximum to be one. No other index can land there. If infinitely many indices have such a finite maximum, their classes are pairwise distinct. In a finite counterexample to Q001 all but finitely many indices would therefore land in classes with unbounded multiplicity. This inference counts different indices separately from groups of one index.

**Negative controls.** For F = I the laws would hold on every closed term. [Probes.noClosedAxes](../formal/FrontierResearch/Probes.lean#L175) excludes this, even with different anchors. The maximum at each Tᵢ is exactly one. For example (λa.Ω (readᵢ(a)) (readᵢ(a))) Rᵢ makes two literal copies. With Ω = (λx.x x)(λx.x x), neither copy alone can yield I because Ω never exposes an abstraction. This last illustration tests copying only. It makes no claim that the starting value represents Tᵢ.

If closed maps p,q induce inverse bijections on fixed classes, (1) transfers in both directions. Use q(b(p(Y),p(Z))) with identity q(X). Only congruence and the two inverse laws on fixed points enter. Thus **A043 applied to identity** has the same bound of one at every one of its own padded tags, and has infinitely many classes. [Transfer.identityBound](../formal/FrontierResearch/DuplicationGroups/Transfer.lean) checks the upper bound given the two maps. `Width.single` attains it on the image's own padded solutions. We did not infer any identity between tag histories.

## 3. An order-three program whose own padded tags all agree

**Ordinary proof.** Use [A047 §§1–4 at d27299a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d27299a50db56f95efed086c67b18f8845517803/research/approaches/A047.md) from [issue 79](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/79). We need the following specific statement. For the literal [C021 classifier](../research/claims/C021.md) C = λx.L(x), take a set of closed terms containing all **literal ends** E tₖ and E (d tₖ). Suppose a single finite b suffices for each term in this set to reduce in at most b parallel rounds to L(U) for some U in the set. Then C has infinitely many pairwise inequivalent fixed classes outside every class represented in the set. A047 also allows a comparison in place of the reduction, and only needs the bound for fixed members. We give forward paths for every member.

For clarity, the measure is the least number of parallel rounds from a new delayed solution to a common reduct with any term in the set. The other side is unbounded. By parallel diamond, advancing the set member to L(U) adds at most b to the measured side. The new solution has b+1 compulsory rounds before reaching a binder is possible. Discard these, then force the remaining left term to the exposed output L of the new solution. Diamond adds no cost on this left side. [A047 §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d27299a50db56f95efed086c67b18f8845517803/research/approaches/A047.md) follows the input through the stages to obtain a cheaper comparison against U or a literal end, contradicting minimality. Repeating with the new solution adjoined proves the stated infinitude. A bound after switching to arbitrary convertible representatives would not justify the first step.

Use t₀ = λf x.x, s = λn f x.f (n f x), tₖ₊₁ = s tₖ and d = λt.t₀. Write F = C_E for this classifier with arbitrary closed E. In the rest of this section G is the **A043 image of F**, while P, Rᵢ, readᵢ and Tᵢ of §1 are computed for **G**, so P = (λz.G) U₀. The classifier will enumerate the projections of these very Tᵢ.

### A forward calculation for the projection

Fix deterministic choices in [A043](../research/approaches/A043.md). Use the forward S,K,I compilation of F with every I expanded to S K K, giving a tree T(S,K) →* F. Assign occurrences from left to right and use the first spare K for erasure. The names below distinguish the A043 terms from §1.

    L₂ = λa b.b                   A₀(Z) = λt a b c.t (a c (b c)) Z
    B(Y) = λu k.k u u K Y         R(Y) = Y L₂ I I I
    U(X) = X I (λa b c d.d)       D(X) = X Q I⃗
    G = λx t V.t (x N(V) I⃗)       J₀(Z) = λt V.t (N(V) B(A₀(Z)))
    π(X) = R(U(D(X))).

Here N(V) is the normal coding of A043's Q with one fresh parameter per application or binder. N(I⃗) →* Q. Call the [two-input expression of A043 §2](../research/approaches/A043.md#2-two-copies-supply-as-many-leaves-as-needed) M(p,q). We use literal directed reductions, valid for fresh open inputs too.

    D(G X) →* Q (D(X))                  Q X →* B(M(X,X))
    M(B(Y),B(Y)) →* A₀(T(Y K,K) (Y (K I) I I I)).

Indeed the first follows by substituting the parameters. The second unpacks the only doubled pair twice. In the third, the first block supplies two copies of B(Y) and c. Each next block uses B(Y) B(Y) C →* C B(Y) B(Y) K Y. The chosen K discards the surplus at the end. All these steps leave Y untouched. In particular Y (K I) I I I →* R(Y). A043 gives inverse maps π and J₀ on **all** fixed classes. On arbitrary inputs the same inverse equations are not needed.

Replace uᵢ in both halves and the last application of Tᵢ by one formal argument u. Write X(u) for the result. As in §1, X(u) →* G X(u) without evaluating u. Abbreviate

    V = D(X(u))           W = M(V,V)           Z = R(W).

In this calculation V is one term, separate from the parameter list in G. Then

    V →* Q V →* B(W)
    π(X(u)) →* R(U(B(W))) →* Z
    W →* M(B(W),B(W)) →* A₀(T(W K,K) Z).

In particular W K →* S, since the last argument of A₀ is discarded. Hence

    Z = R(W) →* T(W K,K) Z →* T(S,K) Z →* F Z → L(Z).            (2)

There is no circular reduction hypothesis. The two copies of V are reduced to B(W) by the first line, leaving each newly introduced W untouched. At each of finitely many S leaves the calculation for W K stops after erasure. This supplies a finite path (2) independent of u. It shows why copying the pair does not control the number of usable groups.

### One finite program E

Let w(t) = λx.t x x. For t = tₖ this reduces to uₖ, and for t = d tₖ it reduces to u₀. We want E t →* π(X(w(t))) without reducing t. The projection contains the program Q and the list of identities. Their syntax depends on E too, so generating only the code of P would leave a gap.

Use the [finite syntax computation in A047 §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d27299a50db56f95efed086c67b18f8845517803/research/approaches/A047.md). For a closed term B with normal Church numeral ⟦B⟧ coding it, set E' = B ⟦B⟧ **as syntax**. Construct C_{E'}, its A043 image G', the literal P' = (λz.G') U₀ and the literal Π' = λx.π'(x) from the same compilation. Two fixed closed programs g and h on Church numerals compute

    g ⟦B⟧ →* q(P')                  h ⟦B⟧ →* q(Π').

These are total operations on finite syntax codes with a default closed term for an invalid code. In addition to A047's constructors and bracket abstraction they require counting occurrences, expanding a finite number of supply blocks, assigning their variable indices, traversing Q with a counter for fresh parameters and emitting one I per parameter. Each is a finite traversal or bounded iteration on a computed integer. Use de Bruijn indices, shifting under new binders. The normal tree output converts correctness of the numeral computation to forward reduction by confluence. No program inspects the syntax of a supplied λ-term. All syntax is built from the numeral input.

Let Tpl(u,q) be the explicit expression X(u) with the three occurrences of q(P) replaced by q. Define

    B₀ = λb t.(h b J S K I) Tpl(w(t),g b)           E = B₀ ⟦B₀⟧.

Expand the displayed templates before binding. Neither g nor h contains B₀ as a constant. Decoding the first result gives Π = λx.π(x) by forward compilation. The three copies of g ⟦B₀⟧ yield the **literal** q(P). Two initial substitutions, these fixed calculations and applying Π give the desired forward path. Take the set in the separation theorem to consist of the actual ends E t and the corresponding Z of (2) at u = w(t), for t among tₖ,d tₖ. Each reaches L(Z) by one of two finite open paths. Substitution preserves each step without evaluating t. Thus the larger path length bounds the cost in parallel rounds. No bound on evaluating the index is required.

### Read back the classes and groups

By construction E tₖ ≃ π(Tₖ) and E (d tₖ) ≃ π(T₀). Both projections are fixed by F. The [realization law](../formal/FrontierResearch/Links.lean#L226) gives

    π(Tₖ) ≃ F (E tₖ) ≃ F (E (d tₖ)) ≃ π(T₀).

Apply J₀ and the inverse laws to conclude Tₖ ≃ T₀ for **G's own padded family**. By separation the classifier has infinitely many classes outside its ends. Their lifts are distinct and outside T₀, by applying π. Finite syntax bounds the cardinality by ℵ₀. A043 gives exactly the required binder counts, normality and an order-three type for G.

Use §2 with X = T₀ and any H,W. This gives the groups with repetitions. For distinct indices this also yields the exact original [Live.Batch](../formal/FrontierResearch/FixedDescent/Live.lean#L47) conclusion via [Live.collect](../formal/FrontierResearch/FixedDescent/Live.lean#L50). [Transfer.obstruction](../formal/FrontierResearch/DuplicationGroups/Transfer.lean) checks this last inference **assuming** the maps, the two list calculations and infinitude of the classifier. Lean does not supply the compiler, self-description or cost proof.

## 4. A mark that is unavoidable but unusable

For the G of §3, every representative of every fixed point has, for each i, a reduct all of whose further reducts contain Rᵢ. In contrast, by §1 the identity test has no usable group at any class except X.

To see this, take H = Π. It separates fixed classes by the inverse laws. The literal E t₀ represents Π X. Advance it by §3 to an endpoint D whose further reducts all support a nonempty group at i. For **any** fixed X′ of F, one [classifier block](../formal/FrontierResearch/Links.lean#L199) gives

    X′ ≃ L(X′) = λa.item 0 X′ →* λa.stage 0 (E t₀) ((item 1 X′) (gAt 0)).

Here stage k M R means fₖ (a M) R and item k M means stage k M gₖ, using the [classifier notation](../formal/FrontierResearch/Stages.lean#L144). Reduce the displayed entry E t₀ to D **before** joining with X′. No list membership of X′ is needed.

The [stage and tail argument](../formal/FrontierResearch/FixedDescent/Saturation.lean#L68) keeps a reduct of D, hence Rᵢ, in every continuation. A complete block moves the current entry into the first item of the tail. A visible entry lies under a variable. A pending binder opens to a smaller stage containing the old entry in its tail. In a nonempty tail the item cannot expose an abstraction, so the two children reduce separately. Induction on endpoint size covers arbitrary steps under the pending binder. Renaming there cannot manufacture a closed seed. [Retention.stages and allClasses](../formal/FrontierResearch/DuplicationGroups/Retention.lean) check this for arbitrary classifier parameters and any chosen closed subtree.

Now J₀ inserts X′ under a variable-headed normal context with exactly one hole. For [Address.At](../formal/FrontierResearch/Address.lean#L24) pass under λt V, go right twice past t and N(V), under λu k, right past k u u K, under λt a b c and right past t (a c (b c)). All four operators have variable heads, so the hole keeps a reduct of X′. This syntax check supplies the extra `place` hypothesis in `Retention.forced`. Inverse laws alone would not supply that hypothesis. For any fixed representative of G take X′ to be its projection. Join with the lift by confluence. Thus the assertion holds for all of them. Each seed [generates every closed term](../formal/FrontierResearch/FixedDescent/Live.lean#L98), and their sizes grow without bound. So every such representative is a universal generator and none is recurrent. A return to a term smaller than a permanently present seed is impossible.

## 5. C022 and its order-three images

There are two different notions of uniformity at the canonical seeds in [A046](fixed-descent.md#the-c022-test). For C022 the **same literal replacement at every generation** suffices at all endpoints, even after arbitrary copying. For an escape target it cannot satisfy the **bare layer equation** used by `Live.Ready` on that canonical history. In contrast §3 meets both requirements with the actual padded seeds of G.

### A two-sided identity in C022

Use C from [C022](../research/claims/C022.md), with its original outer box B₀(z) = λv.v z, its own list and its own numbering. Denote the class of entry zero by X. All fixed point combinators applied to C give X. The two literal ends at zero, P₀ and Q₀, both represent X. Write jₖ(Y) = fₖ (a Y) gₖ for an [item](../formal/FrontierResearch/Stages.lean#L152), with a bound in the following expression. Put

    b(Y,Z) = B₀(λa.f₀ (a Y) (j₁(Z) g₀)).

Expanding g₀ once in C Y gives b(Y,Q₀). Taking a complete outer block in C Z gives b(P₀,Z). This proves (1) at X, and each input occurs once. [Canonical.axesAt](../formal/FrontierResearch/DuplicationGroups/Canonical.lean) checks these equations. It does not identify X with a padded solution of C.

### Uniform substitution in a call

Here P★ = (λz.T) U₀ for T = λh f.f (h f). Use Rᵢ★, readᵢ★ from §1 for this **one** program. Write Lᵢ = readᵢ★(Rᵢ★). In [CanonicalSeeds](../formal/FrontierResearch/FixedDescent/CanonicalSeeds.lean#L13) these are literally `program = pad step U` and `choice i = Probes.sol program i`. `isFpc` proves the fixed point combinator law at a fresh variable. Fix any closed F. With x a variable define

    callᵢ(x) = readᵢ★(x) F             layerᵢ(x) = A(readᵢ★(x)).

Two open calculations justify working at this particular argument.

    callᵢ(layerᵢ(x)) ≃ F (callᵢ(x))
    callᵢ(A(λf.Y)) ≃ F Y ≃ Y           for Y in Fix(F), f fresh.

The first follows by decoding to T before supplying F. The second independently makes the same choice A(λf.Y) for every i and every generation. More generally one may substitute any closed term z with callᵢ(z) ≃ Y, including Rᵢ★ when Y = Lᵢ F.

**Claim.** In any closed term given by a context b with finitely many labelled calls callᵢ(Rᵢ★) in its holes, mark the displayed seeds, one label per hole. Follow them along any finite reduction as in §1. At the endpoint replace all descendants of each selected label by its own A(λf.Y), with Y fixed by F. Leave unselected labels alone. The result is convertible to b with Y in the selected holes and the original calls elsewhere. The positions are chosen independently of all these targets. The context need not use its holes linearly.

**Proof.** Abstract the current marked seeds as free variables xₖ, one per label with index i(k). Maintain the following invariant for this open term t.

* For some context d, t ≃ d[callᵢ₍ₖ₎(xₖ)].
* On every assignment of fixed points to its holes, d agrees with b up to β.

Start with d = b. An ordinary β-step on the open term preserves the assertion. A marked unfolding substitutes layerᵢ(xₖ) for **one occurrence** of xₖ. It is essential to justify this partial substitution before using the first open equation above.

First give that occurrence a fresh colour and retain its old label as a projection. Let t' be the new term. Rename colours back to labels. Join the resulting t with d[callᵢ₍ₖ₎(xₖ)]. Lift the left reduction to t' by following the same redex positions. Renaming free variables neither creates nor destroys redexes. On the right, a call has a free variable at its head with four **closed** arguments. It cannot turn into a binder. Every step therefore either reduces an argument or is a step of the surrounding context, carrying whole calls by substitution. This factors the right endpoint as a reduct of d with each surviving hole occupied by a call, possibly with reduced arguments. Extra arguments outside those four belong to the surrounding context. This works under binders, since the free head stays free and the four arguments are closed.

The coloured left endpoint is identical to this endpoint after forgetting colours. Each free head in it thus lies in one of those same call positions. Its four closed arguments cannot contain a hidden free colour. Restore their original forms up to β and abstract the calls. We have t' ≃ d'[calls with colours], where forgetting colours in d' gives a reduct of d. Consequently d' on inputs repeated according to the old labels still agrees with b.

Now substitute layerᵢ(xₖ) for the fresh colour throughout and leave all other variables alone. The first open equation changes the corresponding calls into F applied to calls. Incorporate those F applications into the new context and forget the extra colour. Fixed inputs erase the effect of every added F up to β. This restores the invariant at the next generation, even when the chosen occurrence had several descendants at the join or none. Induction proves the claim by the second calculation. No extension of β by a rule at closed arguments was used.

For C022 take F = C. Use the tree of §2 with the binary context just proved and with leaf values Lᵢ C. These all represent X, including repetitions. Apply an arbitrary H and join with any representative of H X. The claim gives uniform groups in every continuation, with A(λf.Y) in each selected group. A target outside X exists by C022. Under identity each group is nonempty. The earlier substitution depended on depth. This one only requires a full call. The direct seeds of C have a different program.

### Why the layer test is stronger here

If z ≃ layerᵢ(z), then U = readᵢ★(z) satisfies U ≃ T U. At a fresh variable f this gives U f ≃ f (U f), so U is a fixed point combinator. Thus callᵢ(z) ≃ X at C, excluding every C022 escape point. This remains true for the descendants of this original call by §1's replay with the bare equation. In particular the successful uniform term A(λf.Y) for an escape Y fails that equation. [Canonical.strict](../formal/FrontierResearch/DuplicationGroups/Canonical.lean) checks the contrast at the call. [Calls.keep and reflect](../formal/FrontierResearch/DuplicationGroups/Calls.lean), [Context.pull](../formal/FrontierResearch/DuplicationGroups/Context.lean) and [Uniform.expandSafe](../formal/FrontierResearch/DuplicationGroups/Uniform.lean) check the argument under binders and partial changes of colour. `Uniform.atEveryReduct` gives one endpoint template for all assignments whose full calls are fixed. `Uniform.c022` checks the persistent group test for every C022 menu and arbitrary observers.

### Which statements transfer?

For any order-three image of C with closed maps p down and q up inducing inverse bijections on fixed classes, use H after q as the observer at C. The lifted anchor is q(X). Every fixed target Z of the image has p(Z) fixed by C and q(p(Z)) ≃ Z. The same literal canonical seeds Rᵢ★ therefore work with A(λf.p(Z)) in all representatives of H(q(X)), eventually in every continuation. An image escape still cannot be reached by the bare equation from a lifted canonical call, since projecting would identify that escape with X. The two-sided identity transfers by §2. `Uniform.lifted` checks the positive conclusion assuming the two closed maps. This applies to [A037](../research/approaches/A037.md), A043 and the explicit closed selector maps in [C023](../research/claims/C023.md).

For the direct test at q(X) this yields an exact conditional conclusion. If even **one** padded tag of the image lands there, arbitrarily many groups of that one index work by §2. If no tag lands there, the maximum is zero. No assertion about the number of distinct padded indices there follows. The first handoff left membership for C022 and its unchanged A043 image open. Section 8 now excludes every padded tag at both anchors. Section 3 establishes that membership for a different, explicitly constructed classifier and its own A043 image.

## 6. Checks, scope and next question

**Ordinary proof.** The order-three construction uses the A043 compiler, the two open forward paths, the computation of both syntax trees, [A047 at d27299a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d27299a50db56f95efed086c67b18f8845517803/research/approaches/A047.md) and the protected position of the lift. The A047 proof is a separate dependency outside this base. These arguments and the application to every actual image need mathematical review before integration. No claim in the shared records has been changed.

**Lean at [the first handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/tree/f1e61fa44c17686ef17bde210dd8c3498167f3b5/formal/FrontierResearch/DuplicationGroups).** The eight original modules cover replay, extraction and construction of the binary context, the sharp identity control, canonical calls in C022 and the conditional transfer and retention statements. In particular `Transfer.obstruction` assumes the inverse maps, the two literal list equations and infinitude of the classifier. `Retention.forced` assumes the protected place, the equations at entry zero and a point separated by the projection. The [scoped check](../experiments/duplication-groups/check_formal.py) compares exact types and axioms for [110 declarations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f1e61fa44c17686ef17bde210dd8c3498167f3b5/results/duplication-groups/declarations.txt), including 83 theorems, then runs `leanchecker` on each module. Of the 110, 37 use no axioms, one uses only `Quot.sound`, 67 use it with `propext` and five also use `Classical.choice`. The shared audit and import list are unchanged.

**Finite diagnostics.** The [control](../experiments/duplication-groups/control.py) checks five fixed S,K trees, with no random input. It constructs the normal syntax, checks closure and counts every binder. For the supply test it substitutes V = d d with d = λv.Q (v v), so V → Q V. The [recorded results](../results/duplication-groups/control.json) give nine steps from V to B(W) in each case and 60, 116, 176, 206 and 348 steps from Z to T(S,K) Z. Each de Bruijn step is replayed independently with names using the [E001 checker](../experiments/fixed-descent/control.py). Negative controls distinguish K I from I and copy E001's R₂(I) in Ω a a, where changing either site leaves the other and the inert head. These tests do not run the self-description or establish the general typing, cost or separation claims. The limit is 512 contractions per selected segment. A stopped path or exhausted bound is UNKNOWN.

From a clean committed checkout with Python 3.12.5 and Lean 4.33.1 run

    out=$(mktemp -d /tmp/tlca25-duplication-XXXXXX)
    python3.12 experiments/duplication-groups/control.py > "$out/control.json"
    cmp results/duplication-groups/control.json "$out/control.json"
    python3.12 experiments/duplication-groups/operands.py > "$out/operands.json"
    cmp results/duplication-groups/operands.json "$out/operands.json"
    LEAN_NUM_THREADS=1 python3.12 experiments/duplication-groups/check_formal.py
    LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$out/base"

The last command checks the existing shared inventory in a new checkout and records source hashes. The two finite tests and the scoped Lean check cover the new paths separately. Sections 10, 14, 21 and 26 give the inventories at the later handoffs. See [issue 80](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/80) for the revision and handoff.

**Question from the first handoff.** Does any actual padded solution of the unchanged A043 image of C022 project into C022's canonical class? See §§7–9 for the answer. The general finite case of [Q001](../research/questions/Q001.md) remains open.

## 7. Follow-up route for the unchanged image

Starting from [the question at f1e61fa](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/f1e61fa44c17686ef17bde210dd8c3498167f3b5/notes/duplication-groups.md#6-checks-scope-and-next-question), keep C022 and the A043 maps unchanged. Try to exclude *any* projected tag from the canonical class. If equality holds, the direct test can redirect a reduct of the canonical point to a chosen escape. To refute this, allow even more edits on just the canonical side of a comparison. Check that the edit preserves finite head observations, factor the resulting reductions to their exact endpoints, and follow the untouched escape through the list. The delicate case is a newly assembled seed at the head, before the generic call exposes its argument. Check that case on open terms and test the need for the observation hypothesis.

## 8. No padded tag of the unchanged image is canonical

**Theorem (ordinary proof).** Let C be any of the actual C022 functions `Canonical.outer (Canonical.data m)`, with any chooser satisfying [Choices.Menu](../formal/FrontierResearch/Choices.lean). Use A043 on **this C**, without the self-description of §3. Let G be its output, π its projection and ι its lift. For every i and every closed fixed point combinator Y,

    π(Tᵢ) ≄ Y C,       Tᵢ ≄ ι(E t₀).

Here Tᵢ is literally the §1 padded solution for G. The same conclusion holds for the direct padded solutions of C itself, using the identity for both maps. More generally G may be any closed program with a closed projection and lift inducing inverse maps on all closed fixed classes of C and G. Thus the result includes the other definable transfers in §5. It settles the membership question there and in §6. This exclusion alone does not count distinct classes among the Tᵢ. Section 12 separates them. As in [C022](../research/claims/C022.md#scope), an open generator with a closed output representative would give a closed generator of that same class by closing its free names with I.

**Instantiation of the maps.** In [A043 §§1–4](../research/approaches/A043.md), add a subscript 43 to the names there to avoid clashes. Use the closed abstractions of

    π(X)  = R₄₃(U₄₃(D₄₃(X)))
    ι(Z) = C₄₃(B₄₃(A₄₃(Z))).

On a fixed input to G, D₄₃ lands at a fixed point of Q₄₃. Every such point lies in the image of B₄₃ because Q₄₃ always produces that shape. U₄₃ therefore recovers a fixed point of H₄₃, itself in the image of A₄₃. R₄₃ recovers a fixed point of C. Conversely the three constructors carry fixed points up in reverse order. The first two inverse checks are R₄₃ ∘ A₄₃ and U₄₃ ∘ B₄₃, using the two image facts in the other direction. The final composites D₄₃ ∘ C₄₃ and C₄₃ ∘ D₄₃ act by two iterations of Q₄₃ and G respectively, hence as identity on the required classes. Congruence follows from application. These are precisely the [six fields of Maps](../formal/FrontierResearch/DuplicationGroups/Transfer.lean#L11). This instantiation uses the ordinary A043 proof. It does not assume that a designated site survives the compilation.

The proof will separate a *modified computation* of a canonical point from an ordinary computation of one escape point. All fixed point claims and all equalities in the theorem still use only pure β. The modifications serve only to compare finite syntactic histories.

### The one change that equality would allow

Write X for entry zero of C022. Fix any one of the [escape points](../formal/FrontierResearch/Canonical.lean#L195) D and put Y₁ = ι(D), a fixed point of G. For a proposed index i let V be the closed normal half Vᵢ of §1 for G, R = V V and B = A(Y₁). We allow a step at **any** literal R, replacing it by B. Write ⇒* for finite sequences of these edits and ordinary β-steps, in all contexts. Both R and B are closed.

Suppose π(Tᵢ) ≃ X. Take X →* U ←* π(Tᵢ). By §1 and [Live.advance](../formal/FrontierResearch/FixedDescent/Live.lean), some disjoint occurrences of R in U can be changed to B. This gives U ⇒* U′ ≃ π(Y₁) ≃ D. Join U′ and D by ordinary β. Thus there is a finite term Z with

    X ⇒* Z ←* D.                                                   (3)

Only the direct test on the observed point π(Tᵢ) is used. We do not transport an edit through an inverse map. We will rule out (3), even if new copies of R are edited anywhere along the first path.

### Observations unchanged by the edit

Use [finite views](../formal/FrontierResearch/BohmView.lean#L123) with holes. An observation may see a λ, or a variable with an exact number of arguments and views of the arguments, after finitely many β-steps. This includes any prescribed β-normal form in full, and each test for n successive unary applications of a free variable f.

Call a term hidden if after **any** substitution for its free variables it cannot reach either a λ or a variable head by β. The body of the inner classifier, before binding a, is hidden. Indeed with any terms substituted, each complete eight-step block starts another stage with a new current entry and a longer tail. At all intermediate stops the head is an abstraction with at least one argument. The head steps never inspect a, the payload or the tail. Ordinary [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) excludes any other weak head form.

Changing one hidden term to another preserves every finite view in any context. Mark the two terms in the same position. A step within a mark can be ignored on the other side, since reducts stay hidden. Other steps use the same redex on both sides. A hidden term cannot supply its operator across the boundary. Substitution preserves hiding and may copy or discard marks. A view at the endpoint can see at most a hole on entering a mark. Run this in both directions. The conclusion also holds up to β on either side by confluence.

In particular every fixed Z′ of C is convertible to C Z′, hence to

    box(L(Z′)) = λv.v (λa.item 0 Z′).

Only the hidden body after λa varies. By the inverse maps, Tᵢ ≃ ι(π(Tᵢ)), and π(Tᵢ) and D are both fixed by C. Thus R → A(Tᵢ) and B agree on all these observations in every context, even before the assumed equality. This uses that ι is a term context. No extensional equality is inferred. Every ⇒* path therefore preserves exact β-normal forms when they exist, reachability of a λ, and all the unary f tests. [Views.lean](../formal/FrontierResearch/DuplicationGroups/Views.lean) verifies the hiding argument, including stability under substitution and the normal-form implication.

### Exact factorization in the presence of edits

A literal edit can first become possible **after** work in the two children. For the head calculation admit one extra move, called a jump here,

    (λx.u) v  ↝  B       if λx.u →* V and v →* V.

It may also occur with more arguments on the right, which are kept. The tests on both operands use ordinary β. This move is already a path in ⇒*. It includes the original edit. Requiring a syntactic λ on the left ensures the chosen position is always the first β-redex on the spine when doing a head step.

**Factorization.** Every M ⇒* N factors to that same N by head steps (β or a jump), then by ⇒* only inside the final spine arguments and inside the body of its head abstraction, if present. The prefix stops at a λ without arguments or at a variable head, or earlier. In particular moving steps does not replace N by an arbitrary convertible endpoint.

[Jump.factor](../formal/FrontierResearch/DuplicationGroups/Jump.lean) checks the proof. Use the indexed parallel steps of [WeakHead](../formal/FrontierResearch/WeakHead.lean) with a jump at the root as an additional case. Its cost is one. Substitution preserves both tests, since V is closed, and inserts no extra copies into the closed result B. The β root case still charges the argument's cost once per surviving occurrence in the contracted body, plus the body's cost and one for the root. Hence a parallel step either works only inside the spine or splits off a head step and reduces its cost by one. In the jump case the remaining step is reflexive. Induct on cost.

To pass from one parallel step to a sequence, an inside round followed by a head step merges into one parallel step. At a jump, the earlier head operator was already a λ, and each earlier operand still has normal form V by the observation argument. Hence jump immediately, leaving the parallel changes of the remaining spine arguments in place. The β case is the ordinary parallel root rule. Split again and induct over the head prefix to postpone the inside round. Induction on the number of rounds proves the factorization. Every recursive use below factors a path to its actual endpoint. We need no confluence of ⇒*.

### Getting past a generic head

For this argument call p **productive at f** if it has no free variable except possibly f and for every natural n it β-reduces to fⁿ u for some u. Here f⁰ u = u and fⁿ⁺¹ u = f (fⁿ u). These are unary applications, with no other arguments at those n nodes. This is just the family of finite tests above. Every p ≃ f p passes by confluence. A productive p cannot be a λ, and if it starts with f then it must be f q with q productive. We allow arbitrary discarded computations inside p. Productivity asks for no fixed point equation after a modification.

We need the following small observation about **full normalization**, distinct from reaching a λ. Allow an auxiliary step in open syntax, with f kept free and all binders fresh,

    f u w  ↦  C u w.

It may act within any context. If the starting term was productive at f it stays productive. In a reduction testing n unary f nodes, track the selected overapplied occurrence. While it survives its head is the free f with at least two arguments, so it cannot provide a β-redex across its boundary. Ignore steps inside it and replay outside steps with substitution, copying and erasure as usual. No surviving occurrence can coincide with one of the requested unary f nodes, or with its variable operator. Hence it can be filled arbitrarily without losing the test. This proves the assertion for every n. The auxiliary step is only used on open syntax to prove productivity, never as a conversion rule.

**Lifting a full normal form.** Suppose a term t, possibly with other free names, has t[f := C] →* N with N β-normal. Then t can reach that very N by ordinary β and the auxiliary steps. To see this, follow a normalizing head calculation on the specialized term. Each original head redex of the open term specializes to the corresponding β-step. When the open head is f, there must be at least two pending arguments. Indeed C and C u can expose a λ, but neither has a **full** normal form, even for open u, because the inner stage stays hidden. So take the auxiliary step at the first two arguments. This changes nothing in the specialization and the next head contraction at C is an ordinary β-step. When a λ is reached with no arguments, normalize its body by the same reasoning. At another variable head normalize the arguments separately. This terminates by induction on the size of N, then on the remaining head steps to the first weak head form. The latter prefix exists by ordinary factorization of the given path to N. Each auxiliary step is paired with the next β-step. At the end all observed heads and binder positions match N exactly.

**Exposure lemma.** If p is productive at f and p[f := C] ⇒* Z with Z a λ, there is a productive q such that

    box(L(q[f := C])) ⇒* Z.                                       (4)

Factor the given path. Follow its finite head prefix while representing the current term by an open productive p specialized at C. Until the open head is f, every β head step lifts directly. If a jump occurs, its two open operands specialize to terms with the full normal form V. Apply the lifting lemma to the two operands within the open term. The β and auxiliary steps keep the whole term productive. Now replace V V by B there. This preserves all unary tests by the observation argument. The new open term specializes **exactly** to the result of the jump. Continue with the remaining head steps. This argument covers jumps in the chooser too.

[Unary.liftNormal](../formal/FrontierResearch/DuplicationGroups/Unary.lean) proves precisely the consequence needed for the jump by a different route. It relates the open and specialized terms, allowing a bare f to face a term convertible to C, a unary f to face one convertible to C applied to an arbitrary argument, and an overapplied f to face anything. Pull the reductions on the specialized side back through this relation. At a normal endpoint [Normal.noNormal](../formal/FrontierResearch/DuplicationGroups/Normal.lean) rules out the first two exceptions. The remaining replacements preserve the unary tests, as above. For the open no-normal-form claim one can close any proposed normal form by substituting constants with at least as many unused binders as there are nodes in the form. Any new applications at those constants consume at most that many binders and still normalize. This would contradict the hidden stage in a closed call. A hypothetical normal form for bare C similarly gives a normalizing application.

The head prefix cannot stop at an abstraction while the open term still has a β-redex on the spine, since the inside suffix preserves that spine. Therefore the open term must reach f q with q productive. At C applied to q[f := C], no jump is possible since C has no normal form. The ordinary contraction exposes precisely the box in (4). This proves (4) without a bound on the chooser's running time.

### The literal sources that the list can expose

Use the notation in [C022](../research/claims/C022.md) and [the eight and six head rows](../research/approaches/A022.md#4-the-head-steps). Write Θ = d d with d = λx y.y (x x y). For this subsection use Fₛ,Gₛ for the two internal recursors, keeping G for the order-three image. Let

    List = { E tₖ, E (d₀ tₖ) | k ≥ 0 },
    Good = List ∪ { p[f := C] | p productive at f }.

Here d₀ is the constant map to the initial index. List contains the **literal** source terms, not their β-classes. Claim (4) holds for all of Good. For E t in List the exact [initial head path](../formal/FrontierResearch/Canonical.lean#L138) is

    d d P t → (λy.y (d d y)) P t → P E t
            → (λx.pick x C) t → pick t C.

Here P = λr x.pick x Cᵣ with r as enumeration parameter, and E = Θ P. The first two head operators cannot normalize to V by their visible shapes. In the third step the argument E cannot normalize to V. Otherwise E t₀ ≃ V t₀ would reach two leading binders, whereas by [leftChoice and next](../formal/FrontierResearch/Canonical.lean#L168) it reaches a box with body headed by its bound variable. In the fourth step t cannot normalize to V. It is convertible to [literal data](../formal/FrontierResearch/Data.lean#L138), whose application to fresh b,c yields either b alone or c with two arguments. V b c starts with a λ. Thus no jump competes with these four head steps. They are compulsory to reach a binder. The term (pick t) f is productive by the chooser law at this literal index, so (4) applies thereafter. This check does not exclude edits inside the terms passed as arguments.

For the internal recursors [Rows.actual](../formal/FrontierResearch/DuplicationGroups/Rows.lean) checks the two blocks. In [the table](../research/approaches/A022.md#4-the-head-steps) inspect the first β-redex on each spine. One failing operand suffices.

| Rows, numbered before contraction | Operand that cannot normalize to V |
| --- | --- |
| Both 0, 1 | The second d, then the abstraction λy.y (d d y) |
| Fₛ at 2, 3, 4 | The arguments Fₛ, Fₛ, Gₛ respectively |
| Gₛ at 2, 3, 4 | The arguments Gₛ, Fₛ, Gₛ respectively |
| Both 5 | The index tₖ |
| Fₛ at 6 | The argument a M with free head a |
| Fₛ at 7 | The pending abstraction just before the tail is substituted |

Indeed, if Fₛ reached V, the stage Fₛ t₀ (a I) a could reach a variable head a by substituting those three arguments. If Gₛ reached V then Gₛ t₀ could reach a λ. Yet the ordinary six steps take it to an application whose operator is a stage. That application cannot reach a λ. Confluence excludes the proposed reduct. Similarly applying the pending abstraction at row 7 to a would give a λ if it reached V, but it continues the ordinary stage, which cannot do so. The index test uses the same data calculation as for E. For example one can apply the data to I and a constant returning I after two inputs. The result is I in either case, whereas V on those two arguments has a variable applied to an argument under its λ.

Induct on the length of a proposed augmented head prefix. Each completed Fₛ block starts another such block. After six Gₛ steps we have a stage applied to one more argument. Its head path stays inside that stage, since the stage cannot reach a λ. There is no restriction on subsequent edits in the inside suffix.

### Following the escape in the untouched computation

We give the mixed version of the [stage comparison](../formal/FrontierResearch/Payload.lean). For any M in Good, a comparison

    L(D) →* U ⇐* L(M)

yields D →* Z′ ⇐* M′ with M′ in Good and |Z′| < |U|. Count one node per variable, application and binder. Follow D on the **ordinary** side. Record sources on the modified side, not the terms after edits. Only ⇒* on that side is promised in the conclusion.

Remove the outer λa. At level k write Jₖ(N) = Fₛ tₖ (a N) (Gₛ tₖ), and Hₖ(N,T) = Fₛ tₖ (a N) T. A tail is a stack of Jₖ₊₁(N) applied to a remaining tail, ending in Gₛ tₖ or a fresh tail variable. On the ordinary side D is the current entry or an input in the stack. On the modified side the current entry and every stored input are **sources** in Good. Factor each stage to the common endpoint. By the head checks every complete block acts by

    Hₖ(N,T) →* Hₖ(E tₖ, Jₖ₊₁(N) T).

This preserves both records. A stage cannot reach a λ on either side. At a stop before the eighth step, the endpoint has shape v t with t reached from the current tail. The operator v is either an application ending in a N′ with N′ reached from the current N, or an abstraction at row 7. The inside suffix permits all internal changes, including those below pending binders. In the visible case a is a variable, so the suffix gives the stated path on N itself. When removing enclosing binders around a closed payload we recover a path on closed terms. Neither rule introduces a fresh free name.

Induct together on the common stage or tail endpoint size.

1. If D is current and visible, both operators have the visible form since they agree literally. The common N′ supplies the desired comparison on a strict subterm.
2. If D is current and the operator is an abstraction, open both bodies at the same fresh z. Each body source is Hₖ(E tₖ, Jₖ₊₁(N) z), with the old input N moved into the first stack item. Recurse on the common body. Renaming the opened name preserves the two paths and the size decreases.
3. If D is stored, recurse on the common last argument as a tail. At a nonempty ordinary tail the operator is an item and cannot reach a λ. Thus its application splits into two independent reductions. A matching modified tail cannot be a final variable. If it starts at Gₛ tₖ, it must have taken all six steps to Jₖ₊₁(E (d₀ tₖ)) (Gₛ tₖ). Indeed at an earlier stop its operator can still reach a λ by ordinary β, even after the modified inside suffix by preservation of that finite view. This contradicts the ordinary item's inability to reach a λ. After step six, or if already nonempty, the modified item also cannot reach a λ. Hence the two paths split into paths on their respective children. Recurse on the common operators if D is in the first item, and otherwise on the common remaining tail. Both are strict subterms.

This proves the mixed comparison. Edited list entries need not themselves be canonical. What matters is that a resulting path on the modified side **starts** at a literal source in Good.

### Descent and conclusion

Take a smallest Z with D →* Z ⇐* M for any M in Good, if one exists. The escape D = box(state) starts with a binder, hence so does Z. Use (4) on the modified side. Both outer boxes keep their shape. The ordinary reduction of state now has to reach a binder because the modified inner L starts with one. [Shorten.casesState](../formal/FrontierResearch/Shorten.lean#L46) excludes the two earlier stops, which are applications. Thus the ordinary inner path can be taken from L(D), by [dualOut](../formal/FrontierResearch/Canonical.lean#L148). We have a comparison of L(D) with L(q[f := C]) strictly inside Z. Apply the mixed comparison to obtain a smaller endpoint against a source in Good, contradicting minimality.

In (3) the source X is in List. This contradiction proves the theorem. Because all fixed point combinators applied to C represent X, the exclusion is simultaneous for every such combinator. It even excludes every productive specialization above. The lift conclusion uses reflection by π. By §2 the maximum number of direct groups at the unchanged image's lifted canonical class is **zero**, while §5 gives unboundedly many groups there for the different canonical calls.

The same argument with C in place of G proves the direct C022 statement. For other definable transfers the use of closed maps is essential to the observation argument. A bijection of sets with no term realizing the lift would not justify it. No use was made of A047 or the special choice of E in §3 in this proof.

## 9. Testing the known escape classes

The remaining candidate could belong to one of the displayed escape classes Dⱼ of C022. Test this by redirecting to Dⱼ₊₁ and comparing the two literal states. Check that the first two head steps on the modified state cannot jump. Earlier stops retain their distinct witnesses. If both states have advanced, add Dⱼ to the permitted payloads in the mixed comparison. Aim for a smaller comparison of the same two escapes, or the excluded comparison of §8.

**Result.** For every closed tag t, write D[t] for the C022 escape construction using t as its last argument. Then D[t] is fixed by C and for all i,

    π(Tᵢ) ≄ D[t].

In particular the projection lies outside **both** displayed families in C022. No normalization or typing restriction on t is needed. Even for C itself its direct padded solutions certify a further class.

### Proof

Write L(x) = λa.item 0 x as above, and use the literal [loop](../formal/FrontierResearch/Head.lean#L260) of the reversed classifier. With fresh z,h this gives

    d′ = λz h.L(box(z z h))        s[t] = d′ d′ t        D[t] = box(s[t]).
    s[t] → (λh.L(box(d′ d′ h))) t → L(D[t]).

Since C D[t] → box(L(D[t])), this proves fixedness. For the normal witnesses uₖ of §1 we have exactly D[uₖ] = Dₖ from C022.

Given an arbitrary closed t choose k with t ≄ uₖ. At least one of 0,1 works, by distinctness of the two normal forms. Suppose π(Tᵢ) ≃ D[t]. Use §8's edit with target Dₖ throughout. As in (3), there would be a common endpoint D[t] ⇒* Z ←* Dₖ. Choose such a Z of least size. Remove both boxes.

Neither displayed head step for s[t] permits a jump. If d′ reduced to V, applying it to d′ and t would give a λ with a variable head underneath. If the second operator reduced to V then applying it to t would give two leading λs. Both contradict the ordinary two steps to L(D[t]), whose body remains hidden. This argument places no condition on the **operand** t.

Factor the two paths on the states. At a stop before the second step, the ordinary side retains last argument uₖ because it is normal. The modified side retains an argument reached from t by ⇒*. An early stop is an application and a later one is a λ. Thus an early comparison would force t ⇒* uₖ and hence t ≃ uₖ, by the finite observation of that full normal form. So both reach their respective L terms.

Use the mixed comparison from §8 with the permitted input sources enlarged to Good ∪ {D[t]}. This comparison only needs the set to contain the literal list entries. It gives a smaller comparison against Dₖ. If its modified source belongs to Good, §8 already excludes it. Otherwise that source is D[t], contradicting minimality of Z. This proves the result. Only the untouched path used a normal tag.

## 10. Verification and limits of the follow-up

**Checked statements.** [Membership.canonical](../formal/FrontierResearch/DuplicationGroups/Membership.lean#L84) excludes every fixed point combinator at every index, for any C022 menu and any two closed terms satisfying the map laws. The projection is applied to the literal [FiniteIterates.candidate](../formal/FrontierResearch/FiniteIterates.lean#L165) of the image. [Membership.lifted and noGroups](../formal/FrontierResearch/DuplicationGroups/Membership.lean#L89) exclude every direct tag and even one direct group from every representative of the lifted class under identity. [Escapes.outside and known](../formal/FrontierResearch/DuplicationGroups/Escapes.lean#L108) add §9. For C itself [Membership.exampleC022](../formal/FrontierResearch/DuplicationGroups/Membership.lean#L116) supplies an actual menu and [Escapes.further](../formal/FrontierResearch/DuplicationGroups/Escapes.lean#L129) uses the identity maps with no transfer hypothesis. The construction of the specific A043 maps remains ordinary mathematics. Sections 8 and 9 have no dependency on A047, on the construction of §3, or on any correspondence of tag histories.

[Exclusion.comparison](../formal/FrontierResearch/DuplicationGroups/Exclusion.lean#L115) turns equality into the two paths. [Views](../formal/FrontierResearch/DuplicationGroups/Views.lean) uses the compatible relation generated by β and replacement of hidden subterms. It implies equality of all finite views. At a normal half the test is equivalent to reducing to that half. [Jump.factor](../formal/FrontierResearch/DuplicationGroups/Jump.lean#L253) works with the exact endpoint, [Unary.exposePath](../formal/FrontierResearch/DuplicationGroups/Unary.lean#L358) handles a new seed after specialization, and [Rows.actual](../formal/FrontierResearch/DuplicationGroups/Rows.lean#L262) discharges the head restrictions. [Mixed.shorten](../formal/FrontierResearch/DuplicationGroups/Mixed.lean#L253) follows the untouched payload through arbitrary modified computations on the other side. The size argument uses the common syntax after factoring. No termination of the chooser on unlisted inputs or uniform bound on head steps is assumed.

**Controls.** The apparent counterexample from §5 explains why arbitrary edits cannot be allowed. Its replacement A(λf.Dₖ) succeeds at the full canonical call. Yet it fails the observation hypothesis at the seed. Apply both seeds to I and I, then supply the constant function returning I. The original seed returns a fixed point combinator up to β after the first two applications, so the final result is convertible to I. The replacement gives Dₖ, a box whose body has a variable applied to an argument. The complete normal observation I separates them. [Membership.control](../formal/FrontierResearch/DuplicationGroups/Membership.lean#L132) checks both the successful call and the failed observation condition. On the direct side [Width.single](../formal/FrontierResearch/DuplicationGroups/Width.lean) still works at each padded point itself.

The [operand test](../experiments/duplication-groups/operands.py) uses E001's small half for compile I. A head redex has no literal matching seed initially. Reducing beneath its operator binder and inside its operand, in either order, assembles exactly one. Changing just the operand's tag from 2 to 3 gives zero at the same endpoints. Both halves are then normal. [Results](../results/duplication-groups/operands.json) cover two inputs, each with two orders for the same pair of steps, with named replay. These are finite syntax controls. They do not decide conversion by search. A bound or resource failure is UNKNOWN.

**Reproduction at the membership handoff.** Use the commands in §6. The [scoped readback at 9b354b0](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9b354b05b37684443370fcf92996ded6e14a77b4/results/duplication-groups/declarations.txt) covers 311 declarations in 17 modules, including 243 theorems. Of these declarations, 72 use no axioms, 41 use only `propext`, two use only `Quot.sound`, 152 use those two and 44 also use `Classical.choice`. The same script runs a kernel replay per module. The repository inventory at the branch base is a separate check. The [first integration review](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/479f5c0fde04d85ff797a76c8456e8a0342b199c/reviews/A051.md) covers the first handoff only. The lead owns the shared records and audit updates.

**Question at that handoff.** Are π(Tᵢ) and π(Tⱼ) ever convertible for i ≠ j in this unchanged A043 image? Neither exclusion compares those two terms. Section 12 now answers this question. All of C022's displayed escape points still exist. The count for C022 and for this image was already infinite. The general finite case in [Q001](../research/questions/Q001.md) stays open.

## 11. Route for distinct indices

Start at [the membership handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/9b354b05b37684443370fcf92996ded6e14a77b4). Keep the actual C022 and the A043 image fixed. Test whether equality of two different projections is possible.

The direct approach would have to guard the head path through A043 against the other seed, including any new copy made during decoding. A shorter route uses [the two-point test](../formal/FrontierResearch/FixedDescent/Bridge.lean). Try to refute equality by redirecting to two different targets. Use a canonical entry and an escape. This requires the descent of §8 with **both sides** allowed to edit, with possibly different rules. Check in particular the escape's first two head steps, closure and size of payloads exposed beneath binders, and the comparison of an edited item with a pending final tail. A successful argument should also test two groups of the same index without assuming simultaneous changes obey either group's law.

## 12. The projected padded points are pairwise distinct

**Theorem.** Use the unchanged C022 function C, its A043 image G and the projection π and lift ι of §8. For the actual padded family Tᵢ of G from §1 put sᵢ = π(Tᵢ). Then

    C sᵢ ≃ sᵢ,             sᵢ ≃ sⱼ  if and only if  i = j.          (5)

Thus §§8–9 and (5) give countably infinitely many classes beyond both displayed families, even allowing arbitrary closed tags in the escape construction. At each padded class in G the maximum number of independent direct groups under identity is **one**. At the corresponding projected class the same maximum holds for G's direct groups with observer π. These bounds include repeated indices.

This holds for every C022 menu and any closed terms π,ι satisfying the inverse laws on fixed classes in §8. Taking both maps to be identity covers C itself. The transfer proof requires no typing information about G. It ranges over all closed untyped solutions. The only equality on solutions is β-conversion.

### What a collision would give

Let X = E t₀ be the canonical entry and D = D[t] any escape from §9. Use their lifts U = ι(D), V = ι(X). Both are fixed by G. Recall P = (λz.G) U₀ from §1. All G-fixed terms are also P-fixed. Suppose i ≠ j and sᵢ ≃ sⱼ. Since the lifts of the projections recover Tᵢ and Tⱼ up to β, this gives Tᵢ ≃ Tⱼ.

By [Probes.axes](../formal/FrontierResearch/Probes.lean#L344), a collision gives a binary context b with b(Z,Tⱼ) and b(Tᵢ,Z) convertible to a common iterate of P on Z. Choose one sufficient iteration depth. On fixed inputs the iterate acts as identity. Thus with h(A,B) = π(b(A,B)) we have

    h(U,Tⱼ) ≃ π(U) ≃ D,              h(Tᵢ,V) ≃ π(V) ≃ X.         (6)

The term h(U,V) is unrestricted. No equation for it is required. The two-point test of [A046](fixed-descent.md) now yields a common endpoint Z of two paths

    D →* M   [replace selected Rⱼ by A(V)]   M′ →* Z
    X →* N   [replace selected Rᵢ by A(U)]   N′ →* Z.              (7)

Indeed join D with h(U,Tⱼ). In the marked copy of Tⱼ change the seed Rⱼ to A(V). The initial change gives h(U,V) up to β, since V is fixed. By §1 the change can be replayed on the join, giving M′ ≃ h(U,V). On the other side follow Tᵢ in h(Tᵢ,V) to the join with X and use U. This gives N′ ≃ h(U,V). Join M′ and N′ by ordinary β. The [formal construction](../formal/FrontierResearch/FixedDescent/Bridge.lean#L83) takes **π as the observer** in the two-point test, with D and X as its two output representatives. The resulting changes in (7) are still changes of the **image's own seeds**. No site or history is transported by a class bijection.

A change in (7) need not be a β-step. In particular (7) alone does not prove D ≃ X. The one-sided exclusion of §8 also leaves a gap because (7) permits changes on both sides. We next rule out even this stronger way of meeting.

### Both sides may edit

Write ⇒ₗ* and ⇒ᵣ* for the two edit systems of §8, one for each row of (7), including ordinary β. Both satisfy the finite observation condition. Indeed Tⱼ and V are fixed by G, so [Exclusion.observe](../formal/FrontierResearch/DuplicationGroups/Exclusion.lean#L75) gives agreement by the closed inverse maps. Hence Rⱼ → A(Tⱼ) agrees with A(V) in every context. Likewise Rᵢ agrees with A(U). The halves are normal with three leading binders and the third variable applied to one argument. The rules may be different. Within either path edits may occur any finite number of times anywhere, including at newly formed sites.

**Separation lemma.** There is no endpoint D[t] ⇒ₗ* Z ⇐ᵣ* Y with Y in Good from §8. This holds for every closed t. For each rule we use the compatible agreement relation of §8 on the seed and its closed replacement, and the normal half with the three-binder shape. We need no relation between the two rules.

**Proof.** First generalize the list comparison of §8. Given

    L(A) ⇒ₗ* W ⇐ᵣ* L(B),       B in Good,

there are B′ in Good and W′ with A ⇒ₗ* W′ ⇐ᵣ* B′ and |W′| < |W|. Here A denotes any closed input. Follow the selected input A by its **source** on the left. At every level it is current or stored in a particular item of the tail. Keep the right source of each item in Good. Factor each path to its actual endpoint using its own rule. By the row checks in §8 neither path can jump in the head steps of a stage or a final tail. Thus the same complete blocks still preserve both records. In particular moving the selected term from the current position to a stack item does not lose it when a new listed entry becomes current.

There are three cases in [Bilateral.descend](../formal/FrontierResearch/DuplicationGroups/Bilateral.lean#L89).

1. At a visible current position the common syntax gives a comparison of the two payloads under the same variable head. Both now have edited paths. Remove the enclosing binder around these closed payloads. This preserves size exactly. Any substitution that fixes a source fixes every later term in its path, by induction on the steps. At a β-root use substitution composition, and at a jump use closedness of the replacement. In particular substituting I for the unused free name and lifting back fixes the endpoint. This also justifies removing the outer boxes below.
2. At a pending abstraction, open both bodies as in §8. The left selection is in the first stack item and every right source remains in Good. Recurse at the strictly smaller body.
3. For a stored input, pass to the common tail. On the left a nonempty tail splits into paths on its item and on the rest. The right cannot stop at a variable or before the sixth step of a final tail. In the latter case the common operator would have an ordinary λ-reduct. By preservation of the finite λ observation **backwards along the edited left path**, the left item would have an ordinary λ-reduct too, which is impossible for a stage. Thus both tails split, using the sixth step on the right if needed. Recurse on the matching items or the remaining tails, according to the left selection.

Every recursive comparison is on a smaller part of the endpoint. Removing the binder of L makes the decrease strict even if the payload estimate uses ≤. This proves [the comparison](../formal/FrontierResearch/DuplicationGroups/Bilateral.lean#L145).

Now choose Z of least size in the proposed separation lemma, keeping t and the two rules fixed while allowing any source Y in Good. The escape starts with a box, hence Z is an abstraction. The exposure lemma of §8 on the right gives a path to Z from box(L(B)) with B in Good. Both boxes preserve their shape. Removing them yields

    s[t] ⇒ₗ* W ⇐ᵣ* L(B),       |W| < |Z|,

where s[t] is the inner state of §9. The right forces W to be an abstraction. The two protected steps of [Escapes.states](../formal/FrontierResearch/DuplicationGroups/Escapes.lean#L60) therefore give L(D[t]) ⇒ₗ* W on the left. The earlier stops would still be applications. Apply the list comparison to get a smaller endpoint with left source D[t] and right source in Good, a contradiction. This proves [Bilateral.disjoint](../formal/FrontierResearch/DuplicationGroups/Bilateral.lean#L158).

Since X is in Good, (7) is impossible. This proves the nontrivial direction of (5). The converse is reflexivity, and fixedness follows from the projection law.

### Even two groups of a repeated index are impossible

The separation lemma rules out (7) also for i = j. The distinctness assumption only entered when getting b from a collision. If b already had Tᵢ as a two-sided identity on the fixed points of G, then (6) would hold with j = i. The same two replays give (7), a contradiction. This proves [Distinct.noAxes](../formal/FrontierResearch/DuplicationGroups/Distinct.lean#L70).

Two groups at a common representative under identity force that representative to be convertible to the padded point for the first group, by §1. Extraction in §2 gives precisely the forbidden binary context. With observer π instead, put the whole proposed representative under ι. Each separate test then gives ι(π(Y)) ≃ Y on fixed inputs. This supplies two groups for identity, again impossible. Conversely a single group works at Tᵢ under identity and at π(Tᵢ) with observer π. Thus the maximum is one at each hit and zero elsewhere for these tests. This says nothing about the unrestricted choice of observer. The unbounded groups in §5 use the separate canonical calls.

## 13. Testing the projection against direct C022 tags

A separate check of the argument can compare different programs. Try to show that if two observed padded points meet, their literal seeds must be identical. Use a common reduct and commute changes at disjoint sites. Replay the remaining change from each single-change result to a representative of its class. Section 12 should exclude this meeting even if the programs differ. Test equality of the two seed codes by decoding. This would also distinguish all the projections for the normal A043 image from the direct padded points of C022.

**Result.** Let F and G be any two closed programs with their own projections π₁,π₂ and lifts ι₁,ι₂ as in §8 for the **same** C. Write the program as an argument of T and R to specify the literal padding and seed. Then

    π₁(Tᵢ(F)) ≃ π₂(Tⱼ(G))   implies   Rᵢ(F) = Rⱼ(G) as syntax.             (8)

In particular i = j and F ≃ G. For F = C with the identity maps and G the A043 image, **no such equality is possible**, even with i = j. Indeed G is β-normal by A043 and C has no β-normal form by [Normal.bare](../formal/FrontierResearch/DuplicationGroups/Normal.lean#L90).

### Proof by changing disjoint sites

Suppose the two observed points have a common reduct W. Take D = D[I] and X as in §12, with U = ι₁(D), V = ι₂(X). At W the first history supplies a set of Rᵢ(F) sites where changing to A(U) gives M ≃ D. The second supplies a set of Rⱼ(G) sites where changing to A(V) gives N ≃ X. This uses [Live.advance and simple](../formal/FrontierResearch/FixedDescent/Live.lean#L22) separately on the two paths to W.

Assume the seeds differ. Then the sets are disjoint. Roots at the same position would give identical syntax. Strict nesting is impossible because every proper subterm of either seed is normal and both seeds are redexes. Hence the other change remains possible at precisely its old positions in each of M and N. Doing both in either order gives the same literal term B by [Across.commute](../formal/FrontierResearch/DuplicationGroups/Across.lean#L15). No property of B as a solution is needed.

We must still start at D and X. In M abstract exactly the remaining selected Rⱼ(G) sites by A(z) for fresh z, giving a context v. By §1, v(Tⱼ(G)) ≃ M ≃ D and v(V) = B. Join v(Tⱼ(G)) with D by ordinary β. The direct change on the padded point in v can be replayed at the join, since V is fixed. Its result is convertible to v(V) by [Bridge.replay](../formal/FrontierResearch/FixedDescent/Bridge.lean#L54). Thus D has an edited path to a term convertible to B. The same argument starting at X uses the remaining Rᵢ(F) sites of N with target U. [Across.changeFrom](../formal/FrontierResearch/DuplicationGroups/Across.lean#L50) checks this step, including changes under binders. Join the two results by ordinary β. Each rule preserves the observations from §8 by its own pair of maps. The separation lemma in §12 rules out this common endpoint, proving (8).

Inspect the normal halves of equal seeds. Their tag arguments coincide, hence i = j. The normal Church codes of the two padded programs also coincide. Applying the same decoder to that code yields both padded programs up to β by [decode and compileSound](../formal/FrontierResearch/Factor.lean#L121). Removing the unused padding gives F ≃ G. This direction requires no injectivity assumption on the compiler. Section 20 proves the converse to (8).

## 14. Verification and scope for distinct indices

**Lean.** [Distinct.projected](../formal/FrontierResearch/DuplicationGroups/Distinct.lean#L55) proves (5) and [Distinct.further](../formal/FrontierResearch/DuplicationGroups/Distinct.lean#L128) combines it with §§8–9. [Distinct.sharp and projectedSharp](../formal/FrontierResearch/DuplicationGroups/Distinct.lean#L106) cover both group tests on every representative. The label bound n+1 there means at least two labels since numbering begins at zero. [Across.token](../formal/FrontierResearch/DuplicationGroups/Across.lean#L62) proves (8) independently of the collision-to-axes implication. [Across.missesDirect](../formal/FrontierResearch/DuplicationGroups/Across.lean#L102) adds normality of G.

The Lean statements quantify over any [Choices.Menu](../formal/FrontierResearch/Choices.lean#L117) and [Transfer.Maps](../formal/FrontierResearch/DuplicationGroups/Transfer.lean#L11) induced by closed terms. The supplied menu and the identity maps give a concrete direct instance by [Choices.enumerate](../formal/FrontierResearch/Choices.lean#L124) and [Distinct.direct](../formal/FrontierResearch/DuplicationGroups/Distinct.lean#L64). The instantiation for the unchanged A043 image uses the ordinary map proof in §8 and, for the final disjointness from direct C022 tags, A043's ordinary normality proof. Sections 12 and 13 use neither the modified program of §3 nor A047.

**Controls and limits.** [Distinct.noBridge](../formal/FrontierResearch/DuplicationGroups/Distinct.lean#L33) excludes (7) at the specified pair for every i,j, even i = j. In the same G, [Distinct.control](../formal/FrontierResearch/DuplicationGroups/Distinct.lean#L140) verifies a bridge for the distinct pair Tⱼ,Tᵢ when i ≠ j. The first can be changed to the second up to β, and the second allows the empty change. Thus a meeting after edits alone cannot establish β-equality. [Width.single](../formal/FrontierResearch/DuplicationGroups/Width.lean#L170) witnesses the attained bound of one. The finite controls of §§6 and 10 check supply paths and literal site formation. They give no evidence of separation by exhaustion. Bounded failures stay UNKNOWN.

**Checks.** The [scoped readback at 83f9379](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/83f937993a046dbae768b83463b63d0b2abaf5ea/results/duplication-groups/declarations.txt) has 339 declarations in 20 modules, including 270 theorems. The three new modules add 27 theorems and one inductive definition. The earlier 311 statements and axiom reports are unchanged. Of the new declarations two use only `propext`, 12 use it with `Quot.sound` and 14 also use `Classical.choice`. Run both fixture comparisons and the scoped replay in §6. For this handoff the clean repository check uses `python3.12 scripts/reproduce.py --output "$out/base"` without the shared Lean audit. The lead owns the combined replay. See [issue 80](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/80) for the exact worker revision.

**Question from the distinct-index handoff.** For the same G and the same index, do two different pairs of closed inverse maps always give the same projected class? The argument for (8) gives only a necessary condition. Sections 15–21 answer this question.

## 15. Route for changing both maps

13 December 2026 · [same-index claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/80#issuecomment-7679318635) · the scoped branch advanced without changes to the [integrated A055 base](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b94b602770e1a0a99e622b57e4bf9c70ebaae293).

Compose one projection with the other lift. Test whether **every surjection** on the C022 fixed classes given by a closed term acts as identity. Compare two evaluations of that term. Represent each input using C once. Pair the two computations outside the hidden classifier bodies. At contact with such a body, try to recover its input by comparing the recursion in F with a fresh index. Test whether the enumeration E covers arbitrary fixed points on unrestricted arguments by looking at the Turing and Curry choices at a fresh head.

Away from contact, keep the left budget of [A047](../research/approaches/A047.md) and follow a delayed point inside the outer box. Force one arbitrary fixed output on the right to agree with its unfolding at finite cost. Handle the canonical entries individually by their forced weak head paths, without assuming a uniform bound on their costs. Test constant maps and different representatives of the identity. An equation in the wrong direction, or a bijection given only as a set map, would leave a gap.

## 16. Changing the inverse maps

**Yes, including on all other fixed inputs.** Take any menu in [C022](../research/claims/C022.md) and its original C. Use the unchanged A043 image G or any closed G. Suppose (P,Q) and (P′,Q′) are two pairs of **closed terms** satisfying the [inverse laws of §8](../formal/FrontierResearch/DuplicationGroups/Transfer.lean#L11), with the projections first. Then

    P X ≃ P′ X   for every X in Fix(G),
    Q Y ≃ Q′ Y   for every Y in Fix(C).                           (9)

By (5) both projections of the actual padded sequence are C-fixed and

    P Tᵢ(G) ≃ P′ Tⱼ(G)    if and only if    i = j.                (10)

[Lean proves (9)](../formal/FrontierResearch/DuplicationGroups/Rigidity.lean#L73), [the same-index statement with fixedness](../formal/FrontierResearch/DuplicationGroups/Rigidity.lean#L85) and [both directions of (10)](../formal/FrontierResearch/DuplicationGroups/Rigidity.lean#L94). Equality is finite pure β throughout. The maps can be different as terms. Neither their behavior off the fixed sets nor any transport of sites is required.

### The stronger theorem used in the proof

Say K **covers** the fixed classes of B from A if for every Z in Fix(B) there is a Y in Fix(A) with K Y ≃ Z. This definition permits extra outputs. The [rigidity theorem](../formal/FrontierResearch/DuplicationGroups/Rigidity.lean#L38) says

    If a closed K covers C from C, then K Y ≃ Y for every Y in Fix(C).   (11)

To see why this suffices, compose any projection P with any lift Q′. The closed term λy.P(Q′ y) covers C from C. Thus P(Q′ y) ≃ y on Fix(C), and likewise for P′. Every X in Fix(G) is equivalent to such a Q′ y. This gives the first half of (9). Applying Q′ to P′(Q Y) ≃ P(Q Y) ≃ Y gives the other half. In fact, [uniqueness of the projection](../formal/FrontierResearch/DuplicationGroups/Rigidity.lean#L60) needs only coverage for two projections and one lift.

Here is the main step in (11). Write O = E t₀ for the canonical point. Suppose Y is C-fixed, Y ≄ O and K Y ≃ S for some C-fixed S. A single further fixed input X giving a sufficiently delayed output forces **Y ≃ S**. Section 19 constructs that output from any finite comparison of S with its own unfolding. Coverage gives the required X.

Now take a fixed preimage of O. The main step forces this preimage to be equivalent to O, hence K O ≃ O. For any fixed S take a fixed preimage Y. If Y ≃ O the result just proved gives Y ≃ S. Otherwise use the main step. Thus every fixed S satisfies K S ≃ K Y ≃ S. This proves (11) even without assuming beforehand that every K Y is fixed.

## 17. How a hidden input can be recovered

### The enumerator on unrestricted arguments

The two literal ends at every numbered position represent O. Nevertheless

    for every Y in Fix(C) there is a closed t with E t ≃ Y.          (12)

Here t ranges over all closed terms. For the exact [menu](../formal/FrontierResearch/Choices.lean#L117) write p for its chooser. [Canonical.run](../formal/FrontierResearch/Canonical.lean#L137) gives E t →* p t C. We prove (12) using just two outputs required by coverage of the fixed point combinators.

Take fresh x,f and consider p x f. Put δ = λz.f(z z). On a word for Curry's combinator the call reduces to some fⁿ(δ δ) by confluence, since these are all reducts of δ δ. On a word for Turing's Θ = D D with D = λu v.v(u u v), the call is convertible to Θ f. It cannot also be convertible to δ δ. Indeed before the two head contractions of Θ f the last argument is f. No fⁿ(δ δ) has this form. After both steps the head is f applied to a reduct of Θ f. Strip one f and induct on n, with δ δ impossible at n = 0.

Pull the Curry reduction back to p x f by [Mask.pullRed](../formal/FrontierResearch/BohmView.lean#L112). We get an open reduct matching fⁿ(δ δ) except that some subterms may have been replaced by x applied to zero or more arguments. It cannot match literally, since then specializing at the Turing word contradicts the preceding paragraph.

Every such departure lets us obtain Y. Whenever x heads the desired result, fill it by the constant function with exactly the displayed number of arguments returning Y. Each enclosing unary f is harmless after f is filled by C. For clarity, strip the unchanged leading f's and consider the two halves. A changed left half either has head x or has a binder. Apply the binder to the right half. A change in the head f, its whole argument or the first z of z z exposes an x head, possibly under f. If only the second z changes, the right half is now applied to an x-headed term. Even if that right half also changed, it either gives an x head directly or exposes one under f by using its first z. Finally, when the left half is exact and the right changed, one step gives f applied to two copies of the changed half, reducing to the preceding cases. This covers simultaneous changes inside and outside binders. See [the two halves](../formal/FrontierResearch/DuplicationGroups/Chooser.lean#L105), [the induction](../formal/FrontierResearch/DuplicationGroups/Chooser.lean#L158) and [the range theorem](../formal/FrontierResearch/DuplicationGroups/Chooser.lean#L215).

### A substituted stage

Use §8's stage notation. Write Fᵤ and Gᵤ for the [two recursive terms](../formal/FrontierResearch/Stages.lean#L149) with u in place of the free name a. Here Gᵤ is local to the stage calculation. For any t,p,q put

    Hᵤ(t,p,q) = Fᵤ t p q,             Bᵤ(t) = u (E t).

Allow u to be arbitrary. In particular u Y may erase Y. From a common reduct of Hᵤ(t,p,q) and Hᵥ(s,r,d), we can recover Fᵤ ≃ Fᵥ. If p = Bᵤ(t) and r = Bᵥ(s), we also recover p ≃ r. Here the equalities in the hypotheses are syntactic.

**Proof.** The first six head steps of Fᵤ t give

    λy z.Fᵤ t Bᵤ(t) (Fᵤ (step t) y (Gᵤ (step t)) z).

In H the next two steps consume p and q. The full block resets the current argument to Bᵤ(t). It leaves the arbitrary tail at the end of the new tail. These paths never inspect u. Factor both reductions to the specified endpoint. At any stop before step seven of the next block, the last two operands are reducts of the current argument and the tail. At step seven the operator on the tail is a pending binder. The two shapes cannot match. If both are pending, open their bodies, naming the new variable a on both sides by renaming. We have another comparison of H terms at the same indices with the reset arguments, at a strictly smaller endpoint. Thus we reach two visible current arguments and a common reduct of Fᵤ t and Fᵥ s, strictly smaller than the original endpoint. This also proves the assertion on p and r when resetting leaves them unchanged.

For the comparison of Fᵤ t and Fᵥ s, an application endpoint still has the last operand on both sides. Its operator joins Fᵤ and Fᵥ. An abstraction endpoint must descend from the two displayed six-step results. Open both binders by renaming to a. Apply the preceding visible comparison to the smaller body. This gives a smaller comparison of Fᵤ t and Fᵥ s. Induction proves [recovery](../formal/FrontierResearch/DuplicationGroups/Reader.lean#L174). The renamings preserve size and fix the outer name. We make no inference from a count of initial binders.

Now apply Fᵤ ≃ Fₐ to any common t and two common operands. Take one full block on each side. The reset arguments agree by [the visible comparison](../formal/FrontierResearch/DuplicationGroups/Reader.lean#L85). Thus u (E t) ≃ a (E t) for every t, and by (12)

    u Y ≃ a Y   for every closed Y in Fix(C).                      (13)

This is the reason for first recovering the recursive operator. The numbered entries alone would test only O.

## 18. Running the same context on two inputs

One complication remains. The two outputs of K are generally inequivalent. We need to compare their reductions while allowing exactly the possible differences between the two hidden inputs.

Fix X,Y in Fix(C). In K X and K Y expand the inputs once to box(L(X)) and box(L(Y)), where L(M) = λa.item 0 M. Call any reduct of **item 0 M after an arbitrary substitution for a** a marked body for M. It can have free names. Pair terms built with matching variables, applications and abstractions. Also allow a marked body for X on the left to pair with one for Y on the right. Their substitutions can differ. This relation records no arbitrary equation between marked bodies.

[One parallel round](../formal/FrontierResearch/DuplicationGroups/Together.lean#L69) on either side can be matched by one round on the other, preserving the relation. Within a marked body take an idle round on the other side. No new operator can be exposed across its boundary, by the hiding property of §8. Outside use the matching rule, with paired substitutions at a root contraction. This includes copying, erasure and changes under binders. In particular a λ on one side requires a λ on the other, and reachability of a λ agrees.

Write U ~ᵢ V if U reduces in i parallel rounds to a term paired with some reduct of V. Idle rounds are allowed, and there is no bound on the right. Three consequences will be used.

1. If K X ≃ U and K Y ≃ V then U ~ᵢ V for some i. Join each expanded call to its specified representative. Simulate the first reduction on the second call, join that reduct with the second path and simulate the extra reduction back. See [Together.start](../formal/FrontierResearch/DuplicationGroups/Together.lean#L129).
2. If U →* U′, then U′ ~ᵢ V. Complete the left paths by the parallel diamond and simulate any extra steps on the right.
3. If V reaches a common reduct with V′ in b rounds from V, then U ~ᵢ₊ᵦ V′. The [rectangle argument](../formal/FrontierResearch/Directed/Budget.lean#L45) adds at most b rounds at the right endpoint, which we can [match on the left](../formal/FrontierResearch/DuplicationGroups/Together.lean#L121).

### Contact with a marked body

For a right source R allow the literal inputs R and all ends E tₖ and E (d tₖ). Right stages have an allowed current input and a tail of items with allowed inputs ending at a final gₖ or the opened tail variable. Complete blocks preserve this condition.

If a right stage of this kind reduces to a marked body for Y, **Y is convertible to an allowed input**. Indeed we have a common reduct of this stage and a substituted item 0 Y. In the notation of §17 the latter is Hᵤ(t₀,u Y,q) for some u,q. The right stage is an Hₐ. Recover Fᵤ ≃ Fₐ, then (13). Thus the endpoint is convertible to the ordinary stage Fₐ t₀ (a Y) q with the **same arbitrary q**. No recovery of q is needed. Join that stage with the original right stage and apply the ordinary payload comparison below, tracking Y on the left. This proves [CompareRows.contact](../formal/FrontierResearch/DuplicationGroups/CompareRows.lean#L131).

### Payload comparison

Suppose Y is inequivalent to every allowed input for R. If L(M) ~ᵢ L(R), then M ~ᵢ N for some allowed N. For literal equality at the endpoints in place of pairing, the same conclusion with literal equality holds without the hypothesis on Y. The ordinary case is proved first, by disabling marked bodies. It therefore has no dependence on the contact conclusion.

Strip the binders. Follow M as in [A047 §2](../research/approaches/A047.md#2-follow-one-input-of-a-list-classifier). The levels on the two sides can differ. Only the left path is charged. Exact head factorization leaves at most i inside rounds on each left child by [the budget lemma](../formal/FrontierResearch/Directed/Project.lean#L39). Recurse on the size of the **left** endpoint.

- At a stage the whole comparison cannot be a pair of marked bodies by contact on the right. Its operator cannot itself be a marked body since it can reach an abstraction. A visible selected argument has head a, so the payloads pair. Remove the enclosing name by substituting I on both sides. The payload sources were closed and the cost is unchanged. At a pending binder open both bodies as in §17. The selection is now stored in the first item.
- At a stored position pass to the matching tail. A nonempty left tail is an item applied to a tail. Its operator cannot reach an abstraction, whereas the operator of a whole marked body can. Thus the tail comparison splits. The right cannot be a final variable. An early final gₖ would have an operator reaching an abstraction, also impossible by simulation. Otherwise take its sixth step to expose an item. Follow the selected item or the remaining tail with the same budget.

These alternatives cover all stops. See [CompareRows.find](../formal/FrontierResearch/DuplicationGroups/CompareRows.lean#L121) and [the conclusion for L](../formal/FrontierResearch/DuplicationGroups/CompareRows.lean#L148). Removing a pair of outer boxes also preserves the budget because each has one visible argument.

## 19. A delay that forces agreement

Fix S in Fix(C) and choose any ordinary common reduct of S and box(L(S)). Let b count the parallel rounds from S to it. No common b over all S is needed.

Use the [delayed point](../formal/FrontierResearch/Directed/Delay.lean#L48) for J = λz.L(box(z)) at delay h = b+1. Write W for this point and Dᵦ = box(W). Thus

    W →* J W → L(Dᵦ),                 C Dᵦ ≃ Dᵦ.

Specifically use the normal code q(J), I the identity and S₀,K₀ the usual S and K combinators inside the decoder. Put

    A = λv q.q J₀ S₀ K₀ I (v I … I v q),     J₀ = λu v.u v,
    V = λx₁ … xₕ.A,                         W = V I … I V q(J).

Each row of identities has length h. The h unused binders of V must be consumed before W can become an abstraction. Initially the only redex is the next contraction on the spine and that remains true through these h steps. Thus any path to a λ [spends h rounds](../formal/FrontierResearch/Directed/Delay.lean#L146). After removing those rounds the source is A V q(J), which [restarts](../formal/FrontierResearch/Directed/Delay.lean#L59) to J W without evaluating W.

**Forcing lemma.** Suppose K X ≃ Dᵦ and K Y ≃ S for fixed X,Y, with Y ≄ O. Then Y ≃ S.

Suppose otherwise. Choose the least i such that Dᵦ ~ᵢ R, where R is S or any [generic call](../formal/FrontierResearch/Canonical.lean#L36) at C. Such an i exists by §18. A generic call has a weak head prefix to p with C substituted for f, where p ≃ f p. Abstracting f gives a fixed point combinator, so every such call represents O. Both kinds of literal ends are generic calls.

For R = S use the chosen comparison of cost b on the right. This gives Dᵦ ~ᵢ₊ᵦ box(L(S)). For a generic R, the left endpoint is a λ, so the right endpoint is a λ as well. The [prefix](../formal/FrontierResearch/Canonical.lean#L69) to box(L(N)) for a new generic N can therefore be [forced](../formal/FrontierResearch/Canonical.lean#L25) on the way to that very endpoint. This adds no cost to the left. Allow b idle rounds. In either case, removing the boxes gives W ~ᵢ₊ᵦ L(N) for N equal to S or generic.

The right endpoint is now a λ, forcing a λ on the left. Remove the h compulsory rounds and restart the remaining source to L(Dᵦ). By §18 we have L(Dᵦ) ~ⱼ L(N) with j+h = i+b, hence j < i. If i is zero the compulsory rounds were already impossible. Y is inequivalent to N and every end by hypothesis. The payload comparison gives Dᵦ ~ⱼ R′ with R′ either N or an end. This contradicts minimality. See [preparation](../formal/FrontierResearch/DuplicationGroups/Slow.lean#L46), [payment](../formal/FrontierResearch/DuplicationGroups/Slow.lean#L58) and [the forcing lemma](../formal/FrontierResearch/DuplicationGroups/Slow.lean#L84).

The proof uses two evaluations of one closed term K. An arbitrary permutation of the quotient gives no such simulation. Together with §16 this proves (9)–(11).

## 20. Exact seeds and controls

### Across programs

For F,G with closed inverse pairs to the same C as in §13 we now have

    π₁(Tᵢ(F)) ≃ π₂(Tⱼ(G))    if and only if    Rᵢ(F) = Rⱼ(G) as syntax.   (14)

Necessity is (8). Conversely, equal seeds have the same index and code. Hence [the candidates are literally equal](../formal/FrontierResearch/DuplicationGroups/Rigidity.lean#L103) and [F ≃ G](../formal/FrontierResearch/DuplicationGroups/Across.lean#L93). Thus the two fixed sets coincide. Apply (9) on this common set to prove [sufficiency](../formal/FrontierResearch/DuplicationGroups/Rigidity.lean#L110). Equal indices alone suffice for one program. Section 13 gives a failure across programs even at equal indices.

### Two genuinely different pairs

For C itself the pairs (I,I) and (C,C) satisfy all six laws. They agree on fixed points although C ≄ I by [Controls.positive](../formal/FrontierResearch/DuplicationGroups/Controls.lean#L16).

For the unchanged G take the actual maps π,ι of §8 and put

    π′ = λx.C(π x),              ι′ = λz.ι(C z).

On their respective fixed inputs these agree with π,ι by fixedness. Thus the new pair again satisfies all six laws. In fact **both closed terms have changed β-class**. Here is an ordinary check using [A043](../research/approaches/A043.md).

- The expression for π x applies x to a fixed string of arguments. There are ℓ+7, counting Q₄₃, the ℓ identities, the two arguments of U₄₃ and the four of R₄₃. Set n = ℓ+7 and take x = λx₁ … xₙ.I. Then π x ≃ I but π′ x ≃ C I. The latter has [no normal form](../formal/FrontierResearch/DuplicationGroups/Normal.lean#L80).
- Expand ι(z) as λt V.t (P(V) (B₄₃(A₄₃(z)))). Here P(V) is the [open code of Q₄₃](../research/approaches/A041.md#2-make-the-function-normal-and-of-order-three). It is normal with variable head. The bodies of B₄₃ and A₄₃ use only variable heads and normal constants around the argument. Thus ι(I) has a normal form, while in this expansion of ι(C I) every step stays inside C I. Hence ι I ≄ ι′ I.

These tests distinguish terms off the fixed sets. The answer at every padded index is unchanged.

### Why an injection is insufficient

The constant function returning O preserves fixedness and misses every noncanonical class. Even requiring injectivity leaves a counterexample. Use the escapes of §9 and set D = λt.D[t]. For **all closed t,u** we have

    D t in Fix(C),      D t ≃ D u  if and only if  t ≃ u.

Only reflection needs proof. Choose a smallest common reduct of D[t] and D[u]. Strip the boxes. On each side the [first two head steps](../formal/FrontierResearch/DuplicationGroups/Controls.lean#L36) leave two possibilities. An early stop is an application with a reduct of the tag as last argument. A later stop is a reduct of L of that escape, hence a λ. If both stops are early the last arguments join. If both are late, D[t] is [outside the list](../formal/FrontierResearch/DuplicationGroups/Controls.lean#L26) by §12 applied with no edits. Thus [Payload.shorten](../formal/FrontierResearch/Payload.lean#L156) gives a smaller common reduct of the same escapes, a contradiction. This [argument](../formal/FrontierResearch/DuplicationGroups/Controls.lean#L45) needs no normal form of either tag.

D [misses every direct padded class](../formal/FrontierResearch/DuplicationGroups/Controls.lean#L69). For G and any projection π as in §16 take H = λx.D(π x). The inverse laws and reflection show that H maps fixed classes injectively into Fix(C). Yet by §9

    H X ≄ π(Tᵢ(G))     for every closed X and every i.

Thus H [moves every projected padded point](../formal/FrontierResearch/DuplicationGroups/Controls.lean#L91) when used in place of π. Its failure of coverage precludes an inverse pair.

## 21. Verification and remaining scope

**Lean.** The seven new modules prove (9)–(14) and the controls for direct C and for H. They use the actual [menu](../formal/FrontierResearch/Choices.lean#L117) and [fixed-class inverse laws](../formal/FrontierResearch/DuplicationGroups/Transfer.lean#L11). The statements quantify over all such menus and closed maps. The [enumeration theorem](../formal/FrontierResearch/Choices.lean#L124) supplies a menu. The use of the unchanged A043 construction to supply a pair in §8, and the explicit distinction of its two pairs off the fixed sets in §20, are ordinary proofs. The Lean result requires no normality, order bound or assumption about site histories.

**Checks.** The [scoped inventory at 6ff9de8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/6ff9de8f052a715a750d1b6642a6dd3447b90f8f/results/duplication-groups/declarations.txt) covers 451 declarations in 27 modules, including 355 theorems. All 339 prior declarations keep their types and axiom reports. The 112 additions include 85 theorems, 24 definitions and three inductive types. Of these, 41 use no axioms, four use only `propext`, 32 use it with `Quot.sound` and 35 also use `Classical.choice`. Use §6's two fixture comparisons and scoped check, with one Lean worker and fresh build outputs. The clean repository check for this handoff uses `python3.12 scripts/reproduce.py --output "$out/base"` as in §14. The lead owns the combined audit and integration. The bounded tests contribute no premise to the proof. A bounded failure remains UNKNOWN.

**Remaining scope.** This settles the same-index question on all fixed inputs. It does not enumerate all fixed classes or decide [Q001](../research/questions/Q001.md). For a narrower remaining question, can an injective closed self-map of Fix(C) fix one direct padded class and move another? By (11) such a map would have to miss some classes. The example D misses every direct padded class. Sections 22–26 settle the narrower question.

## 22. Route for injective self-maps

13 December 2026 · [claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/80#issuecomment-7679982851) · base 6ff9de8f052a715a750d1b6642a6dd3447b90f8f over main b94b602770e1a0a99e622b57e4bf9c70ebaae293.

Try to force agreement when a closed map K fixes one direct Tᵢ. Compare K Tᵢ and Tᵢ at an ordinary common reduct. Redirect the first history to any noncanonical fixed Y and the second to a delayed point chosen after the output K Y. The two selections can overlap. Account for each of the four membership patterns at a seed. Instead of assuming edits preserve the original stage of an input, use the fact that both sides of a changed position are equivalent to the same wrapper around a fixed point. Try the §19 comparison with several possible hidden inputs on each side. Test the result on constants, identity and the proper injection of §20. Check the exact use of injectivity at the canonical class.

## 23. One padded output forces identity

**No.** Let C be C022 for any menu. A closed K induces an injective self-map of the closed β-fixed classes if

1. whenever Y is C-fixed, K Y is C-fixed, and
2. whenever X,Y are C-fixed and K X ≃ K Y, we have X ≃ Y.

Application gives the forward congruence. For every such K we have

    If K X ≃ Tᵢ(C) for any C-fixed X and any i,
    then K Y ≃ Y for every C-fixed Y.                             (15)

In particular take X = Tᵢ(C) and Y = Tⱼ(C). See [Injection.direct](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L81) and [Injection.noSplit with both assumptions expanded](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L88).

The proof also covers any B = P Tᵢ(G), with closed inverse maps P,Q as in §16 between C and any closed G. This includes the unchanged A043 image. In the direct case use G = C and both maps I. By §8, B is fixed and differs from the canonical point O. By [Injection.projected](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L72), an injection that moves even one class misses **every** such B.

### The two possible outputs

The key [selection result](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L31) requires neither injectivity nor any assumption about other outputs. Let X,Y be C-fixed and K closed. If

    K X ≃ B,      K Y ≃ S,      S is C-fixed,      Y ≄ O,

then

    S ≃ Y    or    S ≃ B.                                         (16)

To deduce (15), first set Y = B and S = K B. Both alternatives give K B ≃ B. For any Y ≄ O, injectivity now rules out K Y ≃ B unless Y ≃ B. Thus K fixes all noncanonical classes. If K O were noncanonical, it too would be fixed by K. Then K(K O) ≃ K O implies K O ≃ O by injectivity. This proves [identity on the whole set](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L56). In particular X itself had to represent B.

Two consequences of (16) clarify the role of the assumptions.

- If a closed self-map reaches two distinct classes of the form B, it fixes every noncanonical class. Apply (16) with each output. This deduction leaves K O open.
- If the only such class in its range is a direct Tᵢ(C), it sends every direct Tⱼ(C) to Tᵢ(C). Otherwise some different Tⱼ(C) would also be in its range by (16).

These deductions are ordinary consequences of the checked statement. We prove (16) next.

## 24. Redirecting one side of a comparison

In the special case K Tᵢ(C) ≃ Tᵢ(C), two histories meet at one reduct. At each seed the two selections could coincide, differ in either direction, or both be absent. Changing one history to a delayed point and the other to Y would require comparing several kinds of input at once. Treating the two selections as disjoint would lose the case K = I.

A stronger argument needs only the history on the output B. It also works when X in K X ≃ B has no known padding. Use §18 to obtain reducts p of B and q of S paired outside marked bodies from X and Y. This is [Together.start](../formal/FrontierResearch/DuplicationGroups/Together.lean#L129) applied to K. We will change p alone.

### The enlarged relation

Let H be a set of closed inputs. Pair matching variables, applications and abstractions. Also pair **any hidden term on the left** with **any marked body on the right from an input in H**. As in §18 a marked body from Z is any reduct of item 0 Z after any substitution for a. A hidden term cannot reduce to a λ or a variable head after any substitution. In particular every marked body is hidden.

Call two terms linked for H if they have β-equivalent representatives paired in this way. The relation is compatible with application, abstraction and renaming. If U,V are C-fixed and V belongs to H then U and V are linked. Indeed expand both to box(L(–)) and mark the bodies. This uses only the right membership. See [Families.Mark and Pair](../formal/FrontierResearch/DuplicationGroups/Families.lean#L14) and [Linked and inputs](../formal/FrontierResearch/DuplicationGroups/Families.lean#L154).

### The change

Fix **any** C-fixed D. Take H = {Y,B}. We claim

    D and S are linked for H.                                    (17)

By §1 applied to P Tᵢ(G) →* p, a set of literal seed sites Rᵢ(G) in p can be changed to A(Q D), giving p′ ≃ P(Q D) ≃ D. Here Q D is G-fixed. This uses just [advance and simple](../formal/FrontierResearch/FixedDescent/Live.lean#L22). Show that p′ and q are linked. Traverse the paired trees from the root.

1. **Inside a marked body.** At a pair of marked bodies, keep the right one from Y. All selected changes inside the left one together preserve every finite view under every substitution, by §8. This uses agreement of Tᵢ(G) and Q D, which follows by [observation through the maps](../formal/FrontierResearch/DuplicationGroups/Exclusion.lean#L75). A λ or a variable head with any given finite number of arguments would be visible. Thus the changed left term is [still hidden](../formal/FrontierResearch/DuplicationGroups/Redirect.lean#L20). We need no claim that it is still a marked body from X.
2. **At a selected seed outside those bodies.** A whole seed reduces to a λ, so cannot itself be hidden. The pairing splits over its two normal halves. Each corresponding half on the right is β-equivalent to the same normal form by the full finite observation. Thus the [right subterm](../formal/FrontierResearch/DuplicationGroups/Redirect.lean#L40) is equivalent to Rᵢ(G), hence to A(Tᵢ(G)). The new left subterm is A(Q D). Since D and B are linked, so are Q D and Q B. Use Q B ≃ Tᵢ(G) and apply the wrapper A. This gives exactly the required link, also under binders.
3. At all other nodes use the matching constructors and recurse.

This proves the [simultaneous comparison](../formal/FrontierResearch/DuplicationGroups/Redirect.lean#L75). The derivation of (17) is [Injection.link](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L14). No edit on q was needed. In particular we never transported a history through Q.

## 25. Why the right input must be selected

Assume S differs from both Y and B. Then each member of H is C-fixed and differs from O and S. We will contradict (17) at one D.

### Paying for the right unfolding

Use the §18 comparison U ~ᵢ V with the enlarged pairing of §24. Its parallel simulation works in both directions. At a marked pair a step inside one term can be matched by doing nothing in the other. Neither term can supply a λ across the boundary. Substitution and reduction preserve each side's own condition. In particular the right source stays in H. This gives [simulation](../formal/FrontierResearch/DuplicationGroups/Families.lean#L79) and the same [two changes of representatives](../formal/FrontierResearch/DuplicationGroups/Families.lean#L124) with the same costs as before. If U and V are linked, [confluence and simulation](../formal/FrontierResearch/DuplicationGroups/Families.lean#L175) give U ~ᵢ V for some i.

Choose b from a comparison of S with box(L(S)), counting parallel rounds on the S side. Take the delayed Dᵦ from §19 as D. By (17) there is a least i with Dᵦ ~ᵢ R for R equal to S or a generic call. As in §19, [unfold on the right](../formal/FrontierResearch/DuplicationGroups/Selection.lean#L184) at cost at most b, using the forced prefix for a generic call. Strip both boxes. The right exposes a λ, so the delayed state on the left must spend b+1 rounds. [Restarting](../formal/FrontierResearch/DuplicationGroups/Selection.lean#L196) leaves

    L(Dᵦ) ~ⱼ L(N),      j < i,

where N is S or generic. If i = 0 the required rounds were already impossible.

### Following the selected payload with less information on the left

We must obtain Dᵦ ~ⱼ N′ for N′ equal to N or a literal list end. The §18 proof needs one repair. The left mark is only known to be hidden. A nonempty stack can itself be hidden, so we cannot use the earlier argument about the operator of a whole **left** mark.

At a stage, the comparison cannot stop at a marked pair. By [contact](../formal/FrontierResearch/DuplicationGroups/CompareRows.lean#L131) its right input in H would agree with N or a literal end. All generic calls and literal ends represent O. Both alternatives are excluded. The stage operator can reach a λ, so cannot be hidden. A visible current argument with head a cannot be hidden either. Thus [the current case](../formal/FrontierResearch/DuplicationGroups/Selection.lean#L49) gives paired payloads or a comparison at the smaller opened pending body.

At a stored input, exclude a mark on the **right** instead. A terminal variable is visible. A nonempty stack cannot reduce to a marked body by [Reader.noStack](../formal/FrontierResearch/DuplicationGroups/Reader.lean#L227). Even a pending final gₖ cannot reduce to one. Indeed gₖ also reduces in six head steps to a nonempty stack. Join those two reductions. The common reduct would still be marked, contradicting the stack exclusion. See [Selection.notFinal](../formal/FrontierResearch/DuplicationGroups/Selection.lean#L84).

The pair therefore splits over the applications. An early right stop with an operator reaching a λ would imply the same for the left item by simulation, which is impossible. For the remaining stops follow the selected item or the rest of the stack. This [descent](../formal/FrontierResearch/DuplicationGroups/Selection.lean#L90) decreases left endpoint size and uses at most j left rounds on each child as in §18.

Consequently [the selected payload](../formal/FrontierResearch/DuplicationGroups/Selection.lean#L146) gives the required smaller comparison. Every literal end is generic. This contradicts the minimality of i and proves [the exclusion](../formal/FrontierResearch/DuplicationGroups/Selection.lean#L223), hence (16).

## 26. Checks and scope for injective self-maps

**Lean.** Equations (15) and (16) hold for every C022 menu. [Choices.enumerate](../formal/FrontierResearch/Choices.lean#L124) supplies one. The direct result uses the checked identity maps. The extension to projected points assumes exactly [Transfer.Maps](../formal/FrontierResearch/DuplicationGroups/Transfer.lean#L11) for P,Q. As before, applying it to the concrete A043 compilation uses §8's ordinary verification of those laws. The self-map K itself needs no inverse. All points and maps are closed untyped terms in pure β. No conclusion about equality of K as a term with I follows.

**Controls.** [Identity](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L98) satisfies both assumptions and fixes all the padded classes. For any distinct i,j, the [constant map](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L109) to Tᵢ(C) preserves fixedness, fixes Tᵢ(C) and moves Tⱼ(C). It fails injectivity. The [escape injection](../formal/FrontierResearch/DuplicationGroups/Injection.lean#L121) satisfies both assumptions yet misses every direct padded class. Thus both behaviors allowed by (15) occur.

**Reproduction.** The [scoped inventory](../results/duplication-groups/declarations.txt) has 514 declarations in 31 modules, including 406 theorems. All 451 earlier type and axiom reports remain unchanged. The four new modules add 51 theorems, ten definitions and two inductive types. Of these declarations, 21 use no axioms, ten use only `propext` and `Quot.sound`, and 32 also use `Classical.choice`. Use §6's two fixture comparisons and one-worker scoped check with fresh build outputs, and §21's clean repository command. The bounded fixtures supply no premise. Any bounded failure remains UNKNOWN. The lead owns the shared audit and combined replay.

**Next question.** Does a closed injective self-map that reaches O have to be identity? The argument above redirects a direct padded seed to any fixed target. The canonical calls in §5 have a different replacement law. This question and [Q001](../research/questions/Q001.md) are outside the conclusion.
