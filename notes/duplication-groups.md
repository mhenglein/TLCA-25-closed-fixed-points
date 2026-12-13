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

For the direct test at q(X) this yields an exact conditional conclusion. If even **one** padded tag of the image lands there, arbitrarily many groups of that one index work by §2. If no tag lands there, the maximum is zero. No assertion about the number of distinct padded indices there follows. In particular the membership of the actual padded tags of the specific C022 and its unchanged A043 image in their respective anchor classes is not determined here. Section 3 establishes that membership for a different, explicitly constructed classifier and its own A043 image.

## 6. Checks, scope and next question

**Ordinary proof.** The order-three construction uses the A043 compiler, the two open forward paths, the computation of both syntax trees, [A047 at d27299a](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d27299a50db56f95efed086c67b18f8845517803/research/approaches/A047.md) and the protected position of the lift. The A047 proof is a separate dependency outside this base. These arguments and the application to every actual image need mathematical review before integration. No claim in the shared records has been changed.

**Lean.** The [eight modules](../formal/FrontierResearch/DuplicationGroups/) cover replay, extraction and construction of the binary context, the sharp identity control, canonical calls in C022 and the conditional transfer and retention statements. In particular `Transfer.obstruction` assumes the inverse maps, the two literal list equations and infinitude of the classifier. `Retention.forced` assumes the protected place, the equations at entry zero and a point separated by the projection. The [scoped check](../experiments/duplication-groups/check_formal.py) compares exact types and axioms for [110 declarations](../results/duplication-groups/declarations.txt), including 83 theorems, then runs `leanchecker` on each module. Of the 110, 37 use no axioms, one uses only `Quot.sound`, 67 use it with `propext` and five also use `Classical.choice`. The shared audit and import list are unchanged.

**Finite diagnostics.** The [control](../experiments/duplication-groups/control.py) checks five fixed S,K trees, with no random input. It constructs the normal syntax, checks closure and counts every binder. For the supply test it substitutes V = d d with d = λv.Q (v v), so V → Q V. The [recorded results](../results/duplication-groups/control.json) give nine steps from V to B(W) in each case and 60, 116, 176, 206 and 348 steps from Z to T(S,K) Z. Each de Bruijn step is replayed independently with names using the [E001 checker](../experiments/fixed-descent/control.py). Negative controls distinguish K I from I and copy E001's R₂(I) in Ω a a, where changing either site leaves the other and the inert head. These tests do not run the self-description or establish the general typing, cost or separation claims. The limit is 512 contractions per selected segment. A stopped path or exhausted bound is UNKNOWN.

From a clean committed checkout with Python 3.12.5 and Lean 4.33.1 run

    out=$(mktemp -d /tmp/tlca25-duplication-XXXXXX)
    python3.12 experiments/duplication-groups/control.py > "$out/control.json"
    cmp results/duplication-groups/control.json "$out/control.json"
    LEAN_NUM_THREADS=1 python3.12 experiments/duplication-groups/check_formal.py
    LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$out/base"

The last command checks the existing shared inventory in a new checkout and records source hashes. The first two checks cover the new paths separately. See [issue 80](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/80) for the revision and handoff.

**Next question.** Does any actual padded solution of the unchanged A043 image of C022 project into C022's canonical class? A positive answer suffices for arbitrarily many groups at that image class. Even then, a separate argument would be needed for different indices. The general finite case of [Q001](../research/questions/Q001.md) remains open.
