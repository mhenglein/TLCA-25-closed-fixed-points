# Two fixed classes on a union of components

14 December 2026 · [A115](../research/approaches/A115.md) · [Original test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7698114086) · [Collective return test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7698832715) · [Checks](../reviews/A115.md)

**Result.** One can put the [A006 injection](../research/approaches/A006.md#a-concrete-shift) with two fixed classes on a computably enumerable set D of closed β-classes. A closed injection acts on it exactly as prescribed. A point outside D cannot enter D under this injection. There are infinitely many extra fixed classes outside.

One can arrange a stronger obstruction. Take **all** closed W agreeing with this injection on D. Collect every closed X with Wᵏ X in D for **some** such W and some k ≥ 0. One proper computably enumerable (c.e.) set of β-classes covers this entire collection. Thus even maps and waiting times chosen separately for different X cannot suffice. Every sufficiently late [A083 zero](zero-return.md#3-one-sequence-chosen-before-the-maps) is among the misses. We also obtain an obstruction for a specific exact [C016](../research/claims/C016.md) classifier in §6.

All equations on closed terms are modulo β, including for terms without head normal form. The question for [arbitrary closed operators](../research/problem.md) remains open. A different W could have only the two prescribed fixed classes while leaving many entire orbits outside D.

## 1. The representation

Start with any nonempty set M with an effective numbering, c.e. equality on names, a computable action σ and a computable binary operation g. Neither need be injective. We construct a computable embedding a ↦ d(a) in closed β-classes and closed F, V with

    F d(a) = d(σa),           V d(a) d(b) = d(g(a,b)).

Write D for the image. Then

* F X = d(a) iff X = d(b) for some b with σb = a. Thus D is a union of whole components, including when σ misses points.
* For X outside D, F X = F Y implies X = Y. If σ is injective then F is injective on all closed terms.
* All periods on D agree exactly with those of σ. There are infinitely many fixed classes of F outside D, for every choice of g.

For the two targets use the two anchors of A006. The proof of the [exact restricted count](../formal/FrontierResearch/RepresentedActions/Main.lean) uses the equivalence between equality of labels and equality in M. For **every** W agreeing with F on D, the sole remaining condition for these to be the only two fixed classes is

    W X = X   implies   X ∈ D.

There is no assertion here that W X must belong to D for arbitrary X. Even eventual entry for all X would be substantially stronger.

### Literal list

Use the [C021 construction](../research/claims/C021.md) with J denoting the literal output abstraction, and the [dispatch convention](anchor-rows.md#literal-endpoints). Use Church pairs and three distinct closed normal tags eᵢ, where eᵢ is the abstraction over a right-associated application of i+1 copies of its variable. Put

    A(X) = ⟨X,e₀⟩,        B(X) = ⟨X,e₁⟩,        C(X,Y) = ⟨⟨X,Y⟩,e₂⟩,
    d[X] = J(A(X)),       F X = J(B(X)),        V X Y = J(C(X,Y)).

Brackets take a raw input. Choose a c.e. graph X ↦ a from closed terms, respecting β, possibly partial and onto M. Multiple names for the same point are allowed. One choice is X equal to the Church numeral for a name of a. Below we also use total graphs, specified separately. Take the graph saturated under β.

Print each of the following links for every matching choice of names.

    A(X)              — A(Z)     when X ↦ a, Z ↦ a
    B(d[X])           — A(Z)     when X ↦ a, Z ↦ σa
    C(d[X], d[Y])     — A(Z)     when X ↦ a, Y ↦ b, Z ↦ g(a,b).

Use all answer names. No canonical representative has to be computable. The selector runs a bounded check of a proposed request including evidence on the raw codes, using A of a known valid name at both ends on failure. Allow every bound. Compute the two addresses by successor twice per level and one extra successor on the second side. Their values 2k and 2k+1 distinguish the programs.

More precisely use Θ(λe t.(select t) B₀ … B₁₅ t). Three branch forms suffice. Each branch ignores its final argument and prints the indicated tag, with expressions decoding the appropriate raw inputs from the address t **inside** the template. Repeat branches as necessary. Use the [literal matrix](../formal/FrontierResearch/Canonical.lean) for nested J, with the bound e in the enumerator position. Substituting the enumerator for e therefore gives exactly the desired occurrences. No calculation checks conversion of expressions involving the enumerator. The decoder expressions convert to the intended raw terms, which suffices by saturation and congruence.

On fresh variables the selector converts to the chosen projection. Thus [Dispatch.Builds](../formal/FrontierResearch/LiteralReturn/Dispatch.lean) holds with Z there the actual printed tag, including the decoder expressions. A reduct of a program either retains its last address up to reduction or is a reduct of this literal tag. Assign to a raw A the value of its payload and to a program its intended answer. These assignments on source syntax are compatible. Programs are applications with distinguishing last arguments, raw A terms are abstractions, and each level has one answer. Make arbitrary assignments elsewhere. This gives [Tape](../formal/FrontierResearch/RepresentedActions/Tags.lean). Every permitted literal request is covered up to β, giving [Menu](../formal/FrontierResearch/RepresentedActions/Cover.lean). With a representative Xₐ for each a put d(a) = d[Xₐ]. Realizing the links gives all the asserted equations. The embedding on names uses d[X] for a computable raw choice X at each name.

## 2. Checking all comparisons

[Reflection](../formal/FrontierResearch/RepresentedActions/Read.lean) uses induction on the number of nodes in a single common reduct of d[X] and d[Y]. C021 extracts a finite chain between A(X) and A(Y). Besides these two tags, only literal endpoint programs are used. Link steps preserve assignments. A comparison step has a strictly smaller common reduct.

* Two pending programs have equal addresses, hence the same assignment. A pending program and an exposed tag cannot meet as an application and an abstraction.
* Two exposed tags must be of the same kind. The A case uses the raw graph. B gives a smaller comparison of labels. C gives two such comparisons, each at a proper subterm of the tag comparison. Apply induction and then σ or g.

This proves equality of the two assignments. No bound on a new join obtained by transitivity is needed.

For [preimages](../formal/FrontierResearch/RepresentedActions/Range.lean) consider the first edge leaving B(X) in a comparison with A(Y) or B(Y), omitting a literal identity of endpoints. An edge to a program requires an exposed B(d[Z]). It gives a strictly smaller comparison of X with the valid label d[Z]. A direct edge to A(Y) is impossible, and a direct edge to B(Y) compares X with Y. This proves backward closure and cancellation for X outside D. Inside, use the equations and reflection. Forward and backward closure give closure under meeting after possibly different numbers of steps.

For [extra fixed classes](../formal/FrontierResearch/RepresentedActions/Outside.lean) use the tagged self-applications of Shorten with literal template x ↦ J(B(x)). Each seed unfolds to this template on itself. In a common reduct with a raw label, the seed must have passed its pending stage, since the label starts with a binder. The first-edge argument then gives a strictly smaller comparison of that same seed with another raw label. This cannot continue. Two differently tagged seeds cannot agree in their pending stages. After unfolding, any link to a program would put a seed at a label, already excluded. The direct comparison gives a smaller join of the seeds. This excludes every pair of different indices.

## 3. A finite test for a whole family of maps

The following result applies to **any** c.e. set D of closed β-classes. Write

    Reach(D) = { X | Q X ∈ D for some closed Q fixing D pointwise }.

Suppose H is closed and for each t in a finite list the map H t sends D into D. Assume there is no single closed P with

    P t ∈ D,      P t = H t (P t)        for every listed t.                (1)

Then **one proper c.e. set of classes covers Reach(D)**. Neither an enumeration of the eligible Q nor a decision procedure for validity of a Q is assumed.

### Producing a failure

For a tuple u indexed by the list ask for a closed Q with, at every t,

    vₜ = Q uₜ ∈ D,       Q (H t vₜ) = H t vₜ.                            (2)

This is c.e. For some P the tuple uₜ = P t fails the test. Indeed prepare a waiting pair whose first projection is P. Look for a pair with projections P′,Q satisfying (2) and P′ t = H t vₜ. On the first such discovery return that pair. Then P = P′, so Q (P t) = P t by (2). This gives (1), impossible. If (2) alone ever held, one could take P′ = λt.H t (Q (P t)). Thus this tuple fails. The [formal search](../formal/FrontierResearch/RepresentedActions/TestPair.lean) takes one term as a proposed pair, enumerates all possibilities up to β, and needs saturation only in the proposed answer.

### Covering all returns

Start with any failing tuple. Replacing one coordinate by a variable X gives a proper c.e. success predicate on X. If this predicate covers Reach(D), stop. Otherwise replace that coordinate by some X in Reach(D) still giving failure. Choose a map R fixing D with R X in D. Apply R to the whole tuple. Failure persists, since a successful Q now would have given a successful Q ∘ R previously. Indeed H t vₜ belongs to D. Earlier coordinates already in D stay there. Repeated list entries may be processed together. After the finite list is exhausted the identity would succeed, a contradiction.

The [Lean proof](../formal/FrontierResearch/RepresentedActions/Barrier.lean) keeps the accumulated R explicitly inside the second equation in (2). It can be omitted on paper because it fixes H t vₜ. The witness to a missing class and the set covering all returns need not be obtained uniformly from D.

For finite D with at least two elements, Reach(D) is itself c.e. and proper by a shorter argument. On evidence that Q sends a waiting term to a given member while fixing the finite list, return a different member. The use below is for **infinite precomplete** D. Every closed map sending such a D into itself has a fixed class there, by the recursion theorem on a numbering of D. The obstruction in (1) concerns choosing several answers by the same program.

## 4. An effective family with no uniform choice

Use the [precomplete numberings and waiting names](equivariant-numberings.md#1-setting) of A113. We need a computable binary operation h on a nontrivial c.e. precomplete numbering with these two features.

1. h is jointly injective.
2. Among names y certified to satisfy y = h(x,y) for some x, equality of y is decidable.

### A tree construction

Names are finite ordered binary trees with leaves numbered by natural numbers. At a leaf i allow the rewrite

    i → the tree coded by φᵢ(i)

if this computation converges, using a total decoding of natural numbers. Take convertibility under these rules. This is c.e. Different steps are identical or at disjoint leaves and commute, so finite reduction is confluent even when there are infinite expansions. Distinct divergent leaves remain distinct. Precompleteness follows by making a leaf program ignore its argument and perform the requested partial calculation. Pairing trees gives h, jointly injective by confluence since no pair rewrites at its root.

For a tree y write r(y) for the rightmost leaf and l(y) for the number of right edges to it. Draw the partial deterministic graph with edge

    i → r(v)  of weight l(v)    when i expands to v.

Every reduction follows a finite walk from the original rightmost leaf, increasing right depth by the weight of the walk. Edits elsewhere do not count. A join of y with h(x,y) gives two walks from r(y) to the same vertex with weights differing by exactly one. The longer walk has one extra tour of a cycle of weight one. Zero-weight cycles cannot do this. A search starting at r(y) will find the first repetition on this promise.

In fact y equals a leaf on that cycle. Expand down the right spine to reach such a leaf at depth k. Unfold y = h(x,y) exactly k times and cancel k pairs on the right by joint injectivity. The leaf equals y. All leaves on the cycle agree since all edges except one have weight zero and hence identify two leaves directly. Conversely equal solutions have walks meeting by confluence, so their eventual cycles coincide. Thus the finite cycle, canonically numbered for instance by its least vertex, decides equality on certified solutions. Each such class determines the parameter by injectivity. There is at least one solution for every x, by a leaf instructed to expand to the pair of x and itself.

### Transferring the operations

By [Lachlan's isomorphism theorem](../sources/README.md#computable-maps-of-β-classes) we may put h on any nontrivial c.e. precomplete numbering M. For §5 take M to be all closed β-classes, transport a given computable injection σ there as well, and use X ↦ [X] as the raw graph. Thus d itself is induced by a closed injection.

Extend σ⁻¹ on the range to a total computable operation j on M. For each name i use a waiting name jᵢ. Search for either an input with σ-image equal to i or an earlier equivalent name k < i. Return that input or the already computed jₖ respectively. On the range this works by induction on i and injectivity. Elsewhere the least name of a class receives no instruction and every other name in it points down to that same value. This is [A006's extension argument](../research/approaches/A006.md#extending-a-partial-assignment). Simply totalizing a partial computation would leave extensionality off the range unchecked.

For a left parameter t(x) = ⟨K,x⟩ define

    g(t(x),b) = h(x,jb).

For a right parameter q = ⟨K′,I⟩ require g(q,b) = jb. Here K,K′ select the first and second argument respectively. On **all** parameters a take the β-class of

    (π₁ a) h(π₂ a,jb) (jb),

where h and j are computed on codes before forming the applications. This is total and respects β even when π₁ a selects neither branch.

## 5. Excluding collective return

Use §1 with this g. Put

    H X Y = F (V d[t(X)] Y).

This is a single closed term. On D the requested equation b = σ(g(t(x),b)) is exactly

    b = σy,       y = h(x,y),       y = jb.

It follows that the set S of all data d(b) solving any of these equations is c.e. and inequality among its members is c.e. on syntax. To test two raw terms, search for witnesses of membership up to β and compare the recovered cycles of jb. The answer does not depend on those witnesses. Each solution determines its parameter x uniquely. The inverse row at q is **excluded** from this test.

Take two distinct closed parameters X₀,X₁. There is a Z such that for any closed P with P Z in S, every other value of P in S agrees with P Z. Otherwise a waiting Z could return Y upon evidence of different answers P Z and P Y in S. The [checked version](../formal/FrontierResearch/RepresentedActions/Choice.lean) uses the stronger protection result of Equations. There is no selector (1) on X₀,X₁,Z, since it would have to give equal answers on X₀ and X₁. Thus §3 applies to D.

For any W acting by σ on D, let U = V d(q). Then U sends D into itself and U ∘ W is the identity there. In particular

    X ↦ Uᵏ (Wᵏ X)

fixes D for every k ≥ 0. If Wᵏ X lies in D, this map witnesses X ∈ Reach(D). This proves the [simultaneous bound](../formal/FrontierResearch/RepresentedActions/Delay.lean). Applying the avoidance clause of A083 to this one proper predicate proves the tail assertion. The sequence consists of zeros, meaning terms with no abstraction reduct. No computability of the sequence or of the cutoff is asserted.

There is also a conclusion about [complete histories](../formal/FrontierResearch/RepresentedActions/Paths.lean) for each W separately. Entry into D is c.e. for fixed W, is invariant under meeting and misses at least one component. Use the two fallback points of [Histories.families](../formal/FrontierResearch/Histories.lean), one in D and one in a missing component. This gives infinitely many disjoint complete histories never entering D. If σ has a nonrepeating point, first use Histories.avoid on entry and repetition, with the missing point and a copy of the nonrepeating point as respective fallbacks. This gives a point missing both tests. Now use their union in the family construction. All resulting histories have distinct terms at distinct integer times. The [A006 shift](../research/approaches/A006.md#a-concrete-shift) has such a point in a divergent column.

## 6. An exact two-slot example

Here is an ordinary application to [C016](../research/claims/C016.md), including the case of two fixed data under reversal. It uses a specific classifier. Write E for the pair relation there, with all diagonals identified, the chosen exceptional pairs identified with their reverses and no other identifications. The set M of E-classes is nontrivial, c.e. on names and precomplete. In fact

    X ↦ [π₁ X,π₂ X]ₑ

is a surjective numbering of M by closed terms respecting β, so a totalizer for β also works for M. Use this raw graph in §1. Take σ to be reversal. Use g(a,b) = h(a,σb) with the operation h of §4 transported to M. No special parameter q is needed, since σ is its own inverse.

The label C X = d[X] is exact on Church pairs. On D the equations with H X Y = F (V d[X] Y) have the same separation property as in §5, with j = σ. Choose X₀,X₁ naming different E-classes. The argument with Z again gives a list of three with no selector. In particular this failure occurs on the labels, before forming two slots.

Now set

    T(u,v) = G G u v,       G = λw a b z.z (w w b a),
    A x = T(x,F x),         D′ = A(D).

This is exactly the C016 data set. It is c.e. by enumeration of the image followed by saturation under β. The closed L = λx z.z x reverses its slots. By [slot recovery](../formal/FrontierResearch/Slots.lean), A is injective on D. We claim **one proper c.e. set covers Reach(D′)**.

If no map fixing D′ sends a zero into D′, the c.e. predicate of having an abstraction reduct suffices. It misses Ω. Otherwise let R fix D′ and let R z belong to D′ at a zero z. Then some closed B satisfies B(A x) = x for every x in D. Here is the reduction argument justifying this step.

1. Join R z to a two-slot expression. Using the [shape and finishing lemmas](../formal/FrontierResearch/Slots.lean), reduce the common term further to finitely many wraps λs.s(…) around G G a b with closed a,b. The number of wraps can be zero.
2. Mark the occurrence of z in the reduction from R z. Track marked subtrees through all contractions. Each surviving mark is a closed reduct of z and hence still a zero. No contraction can use a marked term as its operator abstraction. Therefore the same exterior steps are available with Ω replacing every mark, omitting steps inside marks. This includes copying and erasing marks.
3. In the finished term every closed zero subterm lies inside a or b. Each wrap and the entire raw spine G G, G G a, G G a b have abstraction reducts. A subterm headed by a variable bound by an enclosing wrap is open. G is normal and its closed subterms are abstractions. Thus replacing the marks still gives a wrapped slot term. By [Ready.convert and uniform](../formal/FrontierResearch/Slots.lean#L310) we have R Ω equal to a slot term and hence R X = T(B X,B′ X) for all closed X. Use R(A x) = A x and slot recovery.

Consequently H′ t Y = A(H t (B Y)) sends D′ into D′. Any selector on D′ gives one on D by postcomposition with B, using B ∘ A only on D. This contradicts the three-parameter failure, so §3 proves the claim.

For every closed W agreeing with L on D′, the map X ↦ Lᵏ(Wᵏ X) fixes D′ and still lands there whenever Wᵏ X does. Thus no choice of W and k even depending on the particular input can cover all inputs by entry into D′. The argument also prevents a closed retraction and hence simultaneous satisfaction of the two C016 laws for this C.

## 7. Scope and next question

The [A006 graph representation](../research/approaches/A006.md) concerns equality of two applications. Here one closed injection actually acts on an encoded copy of the entire given injection, with exact inverse images there. The price for the explicit F is an infinite family of extra fixed components. Sections 3–6 obstruct a different procedure, namely forcing every input to return to the copy. By comparison, for a retraction onto the image of a closed embedding with closed left inverse, every point belongs to Reach. Such an embedding cannot support the choice obstruction of §5. In particular a direct change of coding can matter.

[Earlier examples](../research/approaches/A050.md) also exclude retractions for particular classifiers. The claim here about returns allows different maps and different numbers of steps, with one common missing tail. Neither [A099](../research/approaches/A099.md)'s full feedback nor the equalities of [A103](restricted-feedback.md) are assumed. For an arbitrary exact C one cannot simply assume a binary reader for h. For a fixed set with two members a still simpler warning applies. If no closed map exchanges them, every unary endomorphism on them is constant or the identity. Then P t = H t A for a fixed member A solves (1) on any list of endomorphisms.

**Next question.** Can a closed W agree with the two-anchor shift on the represented set while leaving every outside component without a fixed point? An obstruction would have to address the components that never enter, and a positive construction would have to account for every such component. Neither the effective shift alone nor the failure of a retraction answers this.
