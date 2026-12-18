# What changes when name assignments are printed only once?

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7855892915) · [Two requests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7855911680) · [Finite deletion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7855931289) · [Sparse list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7855981908) · [Independent anchors](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7856016477) · [Checks](../reviews/repeated-assignments.md)

Use finite untyped λ-terms up to pure β. All arguments and solutions are closed unless explicitly open. They may diverge. We test the [name assignments of Partial columns §§1,7–8](partial-columns.md) on a bare list. The point of using names is to get an upper bound on **all** closed fixed classes, since two applications of the operator send every term to a named value.

* Giving each required assignment its own address forces **one periodic class**, even if the program never repeats a request for the same spelling. No extra collapse rule is needed. Large deletions still force the same answer when equivalent names have a separate presentation.
* With the very same prescription as a function of program text, we can implement all the basic equations **implicitly** with exactly the requested kernel. For every n ≥ 1 all n intended anchors stay different. However the operator has **countably infinitely many fixed classes** and countably infinitely many cycles of each positive length, already outside those anchors. Every periodic class still has a name. This example realizes [the first-projection prescription of §7](partial-columns.md#7-the-original-shift-is-universal-too), without the extra priority rule of §8.
* The first conclusion includes the priority rule. The second illustrates why the separate presentation assumption matters. Adding the priority rule to the sparse program changes its syntax. Neither our separation proof nor its proof of extra cycles justifies a claim for that modified list.

These are ordinary results. The existence of a separated implementation with the priority rule, and [TLCA 25](../research/problem.md), remain **open**.

## 1. The syntax and the comparison used below

Define

    A(i)  = λl r.l ī              B(x) = λl r.r x       □(x) = λs.s x
    d(i)  = □(J(A(i)))            F(x) = □(J(B(x)))     C(w) = B(□(J(w))).

Use normal Church numerals for indices, with a fixed computable coding of names. The tags A and B are disjoint injections. The spelling of J(w) in the definition of C is an application. Write J[w] for the inlined output abstraction. We can and will use F = λx.□(J[B(x)]) and inlined representatives of d(i). A prescription depending on syntax uses the stipulated literal spellings throughout.

Use the [six and four argument list](moving-stop.md#1-the-observations). With p,q,a free write

    o = λu v.v                    s(t) = λu v.u (t u v)
    G(t) = q p q a t              H(t,x,v) = p p q a t (a x) v
    f = λp q a t y v.p p q a t (a E) ((p p q a (s(t)) y (G(s(t)))) v)
    g = λp q a t.H(s(t),D,G(s(t))) G(t).

Install p=f,q=g, with E,D normal expressions at free p,q,t, independent of a. The formulas use capture-avoiding insertion and the local name a in E,D is always fresh if present under a binder. At t₀=o, tₖ₊₁=s(tₖ) the raw ends of edge k are the two substituted expressions E,D. D will also denote an equivalence on names when working outside the list templates. Put J[x]=λa.H(o,x,G(o)). An edge can be used in either direction. The vertices are β-classes, **each address is a separate edge**, and loops count. All comparisons are at the actual syntax of this list.

Here are the [ordered comparison](ordered-links.md#2-actual-joins-including-unfinished-reductions) facts used below. Write Lₖ(x)=H(tₖ,x,G(tₖ)). With ends Pₖ,Qₖ the front and back expansions are

    H(tₖ,x,v) →* H(tₖ,Pₖ,Lₖ₊₁(x) v),            G(tₖ) →* Lₖ₊₁(Qₖ) G(tₖ).

J[x]=J[y] iff x,y are connected by a finite path. Each link is realized one level up by taking opposite expansions and then transported through the preceding fronts. Conversely a common reduct of the two inlined labels gives an ordered certificate between x and y.

* A leaf has a join at a strict subterm of that endpoint.
* A branch at edge k has two certificates from x and y to its opposite raw ends, using strictly later edges. All leaf comparisons are still at strict subterms of the original endpoint.

Indeed by exact weak head factorization to the specified endpoint, the head steps record completed front expansions. With at least two arguments pending, compare the final wrapper and tail separately. At the one-argument stop compare the final tails separately and open the binders over a new tail variable. Each body has one more front, with that variable occurring once at the end of the tail. Graft the compared tails there. A nonempty tail keeps its split since a stage has no binder reduct. A terminal must take its four steps to match such a split, since earlier its immediate operator still admits a binder. This gives matching finite expansions with comparisons of corresponding tokens, by induction on the endpoint as in [the two readings](tree-presentation.md#2-the-list-gives-two-readings). Follow the two old positions. A first difference of front counts places them opposite the two ends of that edge. Descend in the children for the two later certificates. Coincident old positions give the leaf by stripping the wrapper. In particular this argument has not changed to a larger common endpoint.

Flattening a certificate yields a walk with **no consecutive equal edge indices**. In a nonempty certificate the top index is strictly below all others, and this rule recurs on the two sides. Between consecutive edges the comparison is a leaf on their actual raw ends. The first and last comparisons use the actual input terms.

**The first projection is faithful.** Let K = λx y.x and I = λx.x. Write π₁(v)=v K. Then

    π₁(J(x)) = π₁(J(y))      iff      J(x) = J(y).                        (1)

For necessity reduce the two projected outputs first to the stages with a=K, then join. Use the same comparison but retain each entire K u as the token instead of removing the wrapper. The stage never uses that operand as an operator. All pending arities and the one-use tail graft are the same. A leaf thus gives equality of K u and K v, hence u=v by applying I. All raw links are unchanged since their ends are independent of a. This proves connectivity. Sufficiency is immediate. The second projection uses λx y.y and loses the operand, as in [the earlier falsification](partial-columns.md#falsification-by-changing-the-reader).

## 2. What a cycle forces

Suppose x is on a finite simple cycle of edge instances in the graph. Two parallel edges suffice, as does one loop. At the least index k on that cycle, both ends are connected to x by later edges. Consequently

    Lₖ₊₁(Pₖ) = Lₖ₊₁(x) = Lₖ₊₁(Qₖ).

After k front expansions from the root there is a context containing one Lₖ. Replace that occurrence by

    H(tₖ,Pₖ,Lₖ₊₁(u) (Lₖ₊₁(v) G(tₖ))).

Reclose the outer binder. At v=x this is one front and one back from the corresponding item on u. At u=x it is two fronts from the item on v. Thus there is a binary program Dₓ with

    Dₓ(u,x) = J(u),                Dₓ(x,v) = J(v).                        (2)

These hold with u,v free. A fixed preprocessor and postprocessor can be put on these equations. If the payload of every pin for a closed operator H lies on such a cycle, meaning H=M ∘ J ∘ L and each L(t) lies on a cycle, then H has just **one periodic class**. In fact a common positive power fixing two given periodic classes would give the two adjacent tests at every pin by postcomposition. [Tree presentation §1](tree-presentation.md#1-two-readings-at-one-argument) proves the required diagonal contradiction. At least one fixed class always exists by self-application.

### Two different requests

Use names i with a c.e. equivalence D and a computable action σ respecting D. The algorithm p on spellings satisfies

    p(A(i)) = i,                p(C(w)) = σ p(w)                         (3)

literally, using the canonical spellings in these clauses. The required identifications at J are

    A(i) — A(j)    for i D j,             C(w) — A(σ p(w))    for all w.     (4)

For any s let i=σ p(s). The link gives J(C(s))=J(A(i)). Consequently

    C(C(s)) = C(A(i)),            p(C(s)) = p(A(i)) = i.

In the second equality we use (3), not a claim about p on arbitrary convertible inputs. The two spellings C(s) and A(i) are different. Their two requests in (4) therefore give parallel edges from C(C(s)) to A(σi) if printed at distinct addresses, allowing arbitrary β-equivalent endpoints. Apply this with s=B(t). Then C(C(s))=B(F²(t)), the input to J in F³(t). Now (2) forces one periodic class for F³ and hence for F. The periodic sets of a map and any positive power coincide.

This proof only needs these two address instances for each s=B(t). It allows additional prints, including the priority rule. Even if all C-spelling requests are omitted, in the first-projection prescription of §4 one can take A(i) and a successful spare referring to the reflexive proof for i. Those inputs are β-equal with identical p value, so their two printed requests suffice whenever (4) still holds. Suppressing literal repetitions does not handle either pair.

## 3. Deleting any finite set of edges

Here is a result that needs no particular method of implementing the assigned equations. Designate some of the edges as internal, with a c.e. list of the corresponding indices. In the argument about removing finite sets it is enough that the full graph be c.e. Use a precomplete numbering with c.e. equality of points. Suppose f(z),g(z) are computably supplied vertices on names z, each well defined up to **internal connectivity** on that numbering. Suppose f(z) and g(z) are connected in the full graph for every z. Assume their common full component is nonconstant in z.

**Claim.** They remain connected on deleting any finite set of noninternal edges. Otherwise fix such a deletion. The alternatives at a name are remaining connectivity or a particular ordered pair of different remaining components among those touching a deleted edge. This is a finite choice of components, fixed nonuniformly. Each alternative is c.e. by searching for paths to the specified representatives. The alternatives cover all names by the original connectivity. They are mutually exclusive and invariant on the numbered space. Hence the answer must be constant by [precompleteness](equivariant-numberings.md#1-setting). Indeed if two answers occurred, a waiting name could compute its own answer and return a spelling for a different one. A constant pair of different components would put f in one full component everywhere. This proves the claim.

Suppose f(z) is incident to no internal edge and differs from g(z). Find a simple path to g(z), delete its noninternal edges and find another path. The first edges at f(z) differ even as edge instances. Follow the second simple path to its first later meeting with the first path. This gives a cycle through f(z). In particular (2) holds there.

**A computable second reading.** Use no internal edges, closed syntax modulo β as the numbering, and f(z)=L(z) for a closed L. Suppose g is a computable map on classes with J(f(z))=J(g(z)) for every z. If some M ∘ J ∘ L has two periodic classes then f=g on all inputs. Indeed the common component is nonconstant. At each pin either f(z)=g(z) or (2) holds at f(z). The latter is a c.e. test by searching for its two open proofs. Two c.e. invariant predicates covering all closed inputs cannot both have a miss. A program waiting at its own name could return a missed input of the first predicate found. Thus if f and g differ once, (2) holds at every pin, impossible. This extends the [implicit identity theorem](tree-presentation.md#2-the-list-gives-two-readings) to a second reading without a closed implementation.

**Application to the names.** Suppose D is precomplete and D-equivalent A names are connected using only edges avoiding all C(A(i)) vertices. One can take those edges as internal. Apply the claim to

    f(i) = C(A(i)),                  g(i) = A(σi).

The first reading respects D already in β, by the first clause of (4), and the second by internal connectivity. The readings are disjoint, and (4) makes J(f(i))=J(g(i)). If this common component is constant, F is constant on the data d(i). Since F² has image among the data, F³ is constant. Otherwise we have a cycle at every C(A(i)). For any s the equality J(C(s))=J(A(σ p(s))) yields C(C(s))=C(A(σ p(s))). As in §2 this suffices for F³. In either case F has just one periodic class.

More generally the internal edges need only avoid the **chosen** f(z) when proving (2) there. In the application it is enough that for each i separately the connections of D-equivalent A names can avoid C(A(i)), even using different paths according to i. To avoid any effectivity assumption on which edges are internal, argue directly for a given finite deletion disjoint from those paths. Remaining connectivity is always c.e. and the finite alternatives are invariant. For each i take as internal the set of edges used on the specified paths.

## 4. The sparse implicit list

We now give a bare list satisfying **all of (4)** with the exact kernel requested in [Partial columns §1](partial-columns.md#1-exact-cost-of-inconsistent-assignments), on which n distinguished anchors are distinct. In contrast with §3, the connections for D can use actual C vertices. We will compute the unrestricted count in §6.

Use [A006](../research/approaches/A006.md#a-concrete-shift) with n ≥ 1. The names are c₀,…,cₙ₋₁ and (e,k) with e,k natural. The shift σ fixes the anchors and increments k. Give each e at most one instruction, the result of running program e on e. Use an acceptable numbering with a decidable reserved set m(v) of divergent programs, with m injective and a computable inverse there. For instance take the even numbers as reserved. An instruction from e to name i identifies (e,k) with σᵏi for every k. A directed cycle of columns with positive total offset identifies all its heights with c₀. Take equivalence closure to obtain D. This is c.e. and precomplete by using the height-zero name of a program ignoring its input and executing the desired partial computation. The original σ on names modulo D has exactly the n fixed classes by A006. We do not assume its image will reflect D.

The assignment p is the [§7 prescription](partial-columns.md#7-the-original-shift-is-universal-too). First apply (3), recurring on a proper subterm at C. On a spare spelling (λu.A(i)) m̄ with u unused where m codes j and a proof of π₁(J(A(i)))=π₁(J(A(j))), return j. Otherwise, on **default** spellings w, give

    p(w) = (m(code(π₁(J(w)))),0).

Here m in the last line denotes the reserved-index function. Use an injective syntax coding and fixed application spellings. Thus different default texts give different reserved indices. No decision about β-equivalence is in this calculation.

### Actual edges

Give each of the following requests exactly one address, with a filler Ω — Ω at unused addresses, Ω=(λx.x x)(λx.x x). No request vertex is Ω.

1. For **each** name i print A(σi) — C(A(i)). At an anchor cⱼ take B(d(cⱼ)) as second end, with the literal inlined label in d. We specify below how this end is released.
2. On each column instruction from e to i print A(e,0) — A(i), with A(e,k) abbreviating A((e,k)). Process instructions one at a time in an effective order. If this instruction completes a positive-weight directed cycle in the column graph, use A(c₀) in place of A(i).
3. For each default spelling w, with i=p(w), print A(σi) — C(w).

The first clause includes anchors only once. No assignment for a C spelling or successful spare is printed separately. Only height **zero** is used as the source of a column instruction. The directed graph of column instructions has outdegree at most one, so cycle testing at a finite stage is effective. The list can reserve addresses 0,…,n−1 for the anchors. Use disjoint ranges thereafter for ordinary names, stage numbers processing at most one new instruction at a time, and codes of potential default spellings. A failed test uses the filler. Repetition of the actual requests would change the proof.

### Realization and the anchor decoder

Use [numerical self-reference on text](congruence-feedback.md#3-self-reference-and-exactness) for the finite syntax of J, including its use in p. For clarity, from a proposed numerical program index build the printer with a universal simulator at that index returning the two finite raw endpoint codes at an address. All logic about the spelling of J, default cases and the bounded certificate checks takes place in the numerical program, which reconstructs the printer's text from the index. The construction of this text does not run the program. Kleene's recursion theorem permits this use of the final index. Each computation at an address terminates. At a reserved anchor use the explicit branch below in the term rather than the simulator for its second end.

Use [normal templates](finite-without-return.md#2-normal-generators) at free p,q,t. Numerical evaluation and the term interpreter can be guarded by replacing each application recursively by t I I followed by the translated operands. At any Church numeral t I I = I. The two actual generators are closed normal terms. Ordinary ends need only convert to the specified results.

For the n reserved second ends choose the branch

    Rⱼ = λu.B(□(λa.H(o,A(cⱼ),G(o))))

with u unused and p,q still free. Use the literal normal template for each B and □ here. After installation the body is exactly B(d(cⱼ)). Use a selector on t with n+1 branches and give the selected branch t as a **final argument**. Thus the second end has form

    select(t) R₀ … Rₙ₋₁ R* t,

where the remaining branch evaluates the ordinary request at that address. The selector can use the same guard so the expression is normal at a free t, with the guarded head of the selector beginning in t. Keep the displayed branches and the applications to them literal. Choose the ordinary branch normal by the numeral guard on its argument. With the branches left as free letters, the selector prefix at tⱼ reduces to the jth letter. Weak head evaluation must reach that bare variable. Consequently at the reserved address, every reduction of the raw second end either retains an outer application with last operand a reduct of tⱼ, or is a reduct of the **literal** B(d(cⱼ)). Indeed factor at the last application by exact weak head factorization. Until the displayed final argument is consumed it is still last. At that step the body is released. This is the [literal dispatch](anchor-rows.md#literal-endpoints) used only at these addresses.

### Checking the entire kernel

Let the actual kernel on tags mean equality of J outputs. The first clause gives

    d(σi) = F(d(i)).                                                       (5)

Thus the height-zero instructions give their required translates. On a redirected cycle the redirected column has value d(c₀) at zero, hence at every height by (5). Following the original instructions backwards around the cycle gives this same conclusion on every column there, so the omitted original instruction also holds. No two different cycles share a vertex. This proves every required D link.

For the second clause of (4) induct on the spelling w. The default and A cases are printed. For a successful spare, w=A(i) modulo β and J(A(i))=J(A(j)) by (1), so C(w)=C(A(j)). For w=C(v), induction gives J(w)=J(A(σ p(v)))=J(A(p(w))). In both cases use the first edge rule at p(w). This proves all assignments. Conversely each genuine print is a D link or an assignment, up to β, including redirected links by the definition of D. The filler is trivial. The kernel calculation of §1 now gives **exactly** the equivalence generated by β and (4).

In particular F²(x)=d(σ p(B(x))) for every closed x. This includes all inputs with no normal form. Any periodic class is therefore a named value. The name equivalence induced by equality of d values can be larger than D, as calculated by [Partial columns (3)](partial-columns.md#1-exact-cost-of-inconsistent-assignments).

## 5. Trees at the actual outputs

Work in the graph on β-classes in §1. Ignore the isolated filler. First observe that each reserved A(m(v),0) is disconnected from every B vertex and from the other reserved height-zero vertices. To see this, use the graph of A vertices alone with edges of type 2 directed from the instructed column. It has outdegree at most one. Two vertices in one undirected component have meeting forward paths, since meeting is transitive along paths in such a graph. A reserved height-zero vertex has no outgoing edge. Every A vertex of positive height and every anchor also has no outgoing edge of this type. Thus none of those other vertices belongs to its component. The edges of types 1 and 3 touch the A part only at positive heights and anchors. This proves the observation without assuming any separation of B vertices.

Give edges the displayed directions with the following exception. For each default spelling w with i=p(w), orient the two edges through A(σi) by

    C(A(i)) → A(σi) → C(w).                                               (6)

The first edges at (6) are distinct since the indices i are distinct reserved height-zero names. Also their sources are distinct by injectivity of B and □ and the reserved-vertex observation. Outdegree is now at most one, counting each address separately. Indeed the A sources in clause 2 are disjoint from the A sources in clauses 1 and 3. The shift is injective on literal names. The only B sources are the first vertices in (6).

For **every x in the image of F**, B(x) is a sink. Otherwise x=□(J(A(i))) for a reserved height-zero i, but being in the image gives J(A(i))=J(B(y)) for some y, contrary to the observation. In particular this covers all fixed and periodic x. A component with a sink is a tree even as a multigraph. Every node reaches that sink, and a loop or an undirected simple cycle, including two parallel edges, would have to be a directed cycle by outdegree at most one. Hence between any two vertices of the component a walk with no immediate backtracking follows the unique simple path. In particular an ordered comparison from a vertex to itself has just a leaf. Agreement between images F(x),F(y) for x,y in the image already implies x=y, since two sinks in one component coincide.

**Separation of anchors.** Suppose d(cᵢ)=d(cⱼ) for i ≠ j and minimize the size of a common reduct of the two inlined terms. Strip □ and use the ordered comparison at J. The two A vertices point directly to the common sink B(d(cᵢ))=B(d(cⱼ)). The walk must use those very two address instances and nothing else. Between them it compares the two raw second ends at one strict subterm. A common reduct there cannot be pending on both sides since the distinct tᵢ,tⱼ have no common reduct. It cannot be pending on just one side since the other gives an abstraction. Thus the two literal B(d(c)) terms have that join. Stripping B, whose rigid head never uses the operand, gives a smaller common reduct of the two inlined d values. This is impossible. Renaming the fresh binders after stripping them causes no change in the closed arguments. The argument needs the release of the literal B terms in §4. Mere agreement of the raw prints with them modulo β would give no such size bound.

Together with (5) this proves n distinct closed fixed classes.

## 6. Other fixed points and all periods

Take **any** closed H and put

    R = λv t.□(J[B(v v (H t))]),             U(t) = R R t.

Then U(t) = F(U(H t)), by two head steps to the inlined expression. In particular every U(t) is in the image of F. We claim

    U(t) = U(s)    iff    Hᵐ t = Hᵐ s for some m ≥ 0,
    U(t) ≠ d(cᵢ)   for every i.                                           (7)

For the first claim sufficiency follows by unfolding. At a join, both paths either retain the final operand up to reduction or have passed to the displayed □ form by [the two pending stops](../formal/FrontierResearch/Shorten.lean). Mixed cases are impossible. Pending agreement gives t=s. In the exposed case strip the two boxes. The endpoints B(U(H t)),B(U(H s)) of the ordered comparison are sinks, hence the same vertex. We have just a leaf comparing these literal payloads. Strip B for a strictly smaller join of U(H t), U(H s). Induction on endpoint size proves necessity, with arbitrary closed operands throughout.

For the second claim a join with an anchor must have passed both pending stops. Strip □. The walk from B(U(H t)) to A(cᵢ) must be precisely the corresponding anchor edge, since the former is a sink and the latter points to a sink. Thus the comparison at a strict subterm is between literal B(U(H t)) and the raw anchor end. The literal binder forces release, so stripping B yields a smaller join of U(H t) with the same d(cᵢ). Choose a least counterexample over all t for a contradiction.

With H=I this gives a closed injection into the fixed classes disjoint from all n anchors. To get each exact period r ≥ 1 take states ⟨k,v⟩ with k a cyclic list of r distinct normal selectors and v any closed term. Use H rotating k by one and leaving v unchanged, implemented by Church pairing and applying the selector to the rotated list. Then (7) distinguishes all r phases and all v. The unfolding equation makes F rotate the resulting classes in reverse. Countability gives the matching upper bounds. In particular the quotient on the names in §4 strictly enlarges D even at period one.

**Why not choose anchors directly from the extra family?** We could have printed A(cᵢ) against B(U(tᵢ)) with H=I. This already implies d(cᵢ)=U(tᵢ) by fixedness and hence realizes the required assignment. It is a bad starting point for the priority rule. In any resulting finite-count program the same closed family t ↦ U(t) still gives fixed values, so its range is finite and therefore constant by the waiting argument. All those anchors merge. The direct links used above avoid this particular requirement and leave the anchors outside the family in (7).

## 7. The missing step

On the sparse list without the priority rule, the equation d(i)=d(σi) actually has solutions outside the n requested D classes, even modulo equality of d values. The [additional priority rule](partial-columns.md#8-force-the-upper-bound-by-a-rule-on-certificates) would force every such solution to equal a designated d(cⱼ). On any version retaining (4), that would control the **entire** fixed count. The rule adds edges between A vertices and can destroy the outdegree and sink proofs. One cannot assume that the same syntax and hence the same kernel will persist under this change. On the full explicit list the rule is already defeated by §2.

**A test of the literal priority modification.** Retain (4) and keep rule 1 of §4 for each ordinary name. Add the priority links to actual addresses, using at least one edge A(σj) — A(cᵣ) for each name j with d(j)=d(σj), as supplied by the rule with all translates. Then there are cycles through B(X) at arbitrarily late addresses for **every** fixed X, even if there is no merger.

Indeed X=d(i) for some i by coverage. Take infinitely many names j=(e,0) with instruction to i, using padding of programs. Then d(j)=d(σj)=X. Rule 1 prints A(σj) against C(A(j))=B(X). On an infinite subset the priority edges all go to A of the same anchor, since there are only n choices. Two such j give a four-edge cycle through B(X). The vertices at the two successors are different normal names and neither is an anchor. Any finite set of addresses can be avoided. Thus (2) holds at B(X) for every fixed X, and the tree argument of §§5–6 no longer applies. Pinning only at fixed classes is insufficient for the diagonal proof of §2.

The next test is whether priority **itself** can be implemented implicitly with a proof protecting at least two direct anchors. This would have to destroy the separation of at least some of the extra states of §6 while preventing even one incorrect choice where the candidates meet an anchor. We have no such proof.
