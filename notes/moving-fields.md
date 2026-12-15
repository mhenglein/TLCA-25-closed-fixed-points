# Tracking a recursive field through rotations

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7747125634) · [Finite equations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7747304281) · [Extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7747371278) · [Review and tests](../reviews/moving-fields.md)

Use either cyclic tuple constructor R of [Cyclic quotients §1](cyclic-quotients.md#1-actual-fields-at-a-reduction-endpoint), with any fixed arity m ≥ 2. The children are read up to rotation. Equality below is β, even on open terms.

**Theorem.** Let F be closed. Suppose for a fresh z and some k ≥ 1,

    Fᵏ z = C₀(z),            Cₗ(z) = z,          ℓ ≥ 1,
    Cᵢ(z) = R(…, Cᵢ₊₁(z), …)                   (0 ≤ i < ℓ).

Use any one designated position at each level. All other entries may be arbitrary terms with at most z free. Then a single closed term injects all closed β-classes into the **fixed classes of F**. In fact every sufficiently slow family in §4 does. This gives infinitely many classes and a pair inseparable by every partial computable β-invariant classifier total on fixed inputs, by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). One can use the two labels I and K, distinct normal forms. The whole composite-arity gap in [Cyclic quotients](cyclic-quotients.md) for this injection is removed, including when infinitely many fixed classes are reachable from every solution.

Here is the difficulty. A comparison edits a slow solution to one chosen fixed V. A second history displays a long path from this root to a slow terminal. Each rotation can switch to a different branch. Controlling every possible descendant is too strong. Instead identify all actual fixed solutions by equations, take the finitely many child tests needed at the distinguished path through V and retain just the finitely many equations witnessing the positive tests. This gives a **single bound on the rate of development** even though a bound on the initial delay can depend on the terminal. No hypothesis about normalizing solutions or deciding the tests is used.

## 1. Where a closed zero can sit

Call a closed term a zero if no reduct is a binder. Every solution X is a zero by X = Fᵏ X = C₀(X), confluence and the infinite weak head reduction of R. Call a term **displayed** if it is literally a reduct of an R node with some fields. Merely being convertible to such a term is weaker.

Recall the reading proof in Cyclic quotients §1. At every reduct the root is an application U W. The operator U is closed and convertible to D D A. Head exposure in W under a binder reads m fields in cyclic order. They are actual disjoint subterms of W, transported unchanged by the exposure. The positions are determined at this spelling by following their occurrences back through the deterministic exposure. Every further reduction preserves the list up to internal reductions and rotation. In particular one may replace the fields simultaneously with arbitrary other terms, respecting freshness. Replay the same control with field variables and fill in the new entries. The result is still displayed and reads those entries. The typing used there is only for the control. A variable for a field can never be applied, wrapped in a delayed expression at base type or erased.

We need one more assertion.

> A closed zero at a marked occurrence in a displayed node is either the entire node or inside one field, possibly equal to that field.

First U is a λI term (each binder uses its variable), since the closed control is λI and this property persists under reduction. It has no closed zero subterm. Indeed it reduces to λu.E with E convertible to D D A u by confluence and head exposure. By [cofinality of the code](open-invariants.md#1-two-exact-invariants), continue inside to D D A v with v a normal reduct of an iterate of G on u. For the direct version the same cofinal rounds develop D D and finish its head step on the state. The rotations on u normalize by the types in Cyclic quotients §1 with u at the required initial state type. The variable u persists by non-erasure. Now D and A are closed normal forms, D D and D D A have binder reducts, and the full application contains u free. No closed zero is left. But in λI reduction any marked closed zero would have a surviving copy, since its interior stays a zero, it cannot supply a binder and every substitution uses its argument.

In W perform just the exposure. Control steps preserve a marked closed zero as well. They never use a field as operator and never enter a closed zero on the route to head exposure, which would then be blocked. If the mark is outside or strictly encloses a field, it stays outside or strictly encloses one. This follows step by step since transported fields are unchanged and all contracted binders use their argument. At the exposed tuple every closed zero is inside a field, as the body and its application prefixes have a free head variable. This proves the assertion. It applies also with free names in the fields.

## 2. Selecting children by finitely many equations

For a set A of actual closed solutions write E(A) for the equivalence on closed terms generated by β and exchanges H(X) ↔ H(Y) for X,Y in A in any context (capture-free, also under binders). Thus proofs are finite. Use E∞ when A consists of all solutions.

**Reading modulo E(A).** If one endpoint of a proof is convertible to an R node then the other is too, and the two lists of child classes modulo E(A) agree up to rotation. For β this is Cyclic quotients §1. For one exchange reduce H(X) to a common reduct with the node. Mark each inserted X. Skip steps inside marks and replay exterior reductions with Y. They can copy or erase marks but a mark cannot supply a binder. If the endpoint is a mark, the context reduces on a fresh name to that name. Compare X and Y via C₀(X), C₀(Y), matching corresponding fields by congruence. Otherwise §1 puts every surviving mark inside a field. The new endpoint is displayed with changed fields related by the same exchanges and β. Compose along the proof.

Fix one solution V, for example by the fixed point theorem. Take the finite list

    Tᵢ = Cᵢ(V)   for 0 ≤ i < ℓ.

It includes a representative of V. Say a term is **near** for a given equivalence if related to some Tᵢ. For every field of every Tᵢ near for E∞, choose a finite proof of this fact. Take A to consist of V and all solutions used in the exchanges in these finitely many proofs. Write E = E(A), and call a term **selected** if near for E. Then

> At a selected parent, every child near for E∞ is selected.

Indeed match the parent to Tᵢ modulo E. Its given child matches some field of Tᵢ modulo E, hence that field is near for E∞ and was already selected by construction. Transitivity gives the claim. It makes no difference which witness or rotation is used.

For instance in [the universal subtree example](cyclic-quotients.md#6-reaching-other-fixed-classes) every class is reachable. Yet the tree T₀ of that example cannot itself be related to V by E∞. Its child I would have to match a code modulo E∞, impossible by the reading property. Thus even for a universal subtree one can discard paths.

## 3. A common slope

Put P₀ true everywhere. For P_{d+1} require a displayed node, with P_d at **all selected fields** in its reading. These predicates are downward closed in depth, and preserved under reduction by §1 and invariance of selection under β.

Write Δ for full parallel development. Use [the development rules](cyclic-quotients.md#3-full-developments-with-a-closed-label). A fixed E proof from W to Z has a constant cost a such that for all d,r,

    P_d(Δʳ W) and P_d(Δʳ X) for every X in A
        imply P_d(Δ^(r+a) Z).

A β link costs some a with W →* Δᵃ Z by cofinality. Monotonicity gives Δʳ W →* Δ^(r+a) Z. An exchange H(X) to H(Y) costs zero. Indeed Δʳ H(X) is literally (Δʳ H)(Δʳ X) in substitution notation. The substituted term never becomes a binder. The same holds on the Y side. Replace all marks simultaneously. For positive depth a whole mark is handled by the premise on Y. Otherwise §1 puts them inside the fields, preserving display. Corresponding fields remain E-related, so selected fields correspond, and induction on depth applies to those fields. In a chain the premise on A persists at every later time. Add the costs.

There is a constant c ≥ 1 such that **every selected Z** has some e ≥ 0 satisfying

    P_d(Δ^(cd+e) Z)     for every d.

Use the finite basis A together with the Tᵢ. Each basis element B has a chosen literal presentation R(fields) equal to B, using C₀ for a fixed solution. For each selected field choose one E proof from a Tⱼ to it. Take a common upper bound a on their costs (zero for an empty set). Take a common bound h with each presentation reducing to Δʰ B. Use c ≥ a+h. Induct simultaneously on the basis with e = 0. From depth d at time cd transfer to all selected fields at time t = cd+a. The literal presentations with fields developed t times have P_{d+1}. Each such term reduces to Δᵗ of its presentation by developing in context, then to Δ^(t+h) B by monotonicity. This proves the step. Finally transfer from a Tᵢ to any selected Z once, using the cost of that proof as e.

The use of the generating solutions as part of the induction is essential. We never require a uniform bound on the proof costs for all selected terms.

## 4. Keeping a slow terminal outside the selected classes

Use [Cyclic quotients §§3 and 5](cyclic-quotients.md#3-full-developments-with-a-closed-label) with the open body M(z) **literally F z**. To recall the construction, use I = λr.r and translate M by replacing each application by i applied to the two translated parts and replacing z by a a, leaving this new application unguarded. With fresh names put

    N = λi a.M′,          Q = λq t i₁…iₙ v j r k.I,
    Jₜ = λa.a Q t I … I N I a,               S(t) = Jₜ Jₜ.

Use n identities before N. This is a closed family in t. Choose n so large that J has head arity n+5 > m under its binder, is larger than D and A of the controller, and b = 2n+11 > cℓ. In the size comparison A denotes the control term, independently of the set of generators.

The calculation there uses only the guarded translation, for any open M. In b rounds the last development restores the original applications just before substituting the developed half. Thus S(t) is fixed by F, and for every p ≥ 0,

    Δ^(bp) S(t) = Bₚ(S(Δ^(bp) t))  literally,    Bₚ(z) =β Fᵖ z.

For p = kq join the open Bₚ(z) to q iterates of C₀ on z. By §1 of Cyclic quotients continue the common reduct to literal nodes down the ℓq successive designated fields, rotating forward to the original order where needed. Each designated field is still a reduct of the corresponding input on that side. The last is literally z. Only now insert S(Δ^(bp) t) in this reduction from Bₚ(z). This gives a reduct of the displayed development with **no further step at that terminal**. Every intermediate node is convertible to Cᵢ(X) for some i with X = S(t), by fixedness. All vertices including the terminal are near for E∞.

Suppose S(t) were selected. By §2 every vertex on this path would be selected. For large q the bound c(ℓq+1)+e ≤ bkq would give P_{ℓq+1} at the development and its reduct. Consequently the terminal itself must be displayed. But its final argument is J, whose head arity disagrees with the state reading in §1. This proves that no S(t) is selected. The delay e was allowed to depend on the **one** term S(t) under test.

## 5. Changing the other history

Suppose S(s) = S(t) = X with s ≠β t. By cofinality reduce S(s) to Δ^(bp) S(t) for a sufficiently large multiple p of k. Continue to the literal path of §4. On this history from s use the [edits in Cyclic quotients §5](cyclic-quotients.md#5-changing-a-second-computation-at-that-terminal) with V as replacement solution.

For clarity, a whole pair Jᵤ Jᵥ for reducts u,v of s changes to V. After its root step a pending application with final operand Jᵥ changes only that operand to λw.V. This pending region is protected until its own root contracts. At the start of this phase the operator reduces to λa.M′[I/i] and hence is convertible to λa.F(a a). Throughout a pending phase the original **whole region** represents X and the edited region represents F V = V. At its root step each surviving pair a a in the body receives the trailing half, creating whole pairs again. As in the cited proof these holes cannot supply binders even under reductions before substitution. The edit is therefore valid at the final endpoint and the whole edited term represents V. Each edit there, viewed at the level of the whole protected region, is an exchange modulo E∞. No equation between a half and λw.V is being assumed.

No region crosses any displayed constructor on the literal path. The constants D,A are smaller than J, and the application prefixes D D and D D A do not end in J. In the variable-headed tuple body a prefix ending in a field could end in J, but cannot be a closed protected region since its head is free. The full tuple has the wrong arity. At the terminal no half from s can coincide with the displayed half from t because the labels would have a common reduct. Its normal pieces Q,N,I are proper parts of every half. Hence all edits there are inside the labels. The terminal becomes

    Jₐ Jᵤ = F(Jᵤ Jᵤ) = S(u)

for possibly unrelated closed labels a,u, by erasure of the first label.

Every vertex after the edit remains near for E∞, since it has changed only by whole exchanges inside it. The root is selected since it represents V. Section 2 propagates selection down this very path, giving selection of S(u) in contradiction with §4. This proves injectivity. The argument makes no charge against a delay that another history could already have reduced, as in [the failed estimate](regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison).

## 6. What the power hypothesis adds

In fact a path as in the theorem already exists at k = 1, possibly shorter. To see this for k > 1, F z cannot have a binder reduct, since Fᵏ z would too. Nor can its head reach z with any number of arguments, since iterating that head reduction would give Fᵏ z a variable head. Hence Fʲ z has no binder reduct for any j ≥ 1. Mark the input F^(k−1) z in F(F^(k−1) z) and reduce to a common reduct with the displayed path, continuing to literal nodes on that path as in §4.

Every occurrence of z is inside a mark. A mark at the literal terminal cannot be z since the input has no variable head. A mark enclosing that terminal cannot be a tuple binder since the input has no binder reduct. Nor can it be a tuple body or one of its intervening prefixes since the local head variable would occur free in the mark. Its only possible free name is z. Therefore the mark is a whole node on the path. It is not the root, as that would give F w →* w on a fresh w by replay. Replace marks by w, replaying just the exterior steps. This gives a nonempty path for F w ending in w. The remaining suffix gives a positive length path for F^(k−1) z. Repeating shows that every length for Fᵏ is a sum of k positive path lengths for F. Conversely substitution concatenates any such paths. In particular if the set of lengths is nonempty, its minimum multiplies exactly by k. The direct proof in §§4–5 keeps the original path and shows explicitly why the solution is for F itself.

**Limit.** The result removes the need to follow one fixed choice of rotation or to bound the number of reachable solutions. It does require finite, persistent field readings that survive changes of zeros. No such decomposition for a general F follows here from finite exhaustion. Can one get the finite child test of §2 directly from a hypothetical complete list, without an R presentation? [Q001](../research/questions/Q001.md) remains open.
