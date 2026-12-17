# An infinite supply chain and a lower bound on the cost of a fixed point

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7801683027) · [Earlier one-step case](open-speed.md) · [Review and checks](../reviews/open-acceleration.md)

Can a program X with **one** free variable f and X =β f X take fewer than n parallel rounds to join fⁿ X for some n > 0? If arbitrarily small rates occur then [every finite fixed set has a point of rate zero](open-speed.md#1-observation-and-cost). The short return of the usual recursion on fᵐ does not give the required one-layer equation.

We prove two results in finite pure λβ.

* Every infinite head computation, allowing descents into operands, has an **infinite chain of supplies**. We can require that none of its binders be the literal identity. This works with no bound on the number of steps, no fixedness assumption and no finite branching assumption on the supplies.
* If some representative of X eventually uses at most **two** weak head steps between successive unary outputs, then d(X,fⁿ X) ≥ n for all n. Thus any example of acceleration needs arbitrarily long runs with at least **three** arbitrarily high rank events at every layer, in every representative. We also obtain this obstruction from a closed test.

The first result lets us follow the same chain through indefinitely many changes of argument. Unbounded finite chains alone would not justify the descent in §5. The count of closed solutions of a closed operator in [TLCA 25](../research/problem.md) remains open. The results here are ordinary proofs.

## 1. Which events must keep supplying other events?

Write a head event with j ≥ 1 arguments as

    (λx.M) U₁ … Uⱼ → M[U₁/x] U₂ … Uⱼ.

Give the event a fresh token on the result root of its contracted redex and on the root of each inserted copy of U₁. Carry older tokens by union, including from the contracted application root to the result root and from each replaced variable to its replacement root. Keep other surviving labels. Do not transmit an old token from the consumed abstraction. Write p →ₛ e if e consumes a binder carrying p's token. This is the rule of [open-speed §2](open-speed.md#2-transporting-a-supply-of-an-argument).

**Ray lemma.** In any infinite sequence of head events and descents into the last operand of an application, there is an infinite chain p₀ →ₛ p₁ →ₛ … of head events with nonidentity binders. Identity here means literally λx.x up to names and ignoring labels. Descents simply take the selected subterm.

To prove this, first give every node an ordinal allowance bounded by a fixed ordinal B. Use minimum in place of union. At a nonidentity contraction with binder allowance γ choose any α < γ and lower the result and inserted roots to at most α as well as inheriting older minima. At a literal identity there is **no** such requirement or new contribution. The result keeps the older minima. A nonidentity with allowance zero cannot contract.

We need termination even with these free identities. Consider the following evaluation tree on finite terms, open terms included. Permit a head contraction with any legal choice. At a bare lambda permit descent into the body. At a spine H W₁ … Wₖ, H not an application, permit in addition, for every i,

* inspection of Wᵢ unchanged, or
* jumping to Wᵢ Wᵢ₊₁ … Wₖ with the root of Wᵢ lowered by the label of the application that supplied Wᵢ. Keep the application labels of the later arguments.

These choices are available even at a blocked head. Call a term good if this tree is well-founded. Lowering labels preserves goodness by inclusion of possible unlabelled moves with the same ordinal choices. A literal identity remains literal. So does a nonidentity remain a nonidentity under a capture-free substitution for a free variable, since a fresh bound name cannot be provided by the replacement.

Prove two assertions in order for each ordinal γ ≤ B, using transfinite induction.

1. **Extension.** A good U with root allowance at most γ stays good on appending a stack of operands, provided each operand and each of the indicated labelled suffixes of this stack is good.
2. **Substitution.** For good M and such U, M[U/x] is good, taking the minimum with the replaced occurrence on each inserted root.

For extension induct lexicographically on the external stack length and the well-founded tree height of U. With empty stack the assertion is given. A contraction internal to U keeps its root bound, including when it contracts the whole of U. An internal suffix jump keeps it too, through the final application or the mark on the final operand. These moves leave the external stack in place and decrease the second index. Inspections end in good terms, as do jumps to external suffixes.

It remains to consume the first external argument at a bare lambda. Literal identity gives the first labelled external suffix, possibly with a further lowering. Otherwise the chosen α is strictly below γ. The body is good by inspection under the bare binder. Substitute the operand lowered at its root to at most α by assertion 2 at α. Lower the result root as required. Now apply the induction on shorter stack, with the same bound γ. This includes γ = 0, when only the identity can consume that argument.

For substitution induct on the evaluation tree of M. At a spine headed by x the instantiated operands and labelled suffixes are good by induction. Use extension at γ, lowering the root of U by the occurrence label. At other heads the moves commute with substitution, including binder descent after freshening. The root operations commute because both orders take the minimum of the same labels. Any allowed choice in the instance was available in the template. This proves both assertions. All finite terms are now good by structural induction. For an application use extension at B with a single operand, whose labelled version is good by monotonicity.

If there were no infinite chain in the supply graph restricted to nonidentity events, assign each such event e the ordinal

    h(e) = sup { h(t)+1 | e →ₛ t, t nonidentity }.

Take B strictly above all these heights and start all labels at B. Choose h(e) at e. The allowance on the binder is the minimum of B and the heights of all its nonidentity suppliers, so the choice is legal. This gives an infinite branch in a good tree, a contradiction. No commutation of the literal identity test with preprocessing was assumed.

## 2. Comparing adjacent layers

Observe the ordinary head computation of X until f U, count one layer and continue in U. Allow either of the following hypotheses, always with no free names other than f.

* X =β f X.
* Observation gives infinitely many unary layers and X(Ω) =β Ω X(Ω), with Ω = (λv.v v)(λv.v v).

The second includes X = Y f if Y is a fixed point program on every closed input, by the [two divergent tests](closed-choices.md#1-which-programs-agree). In the first case let ≃ mean β-equality. In the second it means β-equality after filling f by Ω. We will obtain the lower bound in the first case at f and in the second at Ω. Productivity and the relevant equation persist on passing to a tail, by cancellation. Replacing a term by a β-equal spelling does not affect these hypotheses.

Let d(A,B) be the least number of parallel β-rounds from A to a common reduct with B, charging nothing for the path from B. A round contracts a selection of existing redexes inside first. For a fixed point at Z, where Z is f or Ω as appropriate, the ratios d(A,Zⁿ A)/n tend to their infimum and this value depends only on the β-classes, by [the parallel diamond](positive-rate.md#1-rate-and-return-time).

We recall the [projection and shift facts](open-speed.md#2-transporting-a-supply-of-an-argument), including the [Ω test](open-speed.md#a-pointwise-equation-suffices). Return now to **ordinary ranks**, initially zero. Raise a result or insertion root by maximum with the inherited labels and one plus the consumed binder rank, even at identity. The event rank is that of the binder. Every supply increases rank by at least one. Keep the unshortened observation for this measurement.

* A path of k rounds skips only events of rank below k. In particular the price of displaying n layers is greater than the rank of every event in the first n layers. For the Ω test stop at literal Ω applied to one argument. The filled trace agrees step for step. As in the cited Ω test, no earlier operator can fill to literal Ω. It would have to be f or already Ω, the latter impossible by productivity. A reduction of the filled term lifts to the open term, discarding contractions internal to Ω which do nothing. Any join with Ωⁿ X(Ω) displays n such layers and its open lift displays n unary f layers by productivity. Thus the price bound applies.
* There is a single order-preserving shift e ↦ e′, defined on events of rank at least c for some positive c. It advances the layer by one. The binder and all arguments agree componentwise under ≃, ranks drop by at most c and supply edges between matched events persist. This follows by projecting through one fixed join with the one-layer expansion and pulling the surviving events back. Matching after the Ω filling gives exactly the same order on the open trace.
* Taking c complete parallel developments leaves precisely the events of original rank ≥ c, in their layers and order. Supply edges between surviving events are unchanged, arities are unchanged and the corresponding binders and arguments are reducts.

Suppose some representative eventually takes at most two head steps per layer. Start there, drop the finite initial exception and reset ranks. Assume for contradiction that the infimum rate is below one. On the infinite chain of §1, infinitely many edges must advance by at least two layers. Otherwise from a fixed point of the chain onward it would take at least n−O(1) edges to pass layer n, giving the opposite bound. Call these edges **long**.

We can also exclude, at sufficiently high rank, any supply path from e to its l-fold shift of length at least l, for l = 1 or 2. Shift the path by l repeatedly. The new starting rank increases by at least the path length and all later ranks on the path are at least that high. Thus the shifting can continue indefinitely. The endpoints alone give the same asymptotic lower bound. In particular we exclude

    e →ₛ e′,        e →ₛ a →ₛ e′,        e →ₛ a →ₛ e″.                    (1)

For the syntax argument use the trace after c complete developments. Keep naming events and measuring ranks from the original trace. Work far enough out on the chain that the events, their successors by supply and the first several shifts under discussion all survive, say starting at rank ≥ 10c+10. The intermediate events of the reduced trace need not be that high. But **each** still has a shift in the original trace. Thus there is at most one intervening event between e and e′. Indeed an event after e in the same layer would have an image after e′, leaving no room before e′ in its layer. Likewise a remaining event earlier than e has its image earlier than e′ if both start in the same layer.

A chain event cannot have turned into a literal identity. With one argument such a contraction supplies no later binder, since its tokens are confined to the root of the entire next state, ultimately discarded at a display. With two or more arguments, either a trailing argument is left as the untouched payload and no chain can continue to a later layer, or exactly one more step consumes the second argument. In the latter case the original first binder already returned a lambda in one step, so its body was a lambda or its own variable. Only the variable could give identity after preprocessing, excluded on the original chain. These arguments also show that chain events have at most two arguments.

## 3. The operand that contains a newer token

Consider a long edge p →ₛ e on the chain. The **strict interior** of the binder at e carries no token of p′. Forwarding the same closed operand could mark its root again. A mark on the binder root is discarded at e. To check this, across a display the p-token must travel on the inserted operand of p. A result root can only be consumed with the old trailing arguments in that same layer, or be lost. A copied operand is closed apart from f and its interior cannot change by substitution from outside. If the computation enters that operand with an external argument pending, it runs independently until exposing the binder which takes the first such argument. The token persists at the root through these internal steps. Entering with no pending argument would lose the token at the display. Hence the binder carrying the token comes from the operand, using at most some internal steps in the layer of e. The intervening p′ is too late to occur inside the operand and too early for these steps. A p′-mark on the operand's root can only survive at the binder's root.

We use the same argument below whenever p′ precedes e and the binder at e is already known to be a literal copy of p's operand. The whole layer gap is then unnecessary. Since p′ →ₛ e′, some argument present at e must account for the p′-token on the binder at e′. Labels on the application spine of e cannot travel past this layer. They follow a result root until its consumption or the display.

### Two arguments at e

The second pop b must consume the remaining argument and emit the layer. There is an edge e →ₛ b through the first result. Write the consecutive states as

    E V W → B W → f(E′ V′ W′).

Indeed b′ follows e′ in its layer, so e′ is first. Here E is λx y.M, by §2. Consider the insertion in M[V/x,W/y] accounting for the p′-token at the root of E′. The insertion cannot be the whole display or the whole payload. That would leave no supplier on the chain after b or from e except possibly b itself. In particular a token on the root of the entire payload cannot supply its binder. If an operand supplies the entire E′ we have e →ₛ e′ or b →ₛ e′, contradicting (1). If W supplies E′ V′ we have b →ₛ b′ through the application root.

The sole remaining case is

    V = E′ V′,       V ≃ V′,        E = λx y.R (x C(x,y)),

where R is f or y with W literally f. These alternatives follow by inspecting the operator of the display, since V is an application. In either case b cannot sustain the chain, and the same holds for every child of e. Here are the details.

* For R = f we have V z ≃ f(V C(V,z)) at a fresh z. Therefore V z can be followed through arbitrarily many unary outputs without demanding z as a function. Indeed replay the ordinary productive trace with z left free, keeping f open too. At the start of a layer the open term agrees under ≃ with f applied to a term of the form V D(z), by iteration of the equation. A demand at z would give head z with some number of arguments, even after the Ω test. This contradicts confluence since f and Ω both preserve their unary application under reduction. Thus the trace reaches the output openly and cancellation gives the required comparison at the next layer. In particular an external operand of V cannot supply another binder after it is consumed. Two or more external arguments could not produce the required unary display, by the same equation and persistence of the entire spine at f or Ω. The same reasoning applies to B, since B ≃ V.
* For R = y the actual W is f, so b cannot supply another binder. Also W′ is literally f. To see this, E′ ≃ E forces E′ to have two initial lambdas with body headed by its second variable **in this trace**. Indeed E′ returns a binder in one step, cannot be identity by ≃, and its next step produces f applied to one argument. In that body the whole display cannot come from the first variable since V′ ≃ V has a binder reduct, or from the second since W′ ≃ f. Its operator can only be f or one of the variables, and only the second has the required open head under ≃. So W′ = f. Consequently C(V,f) is literally f, forcing C to be y or f. No other V copies remain in the display. The two children b and b′ are both sterile.

In the first case, every child other than b must consume a binder reached at the root of a copy of V with an external argument, by the very same token rule. It has no child. This eliminates two arguments at the target of a long edge.

## 4. The two possible orders of the calls

Now e has one argument G. Its first use as head must be with at least one pending argument. An empty-stack entry would leave the e-token only at the root and lose it forever. There must be an entry by e′, since the p′-token is inside G. More precisely the first external pop on entry must occur no later than e′. Before it, the exterior stack is still present, so e′ with its single argument cannot be an internal contraction. If instead an untouched external operand is taken at the display, any earlier use of that copy ends there.

For clarity, in this last possibility reaching the untouched operand would require an intervening contraction inside G or reaching f directly. A direct f could never supply any binder. With the single intervening contraction, that contraction would have to use an internal argument and leave exactly one external operand as payload. Then G, applied to any external operand, always displays that operand untouched. It never supplies a binder either. Thus the chain excludes this possibility.

The first external pop g receives e's token and is strictly before e′ by (1). It is the only intervening event, so G is already a literal binder. If g has two arguments and consumes the first before e′ takes the second, g →ₛ e′, again excluded. If instead the second is left as the displayed payload, g would have to be the last step of e's layer. In this case the open body at e starts with x applied to two arguments, and G applied to the first returns f. G is then λy.f or λy.y with first argument f. The first is sterile with every argument. In the second case e supplies no other copy which can be on the nonidentity chain. Hence g also has just one argument.

Use f⁰ U = U and f¹ U = f U. Exactly one display separates e and e′. With v = 0 or 1 according as it precedes g by zero or one displays, we obtain **literal** expressions

    E = λx.fᵛ(x N(x)),           G = λy.f¹⁻ᵛ(E′ L(y)),                  (2)
    e acts on G,                 g acts on D = N(G).

Here E′ denotes the binder at e′. To verify (2), replace G by x up to its first use. If a display precedes that use, its operator is f since G is a lambda. Next, the token of p′ on E′ must come from G or through D. Through D it could only come from a copy of G inside D, since the body of E contained no such token. If D gives all of E′, g →ₛ e′. If D gives the entire application containing E′, or even the display containing it, the e-token on the relevant G copy can reach E′ only if that copy is the binder itself. Indeed there is no intervening step and G is a lambda. That gives e →ₛ e′. Thus E′ is a closed subterm of G apart from f, unchanged by substitution for y. In the case v = 0 the display operator in G could still be y with D = f. Then N is literally f since G is a binder. There is only one G copy supplied, and g, supplied with f, has no child. This gives (2) in all remaining cases.

## 5. Finite descent

Continue on the same infinite chain. Its successor from e must be g. Indeed every other child uses another copy of the **same literal** G as its binder and comes strictly after e′. The shifted parent e′ is then earlier and absent from the strict interior of that copy. Apply §§3–4 to this child, with e in the role of p. Its binder would have to be of the E form in (2), impossible for G. The two forms are disjoint because the head in the indicated application of G is a literal abstraction, never the bound variable.

The next chain event t after g must be at least two layers later than g. Between g and g′ there is room only for e′. A supply to e′ or g′ is excluded by (1). If t follows g′ in that same layer, g′ is first there, g was first before e′ and t must be e″. This gives the third excluded path in (1).

Apply §§3–4 anew to the long edge g →ₛ t. The binder at t must be **literally D**, the operand at g. Indeed a nonliteral presentation via a proper head computation in D would require an earlier pop with at least two arguments in the layer of t, leaving an external argument for t. Its shift would precede t′ with at least two arguments. But (2) for t puts a one-argument partner between t and t′. If the partner is in the layer of t there was already no room before t. Otherwise it is the first pop before t′, a contradiction.

Thus a long edge forces another long edge on this chain, with the new E equal to N(G). Iterate. Start with the finite syntax of the first E and descend into its N at each repetition, storing each G as the value of the variable just opened. A subtree yielding a new E can never be a variable in this substitution, since all the stored values are of the disjoint G form. The initial binder, the optional f application and the application headed by its fresh bound variable must all be literal in the subtree. Indeed the stored values are lambdas and cannot supply the application nodes, f or that fresh variable. Each step therefore descends strictly in the starting syntax. This contradiction proves the lower bound.

If arbitrarily late layers do not contain three events above every rank threshold, take enough complete developments to leave at most two per late layer. Otherwise arbitrarily high triples shift to arbitrarily long runs by the fixed bound c on rank loss. This proves the stated necessary condition for acceleration.

## 6. Why the chain alone does not prove the general bound

An arbitrary ray can advance arbitrarily slowly in an actual one-layer return. For m ≥ 2 take

    C = λd k.k(d d),       Y = C C,
    T = λr x₁ … xₘ.x₁ (λu.f(r r x₂ … xₘ u)),
    X = T T Y … Y                          (m copies).

One layer gives literally f X. In layer i, starting at zero, let aᵢ be the C C contraction. Its rank is ⌊i/m⌋ and aᵢ supplies aᵢ₊ₘ. Indeed the new d d is passed as a whole through the continuation and the queue. All marks from this transport stay on the application root until the call is entered. On its operator the surviving marks are precisely the earlier d insertions in this residue class. All aᵢ have the same unlabelled record and the literal return shifts them by one. The T T events, however, supply one another every layer.

A second family checks whether swapping or copying whole applications can remove the other chain. Let s ≥ 2, put Y₀ = r r, Yᵢ = vᵢ for 1 ≤ i < s, and take any map π of these s indices. Set

    D = λr v₁ … vₛ₋₁.f(Y_{π(0)} … Y_{π(s−1)}),     U = D D,
    X = U … U                                      (s copies).

In each layer the first event has index 0 and the remaining pops have indices 1 through s−1. Write j = π(0). If j = 0 the first events supply one another. Otherwise pop j supplies the whole leading U in the next layer. Its mark on the application reaches pop 1 after D D contracts. Each successive result supplies the next pop. Thus pop j of layer i has rank at least i+j, and the last pop has rank at least i+s−1. Since the return is literal, d(X,fⁿ X) ≥ n+s−1 for n > 0 on this spelling.

Even a fixed syntactic upper bound of two head steps per layer does not give the **hypothesis** X =β f X. For D = λr.fᵐ(r r), the only reducts of D D are fʲᵐ(D D) for j ≥ 0. The price of m layers is one and the two residues 0 and 1 never join.

The [experiment](../experiments/open-acceleration/trace.py) checks these controls and other literal returns. Its finite results do not enter the proofs. The unrestricted problem about speed is open. With three events per layer there can be two between shifted binders. A partner can then do work to reconstruct another binder, beyond the cases of §4. The next test is whether a chain can be selected whose intervening reconstructions always decrease a well-founded measure, allowing more than one intermediate step. A lower bound at the free variable would limit this method of forcing rate zero. It would not transfer that bound to arbitrary closed substitutions or settle the count.
