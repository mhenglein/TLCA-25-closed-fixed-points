# A variable used as an operator or passed as an argument

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7844277909) · [Cancellation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7844373194) · [Moving arguments](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7844503919) · [Arity test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7844592143) · [Checks](../reviews/paired-specialization.md)

Consider closed operators with the following equation at **free** y and a tuple of k ≥ 1 distinct free variables a.

    H y a = B(a, y(T₁ a), …, y(T_d a)),                    d ≥ 1.          (1)

Here H itself is the abstraction in a of the right side, up to β at free y. Each Tᵢ gives k arguments. B is an arbitrary closed program of k+d arguments, including nonnormal programs. Tuple notation in (1) means separate applications. The extra abstraction requirement prevents any use of η.

Iterate the updates in any order starting at a. Call the tuple at word w the state s_w. Here s_ε=a and s_{wi}=Tᵢ s_w. Keep a free throughout. Prescribe nonnegative integers qⱼ. An occurrence of aⱼ is **short** if it has fewer than qⱼ arguments. Count applications upwards for as long as the occurrence or the application just reached is the immediate operator. A binder or an operand edge ends the count.

**Arity test.** Suppose that at every word w, including the empty word,

1. the state components have normal forms and at least one of those forms has a short occurrence, and
2. B(s_w,x₁,…,x_d), on fresh variables for the children, has a reduct with no short occurrences.

Then H has either **one or countably infinitely many** closed fixed classes. More precisely, either a positive power of H is constant on a free input, or a closed term injects the entire closed β quotient into its fixed classes.

There are two stronger tests. Condition 2 can be replaced by the existence of **one** fixed solution Y such that cofinally in Y a there is a bound on the length of any run of consecutive arguments with short occurrences (§2). The total number of short occurrences can be unbounded. Also we can specialize to formal inverse symbols after a collision, without requiring λ-terms implementing the inverses (§6). Only the tests use parameters. All the injections are ordinary closed terms and their inequivalence is in **pure β**.

This excludes a proposed protection by two free heads. If the list controller and the update pass the arity test, separating the intended two fixed points cannot give a finite count. The general [problem](../research/problem.md) remains open. Already changing the argument to a fixed identity in (1) can preserve exactly the fixed count of an arbitrary given operator (§7).

## 1. Trees and examples

Write C_{w,L}(x) for the expression obtained from the node at w by applying the B operations down to level L ≥ |w|, with distinct variables x_v at the leaves of length L. Thus

    C_{w,L}(x) = x_w                                                    if |w| = L
               = B(s_w, C_{w1,L}(x), …, C_{wd,L}(x))                  otherwise.

Use C_{N,L} for the vector of these operations at level N, and R_L for C_{ε,L}. Even if states coincide, index the variables by **words**. Two copies made by B of the same child get the same expression. A fixed Y obeys these equations with Y s_w at w. Also Hᴸ z applied to a equals R_L with z s_v substituted at level L. For L > 0 the abstraction is recovered by β using (1). Hence erasure of all leaf variables implies a constant open power. Such a power implies just one fixed class by the fixed equations and existence by self-application. The converse about erasure need not be assumed.

For example take two parameters u,v and

    H y u v = J_{u,v}(u(v(y v u))).

Allow any [normal-generator list](nested-cuts.md#1-the-list-and-the-new-terminal) at u,v in which the installed field on a fresh x uses u and v only with at least one argument each, possibly after reducing to such a presentation. This includes using the composite λz.u(v z) as the sole parameter throughout the program. Take q₁=q₂=1. Swapping the arguments preserves bare occurrences. The B test passes. The leaf cannot be erased. Each old payload stays inside its wrapper and u,v remain rigid. More explicitly, at each finite depth complete a reduct of the iterated literal fields by the cofinal waves, retaining the nested old wrappers. A reduct omitting the leaf variable would contradict this. This example always has the infinite count. We use the list reading at the specified arguments, so the normal-generator condition includes normality after installing the parameter expressions or reduction to the indicated normal templates. No bound on the number of printed pairs is required.

For a branching example use

    H y u v = λc.c (u(v(y v u))) (v(u(y u v))).

Every leaf is visible on a rigid spine at every depth. More generally if the updates just select and repeat parameters and B has a presentation with every parameter occurrence applied, take all qⱼ=1. This condition allows arbitrary duplication and erasure by the program.

## 2. A test on one observation

Write W_w for any family of terms over a satisfying

    W_w = B(s_w, W_{w1}, …, W_{wd})                                     (2)

by β. There is no uniformity demand on the family. A fixed Y gives W_w = Y s_w. Let O be any term over a applied to its argument, with arbitrary multiplicity allowed. A run of length m is a subterm

    Z U₁ … U_m

where every Uᵢ contains a short free occurrence. Intermediate operators in a longer spine are included. Here the variables a are external names at every subterm. Take m ≥ 1.

**Observation test.** Require only condition 1 and suppose every reduct of O(W_ε) has a further reduct with no such run. Then either for some L > 0

    O(R_L(x)) = O(W_ε)                     at fresh independent x,        (3)

or H admits a closed injection as above. In particular an observation distinguishing two fixed answers at a cannot satisfy (3). The identity observation and m one greater than a uniform bound on runs give the second test stated at the start.

First note that having no short occurrences persists under reduction. Under a binder give the new name quota zero and count anew in the body. At an application the operator gets one more pending argument and its operand gets zero. In a root contraction an inserted term satisfying the quotas at zero still does so at any number of arguments. All old heads in the body retain at least their previous supplies. This gives the assertion by parallel substitution, also under binders. We do **not** claim that absence of a long run persists.

To recover the arity test from the observation test, put

    eⱼ = λb₁ … b_{qⱼ}.aⱼ b₁ … b_{qⱼ},

using aⱼ for quota zero. Under condition 2, substituting e for a in B(s_w,x) leaves it equal by β. Reduce to the indicated presentation first and supply each displayed abstract its first qⱼ operands. Nested occurrences can be handled inside out. This is an actual reduction for each site. It would be false for a bare positive-quota parameter. Take any closed fixed Y and set W_w = Y(s_w[e/a]). This satisfies (2) by the substitution just proved. The root Y e has no short occurrences, and neither does any reduct. Use the identity observation with m=1. The argument allows arbitrary changing states, without inferring equality of aⱼ and eⱼ.

## 3. A call that waits for its final argument

Here is the closed family used in the observation test. Let r=2m−1, and write b* for a k-vector b with each coordinate repeated r times **consecutively**. For a kr-vector p write p° for the k entries taken first in each group. Let B′(p,x)=B(p°,x) and T′ᵢⱼ(p)=(Tᵢ p°)ⱼ. These are closed programs taking the indicated separate arguments.

Use I=λx.x and E=λz.I. Choose closed normal Q and Qᵢⱼ which on supplying I reduce to B′ and T′ᵢⱼ respectively. For example guard every application s t recursively by j ŝ t̂ and abstract j. With a variable w set

    Vᵢⱼ(w,p) = w E Qᵢⱼ I p
    Mᵢ(w,t,p) = (w I) t (Vᵢ₁(w,p), …, Vᵢₖ(w,p))* w
    D = λt p w.w E Q I p (M₁(w,t,p)) … (M_d(w,t,p))
    U = λz.z D
    X_t(b) = (U I) t b* U,                     Y_t = λa.X_t(a).

The p binder abbreviates kr binders. D and U are normal. U E reduces to I and U I to D. After all supplies the application has the indicated B operation with d recursive calls. In each new call the arguments can be reduced to the Tᵢ components, repeated as specified. Hence Y_t is fixed for every closed t, by pure β even at free a. The family is given by one closed abstraction over t.

Call the whole saturated expression X_t(s_w) a packet at w. Track it also while opening. The possible pending heads and the **required number of operands**, counting everything on their application spine, are

| Head | Operands |
| --- | --- |
| U in U I, or I in I D | kr + 3 |
| D before supplying t | kr + 2 |
| the residual binder after t and j of the parameter supplies, 0 ≤ j ≤ kr | kr + 1 − j |

Independent reductions of t and of all the actual state copies are allowed. Any of the copies can differ in syntax. They still represent their specified arguments. A pending packet never exposes a binder as its root. There are just the steps in the table until the final w supply, aside from work in tags and states. Indeed every operation under the last binder has that variable as its head, with the closed codes and other fixed arguments normal. After the final supply, mark all d new packets at wi, leaving the surrounding decoder unmarked. Each child already has the form in the first row. Its supplied state arguments equal the required ones by the equations for V, also when separate copies of an earlier component were reduced differently. At an exterior contraction carry or erase whole packets, marking every surviving copy with its original address. All free variables in a marked term are external.

At any pending packet, choose a coordinate whose normal form at this address has a short occurrence. Every actual copy of that coordinate has a short occurrence, since a term with none could not have this normal form. Before the coordinate's supply, its r arguments are consecutive. During supply they split into at most two runs. The consumed ones sit in order in w E Q I p under the pending binders, with any still pending p variables left intact. The others are consecutive on the outside. One run therefore has length at least m. These arguments are still operands. In particular every packet contains an external name and has a β-redex.

**Two readings of a common endpoint.** Suppose Y_t=Y_u for two β-distinct closed tags. Apply at free a and take a common reduct. Track the packets in both paths. Opposite packets cannot coincide. The table identifies the stop. Its first two one-binder heads U and I are distinguished by their bodies and by the indicated supplies. The last one-binder head has at least 3+kr+d operands on its bound head, whereas U has one and I none. At each stop the tag can be read at the same position. After its supply use the first child's tag under w, which exists because d ≥ 1. Coincidence would join the tags.

No proper spine prefix of a packet can be another packet. For a given head the required arity in the table is unique, including the residual binders. A proper subterm of a prefix head lies under binders or inside a fixed closed template. Apart from the tag and the actual supplied states, the new applications under w have neutral heads and the closed codes are normal. A packet cannot lie in a closed tag, since it contains an external name. Thus the only possible nesting of opposite packets is in an actual state copy, including a copy still on the outer spine.

Across both readings normalize all maximal such state copies, or simply all maximal actual state copies of the pending packets. They are disjoint and normalizable. A packet containing a normalized operand is still pending, with that copy updated. Packets inside a normalized operand have no surviving descendants there since every packet has a redex. The steps are internal to the operand. They cannot open any packet outside it. Consequently we have a common endpoint with **disjoint marks from both readings**. This is the only use of normalization besides recognizing the short occurrences.

**Divergent states.** In fact condition 1 in both tests can be replaced by two requirements.

* At every word, at least one state component has a short occurrence in every reduct.
* For some fixed m₀, every reduct of every state component has a further reduct avoiding runs of length m₀.

Use m at least m₀ as well as satisfying the output requirement in §2. Instead of normalizing the maximal actual state copies, advance each to such a run-avoiding reduct. No mark survives inside it by the run bound already proved. The packet outside still has a short occurrence in each copy of the designated component. This works even for copies only β-convertible to the specified component. Join each copy to that component, then use cofinal avoidance. A reduct already free of short occurrences would retain their absence through a join, contradicting the first requirement. No later step needs normality. This permits, for example, the update a ↦ Ω a with Ω=(λx.x x)(λx.x x) at quota 1. Every state contains bare a except that the initial a is itself that variable. Only length-one argument runs with a short occurrence are possible. The two requirements also permit arbitrary extra coordinates free of the positive-quota names, with no hypothesis on their reductions.

## 4. Replacing whole packets

On any finite path from an indicated packet or from a term containing indicated packets, choose L greater than every address length encountered, including addresses subsequently erased. Read each pending packet at w as C_{w,L}(x), ignoring its internal reductions and its stage in the table. The new readings of the two ends are equal by β. At the last supply the exterior begins U E Q I applied to the actual p and the d child packets. It decodes to the required B at s_w, giving exactly the tree recursion. At every exterior step substitution respects these readings because no local variable occurs free inside a mark. In particular the interpretation works if a packet is copied under a binder.

Apply this at the disjoint join with a common level N. Read the left marks with variables x and the right marks with separate variables y at level N, getting P(x,y). Let A_w be X_t(s_w) or equivalently X_u(s_w). Equality at each word follows from the original **open** equality by substitution. Denote the vector at level j by A_j. Restoring either set of marks by the equations for these solutions gives

    P(x,A_N) = R_N(x),                     P(A_N,y) = R_N(y).            (4)

This includes the case of repeated states. A restoration at an address agrees with that actual partial packet, since it can complete its pending supplies.

With W_N the level-N vector from (2), the terms O(P(W_N,A_N)) and O(P(A_N,W_N)) both equal O(W_ε). Use actual call representatives for the inserted A_N. Join each term to O(W_ε) and continue to a reduct avoiding the runs of §2. No descendants of the inserted packets can remain by §3. Index the inserts by their own addresses and follow them only, leaving other subterms alone. Take L>N greater than every address length reached on both finite paths. The replacement rule gives

    O(P(W_N,C_{N,L}(y))) = O(W_ε) = O(P(C_{N,L}(x),W_N)).

Put Q(x,y)=O(P(C_{N,L}(x),C_{N,L}(y))). Since C_{N,L}(W_L)=W_N, we have Q(x,W_L)=O(W_ε)=Q(W_L,y). By open perpendicularity Q itself equals O(W_ε) on independent variables. For the ordinary β proof, lift the two reductions by masking subterms headed by a variable from the supplied vector. Join the open reducts and push both masks forward. An outermost mask would expose its distinguished variable on the other side, where it must be absent. The argument is recalled for the more general rules in §6. Now put y=A_L. Use C_{N,L}(A_L)=A_N and (4). This proves (3).

Thus if (3) never holds, the closed map t ↦ Y_t is injective on all closed β-classes. There is no effectivity assumption on finding the family W. The proof needs still less. At the level N obtained in a putative collision, one can use any single vector W_N which has a preimage under every C_{N,L}, L>N, and whose observed output O(R_N(W_N)) has the avoidance property. Choose its level-L preimage after L is known. No compatibility among those preimages is needed. The avoidance must hold for a common W_N before choosing the two paths.

## 5. Why a bounded run is different from losing a name

Take an arbitrary closed G and Church pairs ⟨x,y⟩=λc.c x y. Put K₂=λx y.y and consider

    H y a = ⟨a, G((y a) K₂)⟩.

The argument is unchanged. Every fixed solution has the bare a in the first component. For a closed fixed X of G, use W_w=⟨a,X⟩ at every node. Every reduct of this root has just one free occurrence of a. Use m=2 and q=1. If G has no constant power at a free input, neither does the first-coordinate-pair tree erase its leaf. Indeed its second projection at level L is Gᴸ(x K₂), and substituting x=⟨I,z⟩ tests a fresh z. Hence H has the full injection. Conversely a constant open power of G gives a constant open power of H by this same computation. This example does not require deciding whether G has two fixed points.

More generally the run argument only requires that some state component at each address be recognized on **any reduct** of that component, with placements inside operands not changing the recognition. For example, take as the test on a Uᵢ that its normal form be one of the short-containing component normal forms from condition 1. One may require the **same** such form for all m arguments in a run. The r copies are of one coordinate, and they all have this normal form. Keep condition 1 to prevent packets inside closed tags. This version can allow arbitrarily many short occurrences elsewhere.

## 6. Formal two-sided cancellation

A different application of the proof allows a monoid M, with identity 1. Add bare constants [g] for g in M and just the following rules, in addition to β in all contexts.

    [g] ([h] X) → [gh] X,                    [1] X → X.

There is no rule on a bare constant. These are auxiliary symbols, never used in the operator H, the function t ↦ Y_t or the input tags. A term without these symbols is called pure. Ordinary free variables are allowed.

Start at any tuple of terms in this calculus, with only external names free. Require that all reachable states normalize and each tuple has at least one component retaining a symbol in normal form. Use an observation and W as in §2 in this calculus, requiring O(W_ε) to have a **pure reduct**. If no full level gives (3) in this calculus, H has a closed injection in pure β.

Indeed suppose two tags collide in pure β. **Only now** specialize the open equality to the initial tuple. The auxiliary rules are confluent together with β. Alone they decrease the number of symbols. The only overlaps are three successive actions and the identity cases, joined by associativity and the unit equations. The rules commute with β by replaying the inner step in retained copies, since each nonvariable part of an action rule has a constant head and each operand variable is unrestricted. This gives commuting closures and confluence of the union. In particular equality of pure tags here implies pure β equality by joining them. A pure reduct can never acquire a symbol.

Use the same packets with r=1. Every pending packet has a symbol since every actual copy of the pertinent state component does. Neither a bare constant nor a one-operand action can be a pending packet. Thus action steps cannot cut across a packet boundary, even when they consume two adjacent actions. All conclusions in §§3–4 through (4) follow, using auxiliary equality on specialized terms. Join the two restored expressions to the pure reduct. Every marked packet must disappear. It remains to check perpendicularity.

**Mask check.** Suppose Q(x,b) and Q(b,y) both equal R where x,y are disjoint vectors of fresh names, absent from b,R. Consider a reduction of Q(x,b) to a reduct of R. Lift it to Q(x,y), suppressing work behind the supplied y. An open masked part has the form

    L_y ::= yᵢ  |  L_y U  |  [g] L_y.

The entire masked occurrence may stand for an arbitrary concrete term reached after filling its distinguished names. At an internal concrete step keep the open mask unchanged. At an exterior ordinary step replay in the open term and carry copies. If a masked operator supplies a binder, absorb its operand into the mask instead. For an action supplied by a masked operator also absorb the operand. When a composition looks inside a masked argument, absorb the enclosing action into the mask. If just its inner head came from a mask, first absorb that head's operand and then the enclosing action. These options cover the two rules, including identity removal.

Join the lifted open endpoints by confluence. Push the two masks separately over the joining paths. Reductions inside an open L_y preserve that shape. It cannot turn into a binder or a bare constant. A composition stripping its first symbol from outside, as in [g]([h] L_y), changes the open mask to [gh] L_y, covering the enclosing action on the concrete side. All other outside steps replay, duplicating or dropping masks with their substituted terms. Under a binder the names x,y stay free. The concrete endpoints still have neither vector of names. Hence every x at the common open endpoint must lie inside a y-mask, and conversely. But in an outermost mask the distinguished path to its head name contains only subterms of its own mask form. The opposite mask cannot start on that path. This rules out all masks and proves Q(x,y)=R. With no symbols this is the ordinary [two-fillings argument](../formal/FrontierResearch/Recurrence.lean#L181).

This finishes the specialized proof. When testing only a failure of (3) after interpreting every [g] by I, one may instead make this interpretation just after obtaining the two erasures in §4 and use ordinary perpendicularity.

For example take u,v to be nonidentity inverse symbols, keeping or swapping them at each update. Both u(v x) and v(u x) now give x. One can use the resulting pure B tree for the test if it admits the indicated W and preserves some input at every depth. At a stationary state, if B on fresh children becomes pure, a pure homogeneous backward tree is obtained from a fixed point of the diagonal operation. At finitely many states with pure operations use simultaneous fixed points by a finite tuple and projections. To disprove an equality erasing the leaf variables one may interpret every symbol by I and work in ordinary β. No inference from a finite count in the auxiliary calculus to a finite count in β is used.

## 7. The obstruction to lifting arbitrary operators

Take **any** closed F and put

    H y a = a(F(y I)).

The maps x ↦ λa.a x and y ↦ y I are inverse on the two fixed sets, by their equations. In this instance of (1) the parameter occurs only applied in B, but T(a)=I loses the marker at the very next step. This is a real failure of the test without the state hypothesis.

For example take F to be a normal-generator list identifying all closed arguments by printing the enumerated closed terms against I, using the [guarded implementation](nested-cuts.md#5-a-computable-test-for-the-threshold). Its range on closed terms is one class by opposite expansions, hence so is its fixed set. Yet no Fⁿ z for n > 0 at free z can erase z. Every completed wave retains the nested old input, and cofinality rules out an erasing reduct. Thus in H the expression at depth L ≥ 1 is a(Fᴸ x) at the root with its one fresh leaf. It too cannot lose x. The root parameter is applied, and even an actual fixed solution evaluated there has no short occurrences for q=1. The count is one.

This also explains a limitation of the original specialization experiment. Splitting or fusing two external heads can force infinitely many solutions whenever the controller sees them only at sufficient arity and the arguments retain them. A program that prints arbitrary terms with **bare** parameters need not respect the arity condition. And the example with I shows that adding a fresh outer receiver to an unrestricted operator can lose the entire distinction in one step. The remaining question is whether two distinct solutions force an obstruction **after** all externally supplied names have been lost. The present test alone cannot do that.
