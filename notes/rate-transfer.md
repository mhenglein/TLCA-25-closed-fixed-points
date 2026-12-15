# Transferring a rate through an unused argument

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744373723) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744505661) · [Profiles](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744663428) · [Checks](../reviews/rate-transfer.md)

Use β alone on finite untyped λ-terms. For a fixed point X of C, let d(X,Cⁿ X) be the least number of parallel rounds from X to a common reduct, allowing arbitrary reduction from Cⁿ X. Its rate ρ_C(X) is the infimum of d(X,Cⁿ X)/n over n ≥ 1. By subadditivity this is also the limit. The [rate rules](binary-spellings.md#1-rate-on-a-periodic-class) give invariance under changing representatives, including a change of the operator by open equality at a fresh variable. A **zero** has no abstraction reduct.

**Result.** Take any nonempty finite set of rational numbers ≥ 1. Assign a number r(t) from this set to each closed β-class t. The following are equivalent.

* Every lower cut r(t) < u at rational u is computably enumerable (c.e.) on closed syntax.
* One closed term Y with parameter t gives ordinary fixed-point combinators Y t with rate **exactly r(t)** at a free operator f. The same terms have rate r(t) at every closed zero and at B = λx s.s x. They can be taken to have two head steps per successive f-layer, independently of the parameter.

This includes arbitrary nonnormal labels and divergent computations. A separate version gives the same rates at any chosen closed F with an open left inverse, except the identity. Thus every such F has fixed points of all rational rates ≥ 1. Even a pair of rates chosen in advance can be achieved by two fixed classes that every partial computable β-invariant classifier total on fixed inputs must label alike.

For arbitrary F there is one class V_F of rate at most one such that either F has a nonconstant closed family of fixed points or **all** these profiles, after an extra encoding preserving the rates at f, specialize entirely to V_F. This quantifies a limitation of separating the solutions by changing the fixed-point combinator. It gives no bound of one on any other class. Sections 6–7 distinguish this limitation from genuine exhaustion. The unrestricted [count question](../research/problem.md) remains open.

## 1. A state with a directed comparison cost

Use I = λx.x, writing z Iⁿ for n successive applications to I. Use tuples [u₁,…,uₖ] = λs.s u₁ … uₖ. Fix a closed C and any closed X with C X = X. Symbols defined with an argument denote templates for direct insertion, with fresh binders throughout.

    S = λc x z.[c,c x,z I]                R(q) = q S
    D = λd q.d d (q S)                     J(q) = D D q
    A = λz.J([C,X,z])                      g(a) = λz.a (z I).

Two head steps take J(q) to J(R(q)). The transition sends [C,x,z] to [C,C x,z I]. Hence g(A) = A by one advance, using C X = X. But **in the direction from the advanced spelling back to A**, for all n,k ≥ 0,

    n ρ_C(X) ≤ d(gⁿ⁺ᵏ(A), gᵏ(A)),        d(gⁿ(A), A) ≤ d(X,Cⁿ X) + 1.      (1)

For the upper bound choose X ⇒ᵇ X′ ←* Cⁿ X at the minimum b, with ⇒ᵇ denoting b parallel rounds. Change X to X′ once inside A. Contracting all the initially present applications of the successive z binders in one parallel round then gives λz.J([C,X′,z Iⁿ]). The target reaches this term by n advances, exposing the tuple and following the chosen reduction. No update has to be reversed by reduction.

For the lower bound use [budgeted head factorization](../formal/FrontierResearch/Directed/Budget.lean#L88). A path of b parallel rounds factors to its **actual endpoint** as a weak-head prefix followed by b rounds restricted to the binder body and spine arguments. Thus the final argument of a head application stop still has b rounds as an upper bound, and similarly under an exposed binder. On the uncharged side use [ordinary factorization](../formal/FrontierResearch/WeakHead.lean#L284). We can also [advance the charged source](../formal/FrontierResearch/Directed/Budget.lean#L64) freely, possibly changing the endpoint.

Open both binders. Advance the charged body to J on the tuple with last field z Iⁿ⁺ᵏ. All J head stops have a last argument reaching a tuple. On the other side each head stop before reaching J has last argument z Iˡ for some l ≥ 1. Its variable head prevents agreement with a term reaching a binder. Hence on both sides the stops are in J. Their last arguments are

    Rⁱ([C,X,z Iⁿ⁺ᵏ]),        Rʲ([C,X,z Iᵏ])

for some i,j ≥ 0. They compare within the original budget.

Advance the left argument to its first abstraction. The right must expose a binder too. By induction the deterministic head run at index i reaches **literally** [C,Cⁱ X,z Iⁿ⁺ᵏ⁺ⁱ] and likewise on the right. Indeed every earlier tuple used for a transition is consumed by S without reducing its fields. The final tuple has a bound head, so each component compares within the same budget. This avoids paying for i successive transitions on the charged path. Rigid last fields force j = i+n. We have obtained a comparison of Cⁱ X to Cⁱ⁺ⁿ X. Its cost is at least n ρ_C(X) since Cⁱ X itself is a β-equivalent fixed representative. This proves (1), including unbounded i,k.

## 2. Exact rate with two head steps per layer

For a free operator f use

    E_f = λd a.f (d d g(a)),               U_f(a) = E_f E_f a.

The argument is passed around without inspection. Two head steps take U_f(a) to f(U_f(g(a))). Thus λf.U_f(A) is a fixed-point combinator, meaning the equation holds with f free. Use a closed zero Z in place of f as well. For B use the β-equivalent half E_B = λd a s.s (d d g(a)) and the literal B layer B(w) = λs.s w. For each of these operators W,

    ρ_W(U_W(A)) = max(1, ρ_C(X)).                                        (2)

**Upper bound.** Write b = d(X,Cⁿ X). Starting in E_W E_W expand its self-application n times inside the pending a binders, without supplying the arguments yet. One parallel round per expansion suffices. At the same time, in the disjoint argument A, compare X to Cⁿ X as in §1. After max(n,b) rounds, supply all n pending a arguments in one parallel round. This gives n W layers and U_W(gⁿ(A′)), where A′ uses X′. Flatten the g's in one further round. The uncharged Wⁿ(U_W(A)) can reach this endpoint as in §1. The same upper bound works for **any** closed W with the original half.

**Lower bound from the state.** Compare to Wⁿ(U_W(A)) at cost b′. A pending call has its state as last argument. This holds both initially and just after the self-application. At a pending stop the operator reaches an abstraction. For f and a closed zero, the exposed layer has an operator with no abstraction reduct. For the inlined B the layer itself is a binder. Thus a pending stop with its restricted suffix cannot meet an exposed layer. At a common exposed layer peel it, keeping b′ on the left by factorization. At B, strip the binder and the rigid head under it. At f or a zero strip the final operand, since no reduction can consume it.

After peeling n such layers the second side also starts with a call. Continue peeling as long as both expose. This must stop at a pending pair since each descent enters a proper subterm of the endpoint. For some k the last arguments now compare gⁿ⁺ᵏ(A) to gᵏ(A) within b′. Apply (1). This proof allows arbitrary reductions of the state in both paths.

**Lower bound of one.** A complete development contracts every initially present redex, inside first. After b′ such developments the result must be reachable from the uncharged term by the [parallel triangle property](replication-rate.md#4-comparison-costs). For b′ ≥ 1 this developed term has b′−1 exposed layers and then an application with a binder as operator. Indeed the first round develops the self-application, leaving its a binder pending. Every next round supplies that binder and develops the new self-application under it. No other change affects this description. The g template on a variable is normal, the inert outer operators stay inert, and in the B case the displayed variable head stays rigid. For a closed zero the copies in the half and in exposed operators may develop too. Thus b′ ≥ n, also when b′ = 0 by the initial pending shape. Together these bounds give (2).

An open fixed-point combinator can therefore have arbitrarily large rate while needing just two successive head steps at each new layer. The cost of **reaching** n successive f heads with unspecified remainder is at most n+1 by the upper construction without the X comparison. The extra cost is for comparing the remainder with the original term.

## 3. Several rates and rational factors

Use finitely many inputs Cᵢ,Xᵢ as in §1. Fix a common denominator m ≥ 1 and integers pᵢ ≥ 0. In the one tuple store each Cᵢ and m copies of Xᵢ, followed at the very end by one common z. The new S keeps the cᵢ, maps each block of m fields by

    (x₁,…,xₘ) ↦ (x₂,…,xₘ,cᵢᵖⁱ x₁),

and maps z to z I. Write these expressions directly under the tuple binder, so this S is normal. This includes m = 1 and pᵢ = 0. Keep D,J,g and the outer recursion as before. With the resulting A,

    ρ_W(U_W(A)) = max({1} ∪ {(pᵢ/m) ρ_Cᵢ(Xᵢ) : all i}).                 (3)

Indeed each initial field stays in its class, proving g(A) = A. Take n a multiple of m. At two exposing indices j,j+n every corresponding field of block i has gained exactly npᵢ/m applications of Cᵢ. Start at any j, since m transitions rotate once and apply the indicated power exactly once per field. The head computation still produces the literal iterates without reducing the fields. Thus the state lower bound holds separately for each i. For the upper bound use the maximum of the costs of the separate comparisons Xᵢ to Cᵢ^(npᵢ/m) Xᵢ. They take place in disjoint occurrences. The limit along multiples suffices by existence of the full limit. No rate for a proper period was used in place of a fixed rate.

## 4. Realizing a finite-valued function

The necessity of the c.e. condition follows by searching for a positive n and a join costing less than nu on the left. Use ordinary finite syntax with f free. We prove sufficiency.

**Switch for one predicate.** Use the [fixed key](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/146#issuecomment-7716259361) κ. For any c.e. β-saturated set P there is a closed e with e t = κ exactly on P. Recall the construction. First [represent the predicate by equality](joint-images.md#2-one-exceptional-equivalence-class) of two terms at t. Apply a single classifier identifying all pairs whose two projections agree and leaving other classes separate. Use its value at the pair of identities as κ.

There are a closed C, a computable positive integer p and one closed map x into the C-fixed classes with

    ρ_C(x(t)) = 0 if t = κ,             ρ_C(x(t)) = p otherwise.            (4)

Here we use the [extra end in Binary spellings §6](binary-spellings.md#6-including-a-in-an-injection). Take its parameter m = 1. In that extra branch **only** replace the last I in P′ by κ, using κ literally, even when divergent. The inserted end now belongs to the class x(κ) of the delayed family at p = p₀. For clarity, the steps of the earlier argument affected by the change are as follows.

* Computing the normal code for the action just processes syntax. Once the template contains κ, the cost bound c′ for this calculation is still computable before choosing the threshold and p. The last tag is kept untouched by the constructor computation. Supplying the observation letter still gives the letter applied to the same continuation with its original tag. Hence this end is still fixed and is in the common class of rate zero.
* In the minimum argument for t ≠ κ, the earlier [tag test](binary-spellings.md#5-distinct-phases-and-labels) now compares reducts of t and κ before consuming the right tag. They cannot agree by confluence. Afterwards the same binder and variable alternatives apply. The restart charge is still bounded by c′, since the tag is never evaluated by the prefix. Thus the [proof of the exact rate](binary-spellings.md#4-a-family-with-a-prescribed-period-and-rate) applies off κ. We do not use any assumption that Ω applied to an arbitrary term avoids this new key.

**Construction.** List the desired numbers r₁ < … < rₗ. For channel i in §3 use C and Xᵢ = x(eᵢ t), where eᵢ tests r(t) < rᵢ. Choose m so all pᵢ = m rᵢ / p are integers. By (4) the contribution of channel i in (3) is rᵢ precisely when r(t) ≥ rᵢ and zero otherwise. In particular the least rate is always active. The maximum is r(t). The closed term is obtained by abstracting t and f in U_f(A). None of the tests imposes a head demand on t. We count steps from the displayed U after supplying the parameters.

**Example.** A family taking rates 1 and 5 can assign 1 precisely to the β-class of I. It cannot be decided on these generated points which rate holds. Indeed an algorithm on their union deciding the rate would distinguish closed labels by a total computable invariant. This is impossible by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). The same argument shows that any two such outputs with different rates give distinct classes inseparable by every promised classifier. It applies even when the promise is just the image of the closed family.

## 5. A version for an open left inverse

Suppose closed F,H satisfy H(F z) = z with z free and F z ≠ z. Then F z has an abstraction reduct. Otherwise mark the zero F z on a reduction of H(F z) to z. It cannot supply a binder, and the final z has to come from the mark. Thus F z itself reduces to z, excluded.

Use the A from §3. Choose a closed normal Q with Q I →* F, by guarding every application as in [Return phases](return-phases.md#2-arbitrary-labels-and-codes). Use fresh binders and

    L = λd q u v k b.q I (k b)
    K = λd a.d L Q (d d) g(a)
    T(a) = K K a,               F′ = Q I.

K is normal. T(a) goes by head steps to K L Q (K K) g(a), then to F′(T(g(a))). Thus T(A) is fixed by F. With f free one can perform the same construction using Q = λj.f. For a given closed F the code must be chosen before making the normal half.

We claim ρ_F(T(A)) is exactly the right side of (3). The upper bound works as in §2. Expand n nested K K redexes under the pending a binders in n rounds. Then in every layer reduce K L Q k b to F′(k b) in parallel at one fixed open cost. Supply all a arguments and flatten g as before. The original Xᵢ comparisons can run alongside the expansions.

For the lower bound let

    T(A) ⇒ᵇ M ⇐ᵈ F′ⁿ(T(A))

be any comparison, with d arbitrary. Use N > max(b,n+d) and put Hᴺ around it. In the deterministic head runs on the two sides there are calls

    K K gᴺ(A),                  K K gᴺ⁻ⁿ(A)                               (5)

with no more pending arguments. To see this, the calculation of Hᴺ(F′ᴺ z) ends at bare z by head factorization. Replay it using the head computation of T on each demand of a missing layer. At depth N replace z by the indicated call. This is the same substitution on every surviving use at that depth. No earlier demanded expansion evaluates a state.

Use the [rank and projection rules](open-speed.md#2-transporting-a-supply-of-an-argument) on the activation contracting K K in (5). Its rank is N on the left and N−n on the right. Start labels at zero. On contracting K K the new child d d receives two whole copies of K raised at their roots by one above the old rank. The binding occurrences in the normal half had initial label zero. Subsequent steps move the child application whole until its activation, so only the root of the application can be relabelled at such a move. The two inner halves stay unchanged. This proves the rank calculation from the initial K K, including when copies are discarded or made en route.

Both activations therefore survive into the common trace on Hᴺ M. The projections preserve their argument records up to reduction, at cost at most b from the left. These are the **same event**. In both projected records the normal halves are still K and the only further argument is the state. The head run from any such position to the first binder has exactly the same finite length. Indeed the displayed setup is forced and F′ z exposes a binder without inspecting z. Hence the remaining lengths to the end of the deterministic trace identify the positions.

Reset all node labels of Hᴺ M to zero. If the rank of this event is now r, monotonicity and the initial label bounds give

    N − b ≤ r ≤ N − n.

In detail the inherited labels before this reset are between zero and b on the left and nonnegative on the right. The maximum and successor rules along the same trace preserve these bounds on differences. Thus b ≥ n. The last argument comparison in (5) gives the rest of the lower bound by §1 and §3. This proves (3) for T. The identity case really must be excluded, since every fixed point there has rate zero.

## 6. An encoding of the whole action

The use of c as a **field** in §1 has a second consequence. Use the literal templates there with arbitrary input terms C,X, even without any fixedness equation. Write A(C,X) and put

    P_W(C,X) = U_W(A(C,X)).

These are closed terms after abstraction of the parameters. With the original E the following hold even openly in the three arguments.

    A(C,X) = g(A(C,C X)),           P_W(C,C X) = W(P_W(C,X)).               (5)

Indeed a single state advance proves the first equation. The outer unfolding then proves the second. The construction also supplies predecessors indefinitely by iterating g on the state argument. This realizes an action, going beyond [encoding the fixedness test](marked-answers.md#1-the-hidden-stream).

At W a free variable, B or any closed zero, we have the exact equality criterion on closed inputs

    P_W(C,X) = P_W(H,Y)   iff   C = H and Cⁱ X = Cⁱ Y for some i ≥ 0.      (6)

For necessity compare at n = 0 by §2 until both sides stop pending. Both states have been advanced by the same k. In §1 the last fields after exposure force equal indices, since both counters start at k. The first two fields give (6). Conversely iterate the first equation of (5) i times. This direction applies even at other W. Thus the action of **any closed injection** on all closed classes embeds in the action of B, by a closed term carrying the operator itself. For general C one identifies just the pairs meeting at equal times within that operator.

For a C-periodic X the least period is preserved exactly. Indeed equality after d steps requires Cⁱ⁺ᵈ X = Cⁱ X. Advance to a multiple of the period of X to get Cᵈ X = X. The rate, defined along positive return times, is again max(1,ρ_C(X)). Take n through multiples of the period in §§1–2. The lower estimate uses that Cⁱ X has the same rate as X by going around the cycle, and the upper comparison only uses Cⁿ X = X. This also yields the following reflection of actual fixed inputs. If P_W(C,X) is fixed, Cⁱ X is fixed for some i. This is sufficient as well. Thus for fixed C the fixed classes in the image are in bijection with **all** its fixed classes, with no further solutions even from inputs that only become fixed later.

**Every nonidentity F of §5 is also universal in this sense.** Use the map (C,X) ↦ T(A(C,X)) with that section's fixed code. The second equation of (5) now holds with this map and F by unfolding T. For necessity in (6) start §5 with two different states and n = 0. The matched activation compares gᴺ(A(C,X)) with gᴺ(A(H,Y)). Section 1 forces equality of the indices, operators and corresponding iterates. Sufficiency follows from the first equation of (5). Thus it too embeds every closed injection and preserves the least periods. The periodic rate computation works along return times by the same argument as above, this time with the lower estimate of §5.

## 7. What finite exhaustion would force

A choice Y is a closed term such that Y G is G-fixed for every closed G. Fix any closed F. Consider the class

    V_F = P_F(λx.I,I).

It is F-fixed by (5). Its rate is at most one by the upper bound in §2, since I has comparison cost zero against all iterates of λx.I. For every choice Y the closed family

    G ↦ P_F(G,Y G)                                                        (7)

consists of F-fixed points. Every such family contains V_F by taking G = λx.I. Consequently **every promised classifier on the F-fixed inputs gives all values in (7) the same label as V_F**, simultaneously for all G and all choices. Indeed its composition on each family is a total computable β-invariant on closed terms. If any such value differs from V_F, infinitely many fixed classes follow. Otherwise every value in (7) equals V_F. In particular the latter alternative is necessary under finite exhaustion.

This applies after two encodings to **arbitrary actual fixed classes**. Start with any C-fixed X. Take Y G = P_G(C,X). This is even an open fixed-point combinator by (5). Thus if F has finitely many fixed classes then

    P_F(G,P_G(C,X)) = V_F                                                 (8)

for every closed G, C and C-fixed X. In particular the closed map x ↦ P_F(F,x) commutes with F on all inputs, and on the entire fixed set its **square** is the constant V_F. No such conclusion for the first application was needed.

**A return test.** Put G = B and use outer operator B as well. By (6), X ↦ P_B(B,P_B(C,X)) injects the fixed set of any C into the B-fixed classes. Even knowing C, a partial computable β-invariant return map defined on **all** B-fixed inputs and taking values in a finite fixed set must be constant up to β on these encodings. Compose with search against the finite exhaustive list and use (7) at B. On the promise restricted to the encoded image alone, a computable inverse up to β always exists by positive search through syntax, fixedness and conversion proofs. Thus this extension to all B-fixed inputs is a material extra assumption. In particular no closed map taking all B-fixed inputs to a finite fixed set can give two answers on these encodings.

**Arbitrary rate loss at the same value.** For the profile family Y t from §4 use the new ordinary fixed-point combinator with body P_f(B,Y t B) at free f. It still has rate r(t) there by (2), since r(t) ≥ 1. At a finite-count F all its values are the one V_F by (7), for every profile and every t. The difference between the open and specialized rates can be arbitrarily large over these families. More generally take any partial computable β-invariant classifier with finite range on the entire fixed set of a closed operator, and assign distinct rational rates ≥ 1 to its labels. For thresholds above the maximum use the entire closed domain. For every other lower cut use the c.e. set of inputs with a fixedness proof and an accepting computation below the threshold. This set is β-saturated by the promise. Assign the maximum available rate off the promise. The construction realizes the classifier on the promise as actual rates at B or f. In particular, under finite exhaustion one can represent **every** division of the original classes by such rates, and the subsequent specialization just described still identifies them all.

**Falsifier for a stronger transfer.** The [operator of Binary spellings](binary-spellings.md) identifies all choices at it. Every bare call of [Return phases](return-phases.md#2-arbitrary-labels-and-codes) there has rate at most one, even with a nonnormal label. Indeed its first contraction creates the successor, and the rest of the fixed template reduces to the action on that successor at one fixed open cost. Expand the successors n times and finish the templates in parallel. Thus they all lie in the single low class of that example. The same example identifies every binary call with arbitrary fixed exits and all operator spellings. Yet it has fixed points of distinct arbitrarily large rates. Therefore the two axes and the opposite edits alone cannot transfer a rate bound to all fixed points. It also satisfies (8) since for C-fixed X the left side as a function of F is a choice.

This leaves a specific question. Can an exhaustive list of two or more distinct classes give a partial computable β-invariant map on **all** B-fixed inputs returning original fixed points and separating any two twice-encoded classes? A positive answer would rule out such lists. The inverse on the image and the computable representation of the proposed labels by rates do not provide the extension. We have no general proof that different rates among the actual fixed classes imply an infinite count.
