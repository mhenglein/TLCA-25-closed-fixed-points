# A tester with protected old commands but no uniform input budget

27 December 2026. Private S26-2040/C0, scope 8117265632, base 2d6fe3160a8816a06a16f183d0a870122a509a89. Finite terms and pure beta with the notation of retained-key §1 and heights. Ordinary theorem on a specified family of installations, with the separate checks in §7. This is a new choice of tester. The previous command theorem (8117194641) applies to it.

## 1. Statement

Use I=λx.x, δ=λx.x x, Ω=δ δ and [a,b]=λh.h a b. Use the actual five/three list V(c,x)=List([c,x]), M=λi l d.d, D=λj r s t u.j δ δ Kʲ Vʲ(K,s s), and

    B=λx.x M x D I (x x),       P=B B,                 H=B M B D I,
    F_c(x)=Ω c V(c,x) P,         b(c)=R_c R_c,           R_c=λu.F_c(u u).

All applications and templates are literal, avoiding capture. The last P is shared as a spelling across **all** keys. At an approved trial the two delivered packets are [cᵢ,F_{cᵢ}^(Nᵢ+1)(xᵢ)] and [cᵢ,b(cᵢ)] with Nᵢ≥0 and xᵢ =β F_{cᵢ}(xᵢ). Other deliveries are I. The syntax producer and any admission checks are total as in heights. Key exclusions and delays can be arbitrary.

A selected source redex L N is chargeable if one closing substitution of the exterior names makes both L,N β-equal to B, counting surrounding binders among the names. A round selecting any such redex costs one. All other parallel β rounds cost zero and are called protected. Let d(x,y) be the least price on x's arm of a join with y, allowing an arbitrary other arm. It is infinite if no join exists. This is directed.

**Theorem.** There is an explicit choice of actual C021 tester K (§2) with the following property. Fix any closed key c, even K. Suppose some natural M₀ satisfies

    d(xᵢ,F_{cᵢ}(xᵢ)) ≤ M₀     for every approval with cᵢ =β c.           (1)

The solutions at c are countably infinite modulo β. Indeed there are closed solutions Zₑ for all e>M₀ that avoid every approved input and both delivered second fields at equivalent keys, and every such default. For every closed y =β Zₑ, every closed d₀ =β c and every n≥0,

    d(y,F_{d₀}^n(y)) ≥ n e,               d(Zₑ,F_c^n(Zₑ)) = n e.         (2)

Thus the different rates give distinct classes. There is also a single closed map from Church numerals into these solutions. No computability of the minimum price in (1) is assumed and no uniform bound on the number of uncharged steps is used.

In particular requiring a protected comparison to an input's own image loses off-key coverage even at actual tester keys, for this choice of tester. In this example neither an off-key tester value nor a fixed solution there can give P on a stack. Every old command admits protected weak head exposure. These claims are compatible with (2) because the growing price occurs in a different operand. Conversely, for an unrestricted installation with this tester, every off-key row requires **unbounded** least prices among the approved inputs over its key class, by the usual off-key coverage. Nothing here proves that the original schedule has a uniform bound or that an arbitrary choice of K behaves as this one does.

## 2. A passive argument of the tester

Use any tester K₀ from Nested lists §§1,2 with the equality-testing facility required by retained-key. Use an outer C021 classifier J with Stages.Data.e=λw.I, and s,d,t all I. Both entry and twice reduce to I at every index. Write J(v) as its inlined output λa.item(data,0,v), the literal result of Stages.outBody. By C021 it is injective on β classes. In particular it works for arbitrary closed arguments, with no effectiveness requirement on membership in a β-class.

The following defines finite syntax simultaneously, with the details just below. Write

    G=λk a.[a,k k (H a)],        W(a)=G G a,
    S₀=W(P),                     Sₙ₊₁=[P,Sₙ].
    K=J([U,K₀]),                 U →* S₀ by protected work.
    K(a)=J([a,K₀]).

The notation K(a) denotes a template, not application of K. If E is an equality test at K₀, use J([U,E(x,y)]) at K. It has exactly the same success predicate by injectivity and pair cancellation. In particular a tester key different from K exists, for example use the test on I and δ. Every output is a C021 classifier value up to β. As proved in the neutral-command result, none gives P on a stack. No special head access via this passive argument is possible. Its use is by comparing the retained argument between two instances of J.

**Finiteness and self-reference.** Do not insert the text of P directly into its own K. Add one total output program to the fixed program indices of heights §§2,3. On its one relevant input its answer is the literal syntax of S₀. Let U be its Raw(t₀) with the outer v wrapper absent, using the same two-binder delivery. Given *putative* program indices, the texts of U and K are built first from those indices, J and the chosen fixed K₀, without executing the programs. The five/three list generators are likewise built on the other indices. Thus D,B,P,H,G,S₀ and all trial templates can be constructed by finite syntactic operations. The extra program only emits this finite answer. The ordinary programs can then carry out their prescribed total checks, including tests against the actual K. Use ordinary simultaneous computable self-reference on these program indices, equivalently one index with a finite choice of output. There is no need to evaluate S₀, decide (1), or compute an unknown live operand. The delivery proof of heights §3 produces literal S₀ by protected steps, since both two-binder terms and I are incompatible with B, also after substitution. Hence K has a protected path to K(S₀). This is an existence argument for lambda programs, not a claim that the full installation was run.

## 3. Exact prices for the stream

Protected rounds project over arbitrary work to protected rounds. Indeed a witness at a copied or reduced occurrence composes with the intervening substitutions, and both inner reductions can be replayed after closing. The parallel substitution and diamond proof takes account of erasure and common selections. Consequently d satisfies the triangle inequality. Advancing on the left arbitrarily cannot increase it. Advancing on the right by a protected path cannot increase it either. There is no corresponding rule for arbitrary work on the right. Replaying a join in a fixed context is nonexpanding, including when there are several copies, by using parallel steps in the copies. Opening a neutral pair and comparing components is likewise nonexpanding.

The literal step P → H P costs one. Every reduct of P is a chain

    H₁ (H₂ (... (Hₗ P)))                  Hᵢ a reduct of H.

Indeed its normal halves leave just the initial redex. The head calculation makes H a zero, so none of the operators can consume its operand. Length is unique since the left operator of P is an abstraction. Each parallel step increases the length by at most one, and a protected one leaves it unchanged. Thus d(P,Hⁿ P)=n where Hⁿ denotes n nested applications, with no work in H.

Two protected supplies give W(a) →* [a,W(H a)], leaving a untouched except for copying. Both operators start with two lambdas including the binder of the resulting pair. At coordinate n counting from zero, S₀ therefore exposes Hⁿ P, whereas Sₙ exposes P. These exposures, one pair at a time, use protected work. Comparing through the first n tails and then the two first components gives the lower bound in

    d(Sₙ,S₀)=n.                                                       (3)

For the upper bound [P,W(P)] and W(P) meet at [P,W(H P)] with one charged step on the former arm. Lifting under [P,·] and composing proves the bound, including n=0. Thus the Sₙ are all β-equal. The comparison never assumes an observation of an infinite tree.

## 4. The actual lists and the common terminal

We need the following one-sided observation for comparisons of two inlined lists built with the same data. The old arguments are a L and a R under a, where L,R are closed. A price-i comparison gives either a price-at-most-i comparison of L against R or one of L against a raw argument on the right, with its unreduced input index. In the actual five/three list a raw is U or W of heights, here unrelated to the letters U,W used above. In J it is entry or twice. For J the second alternative implies L =β I.

Here is the proof for clarity. Price factorization (checked separately in the previous command result) writes a path to its **exact** endpoint as weak head steps and below-head internal rounds of price at most the initial budget. Head steps need not be charged again for this bound. Split internal rounds at the application operands and beneath lambdas. The same proof without a bound handles the other arm. At a stage the deterministic complete head blocks prepend a front token, moving the old token unchanged into the first child of the tail. A back expansion appends a child with the other token. The transitions are heights §2 with the unreduced successor, and Stages.reachRow, fill, reachG, finalG for J. The tail variable at an opened pending binder is allowed as a final tail. No head step calls a token.

Track the marked left item by simultaneous induction on proper subterms of the stage or tail endpoint. After complete blocks, an incomplete stage is either an application with operator ending in the current a L₁ argument, or has an abstraction as operator awaiting the last supply. These cases are Stages.stopped for J and the first four of five supplies for heights. Internal work keeps the application at the visible operator and the binder at the pending one. Thus comparisons with the mark still current either split directly at the two visible items, or open both waiting lambdas at the same fresh name. The latter bodies are new stages with the marked item in a tail child. With a mark already in a tail, descend into that tail. In a tail, a full child applied to a further tail cannot consume it: the child is a zero by repeating the stage block. On the right a bare name cannot match this application. A back not yet at its full split must still have an operator capable of reaching an abstraction, by the head path to the back supply. This cannot match an operator coming from a full child. After the split both sides therefore separate as a full child applied to a tail. This includes the child applied to a further tail even when head work has proceeded in that operator. Follow the smaller part containing the mark. The only fresh names opened are absent from the closed token arguments. Below the permanent head a, the restricted left rounds retain the cost bound. Each right argument is the old one or an actual raw at that iterated level. This proves the observation without an assumption about equality of positions or how long the raw terms run.

Define

    Tⱼ = Ω K(Sⱼ) V(K,P) P.

These are spellings of P. They satisfy

    d(Tⱼ,P) = j.                                                       (4)

For the upper bound P reaches T₀ by unfolding and then advancing the first K by its delivery alone. Use (3) in the fixed template from Sⱼ to Tⱼ. For the lower bound a comparison to P must take at least one step on P, since the last operator on the left remains a zero while P starts with an abstraction as operator. The first step on P yields H P. The path from H P to Ω K V(K,P) P is protected. The first operand M is not B, the M supplies use multi-binder operators or I, the supplies of D use multi-binder operators or I as argument, and removal of the identity guards can be performed with operators I. To be explicit, the last supply of D to I uses I as argument. No contraction in the restored syntax is required. Advance on the right to this word and then deliver the first K to K(S₀). Split the two Ω spines. Use the observation for J and rule out the filler by the pair head: [Sⱼ,K₀] cannot equal I. Take first components to get a comparison of Sⱼ to S₀ at no greater price, proving (4). Both directions continue to hold when a common endpoint has intervening unfinished work.

## 5. A driver and every possible switch

For e≥0 write L(a)=[P,a]. Use

    T(a) = Ω K(a) V(K,P) P,
    Aₑ = λk a.Ω c V(c,k k (Lᵉ(a))) T(a),
    Z(e,j) = Aₑ Aₑ Sⱼ,                       Zₑ = Z(e,0).

All occurrences are literal. The two supplies are protected. The first operator has two lambdas. The second has a body with Ω head instead of the bound-variable head required for B. So

    Z(e,j) →* Ω c V(c,Z(e,j+e)) Tⱼ                              (5)

with no work on the state. In particular Zₑ meets F_c(Z(e,e)) at price zero by P →* T₀ on the right. From (3) inside Aₑ Aₑ · and then F_c we get

    d(Zₑ,F_c(Zₑ)) ≤ e.                                              (6)

This already proves fixedness independently of admissions. By lifting, the upper bound for n iterates is n e.

Let the stock consist of all defaults b(d₀) at equivalent keys, and all approved inputs xᵢ with cᵢ =β c along with their positive iterates through Nᵢ+1. Every stock member x has some stock y and a d₀ with

    d(x,F_{d₀}(y)) ≤ M₀.

Indeed the input uses (1) with y=x, a positive iterate uses identity, and the default unfolds by a protected step since its half has an Ω-headed body. The stock need not be finite.

Compare Z(e,j) to F_{d₀}(x) with price i. Advance the left by (5), which is always legitimate. The last operand gives j≤i by (4). The list observation in the other operand gives one of

    d(Z(e,j+e),x) ≤ i,
    d(Z(e,j+e),y) ≤ i         for a stock y.                         (7)

In fact the pair either faces the old pair or a right raw. Advance the latter by the protected delivery in heights, ruling out I. Pair comparison forces the printed key to equal c modulo β and gives the second line. Thus we can always change to a fresh print when one is available, even one whose written key has a large intrinsic cost of its own.

Suppose Z(e,j) meets any stock x at price i. Push x as above and use (7). This gives j≤i+M₀ and another meeting with a stock member for j+e with price at most i+M₀. For e>M₀ this is impossible by iteration. The positive integer i+M₀+1−j strictly decreases as long as such meetings exist. Hence there is **no** contact with stock. Crucially, every field compared on the right has the same written terminal P even if the old item is replaced by a raw at the very next comparison.

## 6. All spellings and the count

Fix e>M₀. The second alternative of (7) is now excluded. Suppose y =β Z(e,j) and d(y,F_{d₀}^n(y))=i. Choose any finite contact price h from Z(e,j) to y by Church-Rosser. For n≥1, append the comparison and use (7) n times. Necessarily j≤h+i, and there is a new contact with the same y at j+n e of price at most h+i. If i<n e, the same descent with h+i+1−j gives a contradiction. This works even if the compared key is not equivalent to c, provided the supposed contact exists. At n=0 the bound is tautological. Together with (6) this proves (2). In particular a class at rate e cannot be the class at another rate f>M₀, since (2) in the two directions with n=1 would give e≤f and f≤e.

A closed map on Church numerals is obtained by replacing Lᵉ(a) in the driver by the corresponding numeral applied to λu.[P,u] and a, taking the numeral of M₀+1+n at input n. This replacement gives β-equal outputs by the numeral calculation inside the finite template. There are at least countably many solutions by the displayed family and at most countably many by countability of finite closed terms. This is a count of the whole row. There is no assertion that the family exhausts the solutions or that finite observations separate them.

## 7. Evidence, limits and next question

Stream.lean uses the price and projection infrastructure of the earlier command calculation, with two-sided pair splitting. Clock takes the literal normal half's body, its unrolling equation and the head-zero proof. Clock.lower and upper prove (3) for the actual de Bruijn stream on any such clock with a single leading binder. Embed.need proves the lower bound in (4) using the stated key projection and delivery interfaces. Row.Real.first derives (6) from the two-supply path and explicit context compatibility. Row.avoid, floor, reach, reflect and count prove the stock argument, (2) and the injection into fixed points of the literal row combinator. There is no assumption of a lower bound on solution prices. The installation of program indices, the two list observations, path and delivery instantiations and closed numeral map are ordinary, as is the upper countability bound. The formal file is not connected to a compiled installation. Lean 4.33.1 by stdin with warnings as errors reported only propext and Quot.sound, also Classical.choice at the lower bound and count. The directed price uses the actual simultaneous closing condition. The proof of (2) was strengthened during checking to remove the initial price from the assumptions and to use the computed stream and arbitrary changes of supplier.

The direct Python 3.12.5 de Bruijn control tests n=0 through 17 by the two coordinate readings and a separate explicit simultaneous schedule of P openings to a common node. For each of 88 drivers (rates 1 through 8 and starting states 0 through 10) it checks both ordinary supplies and an early marker contraction projected across the first supply. Its small finite K, mock list and data do not implement the syntax equation for K. The final 32,832 bounded arithmetic tests use maximal opposing price at every switch. These checks are deterministic and none of the finite bounds is used in the theorem.

The initial plan was to retain a growing shift only inside a pending driver. A switch could then move to another spelling whose state already carried an arbitrarily large shift. Here the actual terminal Tⱼ must meet P **before** the next switch, resolving that problem for the specified tester. The research question still open is whether an unmodified tester with no such argument already has spellings Tⱼ of P with unbounded directed cost to P, or admits a different method of protecting approvals. Uniform bounds and the unrestricted program must be distinguished. This is not a solution of Q001.
