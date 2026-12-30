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
