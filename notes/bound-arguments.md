# Fixed points carrying all the earlier arguments

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820215711) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820441248) · [Comparison test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820626823) · [Review and checks](../reviews/bound-arguments.md)

Can we force two paths to agree by keeping a record of the argument supplied at each field? We try this in the list construction of [Nested cuts](nested-cuts.md#1-the-list-and-the-new-terminal). The record is visible in every stage. The recursive call has access to the whole record. For the operator below we obtain the following ordinary results.

* One coincidence at a single argument uniquely determines a fixed point. Even the argument is recoverable.
* The count is ℵ₀ if each instruction admits one sufficiently cheap comparison. The witness may use a different input state for every instruction, including divergent states, and may compare with **another** instruction. At finite count one instruction has to defeat all those comparisons simultaneously for each given delay.
* The delayed split still works. It can take arbitrarily many fields to see two paths choose different wrappers even when both carry every intervening argument. The control uses two unfiltered seeds and has count ℵ₀.

These results do not establish the count without the comparison condition. [TLCA 25](../research/problem.md) remains **open**.

## 1. The operator

Write I for identity, t₀ = λh.h I and s(t) = λh.t h I. Thus tⱼ normalizes to λh.h I … I with j+1 arguments. Use the following templates at free p,q with field name c and state b. Rename bound variables apart throughout. All equalities between terms are in pure β unless a literal spelling is specified.

    G(t) = q p q c b t
    H(t,u,v) = p p q c b t (c u) v
    B_b[u] = λc.H(t₀,u,G(t₀))
    A[x] = λn a.B_{a n}[x(a n)]
    f = λp q c b t w v.p p q c b t (c V(t,b)) ((p p q c b (s(t)) w (G(s(t)))) v)
    g = λp q c b t.H(s(t),U(t,b),G(s(t))) G(t)

Install p=f and q=g. Put F = λx.A[x], S = J J I where J = λl v.A[l l v]. Then S →² A[S]. To see the change in recursive calls, apply A[x] to a variable z. The selected old payload of its first field is x(a z), that of the next layer in A²[x] is x(a′(a z)), and so on.

Use the [total schedule](nested-cuts.md#5-a-computable-test-for-the-threshold) with output Yᵢ = A^(Nᵢ)[xᵢ] for each instruction i, where i includes the side and address j. Here Nᵢ≥10+j and each xᵢ is closed and fixed with a proof independent of separation. One side always uses S. Let Mᵢ have the same specification as there, reducing to the guarded normal code λi.Ŷᵢ with fresh guard i (locally shadowing the instruction index). Every application u v in the translation is i û v̂. In particular Mᵢ I can be normalized in its operator, then decoded in two parallel rounds. As before Mᵢ is t I T p q t in the templates, neutral and normal there. Use the following splice for both V and U.

    L₀(u;b) = u b
    L_{d+1}(u;b) = λa.B_{a b}[L_d(u;a b)]
    rawᵢ(b) = L₁₀(Mᵢ I;b).

This keeps f and g normal at free parameters. Literal applications of A at those ten layers would introduce redexes. Since Aᵈ[u] b →* L_d(u;b) the raw term represents xᵢ b.

The [front and back calculation](delayed-register.md#1-no-extra-stage-argument) at j gives B_b[V(tⱼ,b)] = B_b[U(tⱼ,b)] with b free. Each block has just one more parameter, passed unchanged on both sides. Substitute a n for b, use the fixedness proofs and abstract n,a. This gives xᵢ = S. Hence every new payload at every instruction equals S b **openly**.

The fields read as in [Nested cuts §1](nested-cuts.md#1-the-list-and-the-new-terminal). A stage has seven operands at its full stop and a terminal G has five. The extra argument is copied at expansion and can reduce independently in those copies. The head never uses it as an operator. Existing wrappers c u persist with only internal reductions on u. A newly added wrapper has a reduct of the corresponding raw term with the state at the start of the field. The tail split remains an application whose operator has no abstraction reduct. These assertions follow by factoring at the full stops, then recursing on the smaller target pieces. To finish a finite reduction, finish partially expanded blocks, normalize the numerals and leave the states and payloads alone. Thus one may keep any specified earlier wrappers. In particular two finished presentations can be joined and finished again with both sets of earlier wrappers retained.

## 2. One input suffices

For arbitrary terms x,y,b,d, possibly open, and z fresh,

    A[x] b = A[y] d   iff   b = d  and  x z = y z.                       (1)

Reduce both sides to the two binders a,c and finish a common reduct. Reading the state of the stage gives a b = a d, hence b = d. An old slot on each side carries x(a b), respectively y(a d), up to conversion. At the same slot this gives their equality. At different slots both equal S(a b) by reading on the opposite side. In either case substitute λ_.z for a. The converse uses congruence and substitution. In particular this proof does not test equality just at all closed inputs.

Thus X b = Y d for fixed X,Y forces X = Y and b = d. For the first equality use (1) and form A[X] = A[Y]. More generally if X b = Aʳ[y] d with r positive, then X = λz.y z. Indeed each application of (1) removes one layer, and X = λz.X z follows from its reduction to a binder. A diagonal selection from an openly fixed family cannot produce a new solution if it agrees even once with a member at some state.

A rotation gives the same count for the operator on y with body

    λz.B_z[λa.y(a z)].

Use L y = λn a.y(a n), R x = λz.B_z[x z]. The two composites are F and the displayed operator in β, so the restrictions of L,R are inverse on the two fixed sets.

## 3. A condition forcing infinitely many fixed points

Fix n≥2. Charge one unit for up to n parallel β rounds, four for normalizing any disjoint collection of normalizable subterms at once, and zero for an arbitrary β **expansion** sequence. Use finite chains of these operations. In particular a join with r rounds on the source costs at most ⌈r/n⌉ regardless of the other arm.

Suppose each instruction i permits at least one of the following comparisons from xᵢ b, for **some** b. The arguments b,d may be open or divergent and can vary with i. In both cases require total charge k≤Nᵢ+5.

1. Reach S d.
2. Reach Aʳ[xⱼ] d for some instruction j, with

       r > Nⱼ − Nᵢ + k.                                                (2)

   Here r is a natural number, the difference is signed, and for r=0 the argument d must be fresh or of the form a u with a fresh for the closed terms. In particular j=i, r=Nᵢ+6 always satisfies the inequality at the allowed prices.

Then the count is **ℵ₀**. There is a closed injection on the whole closed β quotient. Finitely many literal input terms suffice, since xᵢ = S and n can be taken large enough for the finitely many comparisons. The statement is stronger in allowing bounds only at specially chosen arguments and in allowing a move to a cheaper instruction. For instance a move with r=0 to one with strictly smaller padding by more than the charge suffices.

### The displays

Use the [delayed prefix](first-split.md#6-counting-the-solutions-including-divergent-terms) with a new code. In applications Iⁿ denotes n arguments I. Write A₀[x] for the free template for A[x] at p,q.

    Q′ = λi x.i (λp q.A₀[x]) f g
    D′ = λu₁…uₙ r q t.q I (r Iⁿ r q t)
    Δ  = D′ Iⁿ D′
    X(v) = Δ Q′ v.

The code and half are closed normal. Head reduction of X(v) reaches Q′ I X(v) then A[X(v)] literally at the first binder. This gives fixed points for arbitrary closed v.

Fix one closed tag v. Define δ(M) as the least number of nested field choices in a reduction of M ending in

    X(v′) w,                    v →* v′.

The state w is unrestricted. Require each field chosen to have binders a,c followed by a finished stage under c. Follow any one wrapper, under all names bound so far. The state positions in the stages and terminals need not be syntactically identical. They can be left arbitrary, as can unselected payloads. For fields obtained from the templates the reading in §1 applies with the actual states. At depth zero require a reduction to the literal application above. Use infinity for failure.

Write z for a fresh variable. For any M(z),

    δ(M(b)) ≤ δ(M(z)),                 δ(M(a b)) = δ(M(z))              (3)

where a is fresh. For the first statement substitute, leaving the inserted terms untouched. For the second, mark a b as a whole. Every copy remains a applied to a reduct of b and cannot supply a binder. Reflect the entire path to a reduction from M(z) by replacing each such residual by z. No mark in the resulting presentation can have occupied a part of the closed generators, numerals, or the closed X(v′), since it contains free a. A mark cannot straddle a binder, a wrapper headed by the local c, or a stage application headed by a generator. Hence the route survives. The same observation applies to the final application headed by Δ. The [stdin check](../experiments/bound-arguments/trace.py) reflects the rounds with a separate arbitrary argument in each box. A fresh head may itself be used as the replacement variable. A choice like b=I I shows why the proof must allow independent state reductions.

We will use (3) also with several names in scope, always taking the head a fresh for the original template. In particular xᵢ(a b) and all new raw prints at a b have the same display minima as at z. No such equality was assumed at b itself.

### Why the charges work

If M has a display then a chain of charge k from M to N gives

    δ(N) ≤ δ(M)+k.                                                     (4)

Expansion works by prepending the reverse path. For parallel rounds use the [rectangle](../formal/FrontierResearch/Directed/Budget.lean#L47) at a display. Through n rounds at X(v′) w the only possibilities are work in v′ and w and some of the first n dummy steps, since each next spine redex is new. Finish the opening to a field with the next terminal at the updated state in the old wrapper. Complete the exterior separately. Every chosen payload is preserved under its own field head and no outside step need use its interior.

For normalization use [the inert boxes](normal-inputs.md#1-a-projection-for-any-literal-target) and [the four-choice argument](first-split.md#6-counting-the-solutions-including-divergent-terms). The marked prefix is still precisely Δ, closed even when w is open. Here is the check on the additional operand. Under internal normalization the prefix either runs indefinitely or is first blocked at generation j≤3. This is the same succession of two normal halves through the dummy steps and supply, independent of Q′, the tag and w. Truncating at a later generation by a fresh variable h now leaves a head h Q′ v′ at the updated state on the old path. This variable survives, so the first case cannot give an internal normal form losing all marks. In the blocked case truncate at j+1, allowing completion of a partial dummy sequence. After joining with the j+1 fields the head stays h, Q′ is normal, and v′ and the state can only reduce. Restoring Δ yields the required terminal. This costs at most four choices at the end of the whole path, including for a collection of disjoint normalizations. These arguments use no normalizability of w or v. This proves (4).

### The minimum

Put

    ρ = minᵢ δ(rawᵢ(z)),          L = minᵢ (Nᵢ + δ(xᵢ z)).

The raw minimum includes the initial successor syntax. Normalizing numeral copies cannot decrease that minimum. At A[x] b the initial arity is one. At S b all stops before the first binder have arity at most three. Neither can reach the literal terminal of arity n+4 at depth zero, by [exact head factorization](../formal/FrontierResearch/WeakHead.lean#L284). Use the first binder to read any positive display. The first field from A[x] b therefore gives

    δ(A[x] b) = 1 + min(δ(x z),ρ).                                     (5)

Indeed the old choice has payload x(a b) and every new choice comes from a raw print at a b, to which (3) applies. Conversely each is reachable by the expansion at its address, first lifting through the preceding stages. For S b the same proof gives δ(S b)=1+ρ, since at z the old option would cost 1+δ(S z). Thus these conclusions allow **arbitrary** b. The same first choice applies to a spliced layer L_{d+1}(u;b).

Suppose ρ finite. At a minimizing raw print the first ten choices must be old. A fresh one would already cost at least 1+ρ in total. Hence δ((Mᵢ I) z) ≤ ρ−10 by (3). Normalize Mᵢ and decode its two rounds. By (4) this gives

    δ(A^(Nᵢ)[xᵢ] z) ≤ ρ−5,           L ≤ ρ−5.

The second inequality uses (5) through all Nᵢ layers. Take **any** minimizer i of L, which need not minimize ρ. For every b,

    δ(xᵢ b) ≤ L−Nᵢ.

A chain as in §3 therefore gives a display of depth at most L−Nᵢ+k ≤ ρ at the destination. This rules out S d. For the other destination all r layers must be old by (5), giving

    r + L−Nⱼ ≤ r + δ(xⱼ z) ≤ L−Nᵢ+k.

For r=0 this uses (3) at the destination. The inequality contradicts (2), proving ρ infinite. Equivalently, at finite ρ one and the same i must fail **every** permitted comparison, even varying b,d,j,r and all steps of the comparison.

### Distinctness

If X(w) = X(v), apply to z. By (4) on a finite conversion there is a display from X(w) z. By (3) the old payload of its first field would have exactly the same minimum, while every new choice costs infinity. Thus only depth zero works. On the path from X(w) z the initial stop alone has n+4 operands. After the dummy steps and supply the code uses at most four operands including z. Hence the last two operands must reduce independently at that initial stop. In particular w →* v′ for some reduct v′ of v. This proves the injection and countability gives the upper bound.

In fact a collision between two inequivalent tags already forces X(v) = S. In that case the shortest display must use a fresh choice and has a terminal in a finite chain starting at S applied to a state. Apply (1) to the last call and the fixed solution at that position, with all enclosing names free. Alternatively take a display at any minimizing raw print and read using §1, since each selection from S represents S at the next state. Consequently at finite count some tag represents S for each n, and the bad instruction just proved necessary really exists.

## 4. Both paths can keep all the arguments

Here is the falsifier for agreement of routes. There are **only two** nondefault instructions. Use the normal code Q for this F and P=D D Q from [Nested cuts §1](nested-cuts.md#1-the-list-and-the-new-terminal), so P →* A[P]. For this section alone change the terminal to P w and write δ,ρ for the resulting minima. We can still use (3) and (5). P w has arity three. The three-operand stop of S b has penultimate argument I, different from Q, and the later stops have smaller arity. Thus δ(S b)=1+ρ here too.

Use the two front seeds at addresses 0 and 1 with paddings 10,11 and inputs A²ᵏ[P], A²ᵏ⁻²[P], respectively. They are fixed and thus P=S by §1. Compute k≥2 later. Take the two-cell register, Wₗ, J(y) and reader of [First split §1](first-split.md#1-a-shift-of-two-stream-cells), replacing B by A throughout. In this section J(y) means the pair ⟨P,y⟩, z denotes the stream Z(P), and e will be a fresh state variable. The entries are whole functions. Specifically,

    D₀ = λl x.⟨x,⟨A[x],l l (A²[x])⟩⟩
    Z(y) = (λx.⟨x,⟨A[x],D₀ D₀ (A²[x])⟩⟩) y
    W₂ = ⟨P,⟨A[P],Z(A²[P])⟩⟩
    read(y) = L₀ y K.

Here K is first projection. The head program L₀ passes its input through 2k second projections and leaves the final K pending. This L₀ is a reader, distinct from the splice indexed at zero. Again z ⇒ W₂ ←* J²(z), and for y=z,W₂ the expression read(J²ʰ(y)) returns Aᵘ[P] with u=max(2k−2h,0).

Use the [two intermediate programs](first-split.md#2-reading-after-the-last-identity), now with A for B. Before computing k the front at 0 thus reduces to

    Y(z;b) = L₁₀(A¹⁰[read(z)];b)

and that at 1 to the same with exponent nine. The opposite reduction order under the guard gives precisely the normal codes for the two outputs, since 9+2k=11+(2k−2). This works before supplying a state to the function selected by the reader. No unguarded redex enters a generator. Just as before we can obtain A[λb.Y(z;b)] = S without evaluating k. Indeed the link at 1 gives that the field A with the exponent-nine function as input equals S. That field is convertible to λb.Y(z;b), by the splice equations and abstraction of a binder-exposing term.

Put

    C_b(u,v) = λc.H(t₀,u,H(t₁,v,G(t₁)) G(t₀))
    R = λr y n a.C_{a n}(Y(y;a n),r r (J²(y)) (a n))
    T(y) = R R y.

Use a sequence of open single parallel rounds

    H₀[x] = A[x] ⇒ … ⇒ Hₜ[x] = λn a.C_{a n}(Y(z;a n),x(a n)).

Expand the front in seven head steps and use the deferred reduction order inside the new payload. Keep the hole untouched. This path does not require k, so choose k>t+10. To implement that order use the [index construction](first-split.md#4-the-entire-local-certificate-before-the-depth-is-chosen) just to make the reader compute its own path length before returning the projection count. Its code is already available when building the front. As in that construction the computation may exceed any given total computable function of the installed syntax and this path. Neither seed is filtered.

With juxtaposition of contexts denoting nesting, put

    W = H₁…Hₜ₋₁[T(z)],          U = H₂…Hₜ[T(W₂)].

We have T(z) ⇒ T(W₂) and T(z) →* Hₜ[T(W₂)]. Thus by [parallel substitution](first-split.md#3-paying-one-round-for-the-whole-shift)

    W ⇒ U,               A[W] ⇒ H₁[U] ←* W.

In particular W is fixed. Finish the outer H₁ to C with its front still raw. This gives a path from W e with old payload U(a e), while W e also reduces to U e.

### How long can the paths agree?

At the minimum raw print, as in §3, all ten choices are old. Normalize the program and spend two decoding rounds. Here use [the three-choice bound for P](nested-cuts.md#3-the-terminal-in-a-normalization). Truncation leaves the head h Q applied to the updated state, exactly as for the extra operand in §3 here. Each parallel round can open P once, since D D is its only redex and the pending state cannot contribute to that redex. Thus

    ρ ≥ 5 + minᵢ(Nᵢ + δ(xᵢ e)) ≥ 2k+14.

For the second inequality ρ is finite by a seed. A default costs more than ρ and a fresh departure inside either seed costs at least 1+ρ even before padding. The smaller old contribution is 11+2k−2.

On a route through T(y) e from y=z or W₂ take h old continuations, then the indicated front. Absent any fresh departure from the displayed construction the minimum number of choices for this h is exactly

    h+21+max(2k−2h,0).

Here a fresh departure means any new print from further field expansions. Each such departure costs at least 1+ρ in total. The reader has only the fresh-headed stack as its pending argument after K. At any possible three-operand stop prior to the selected entry the penultimate operand is K or a discarded pair tail, neither convertible to Q. The T call at the three-operand stop has a stream there. Each stream or tail has a pair reduct with bound head under a single binder, while Q has four initial binders. Thus no early stop can supply P w. A selected power with positive exponent at a state has only one operand before reaching its field. This justifies the lower bound by exact head factorization for arbitrary reductions. The upper bound uses the specified openings and projections.

The minimum requires h=k. The t−1 preliminary layers cannot give an earlier departure, by prepending the open paths from A to the Hᵢ. Hence

    δ(W e) = δ(U e) = t+k+20 < 1+ρ.

Append the same exhibited minimum route at U to the two paths from W, substituting a e on the longer arm. At field t+k one chooses the front and the other continues. To compare positions, complete the same outer contexts and open k+2 calls from T(z) before advancing the copied registers. Work on a register before such an opening can be replayed in each copy after it, by substitution. This realizes both selections in one completed series of fields as in [First split §5](first-split.md#5-depths-and-the-actual-first-split). Every state passed along either path still has all the intervening names. Storage of the functions, followed by application to the state at the point of use, has avoided any need to predict a future argument. The full count in this control follows from §3, since there are only finitely many literal inputs.

## 5. Next question

Agreement of the records alone has failed. At finite count the minimizing input of §3 would resist all the indicated moves even at a state of our choice. The test left by this argument is whether the schedule can force a cheap comparison by using the actual *fixedness proofs* on the source side. A witness x = A[x] with a large price from x may cost that price again for each successive layer. Padding that pays for the witness once does not give the strict gain in (2). A different mechanism to exclude or create such resistant inputs is needed. The late split with two seeds supplies no separation theorem for a fully filtered schedule.
