# How much does one infinite input tell us?

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7821165810) · [Input](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7821231576) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7821297902) · [Coincidence test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7821577224) · [Review](../reviews/growing-prefix.md)

An operator can supply one more constructor at each recursive step. The intention was to enable more instructions as the prefix grows, with every finite instruction eventually enabled. Here we address the question of substituting a single input that already has every finite prefix. We use arbitrary bodies C and finite untyped terms modulo pure β, including divergent terms.

* One **open** input reflects agreement of fixed points exactly. Equality there is equivalent to equality after some common finite prefix on an arbitrary fresh tail. This extends to simultaneous substitution for independent inputs.
* We can transfer the fixed set to a specified subset of another fixed set with every finite prefix available. Unless some positive power of the original operator is openly constant, the new operator has a closed injection of solutions **outside** that subset. They even respect all equalities of the substituted inputs. The new count is always one or ℵ₀.
* Two distinct fixed points can agree at every periodic input simultaneously. In the example we determine their precise coincidence set.

The full count of the original operator cannot be inferred from that of the larger system by this substitution. [TLCA 25](../research/problem.md) is **open**. The arguments are ordinary proofs. Three properties of the input reduction were checked in Lean.

## 1. Independent tails on a common variable

Let I be identity and E second projection. Use literal constructors and write T for taking a tail.

    s u = λd.d I u,         T u = u E,          E = λh t.t.

Thus T(s u) →* u. A clock with any closed tag j, including a divergent one, is

    R = λr k q d.d I (r r k (q E)),       Uⱼ(u) = R R j u.

It satisfies Uⱼ(u) →* s Uⱼ(T u) and Uⱼ(s u) = s Uⱼ(u). The first is a head path. The second follows by the projection.

**Exact test.** Choose finitely many pairwise inequivalent tags j and terms M,N with input variables indexed by those tags. They can also have other free parameters. At fresh z,

    M[Uⱼ(z)] = N[Uⱼ(z)]    iff    M[sᵈ nⱼ] = N[sᵈ nⱼ] for some d≥0,      (1)

with independent fresh nⱼ on the right. Repeated sites of the same input receive the same substitution. In the reverse direction supply nⱼ=Uⱼ(Tᵈ z). We prove the forward direction.

### Reading a pending call

For arbitrary u every reduct of Uⱼ(u) has form

    sʳ(L v),          R R j →* L,          Tʳ u →* v.                   (2)

Indeed either the operator and final argument still reduce separately, or the first binder has been reached by the literal head path. This is [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) and the [stdin check](../experiments/growing-prefix/trace.py) Prefix.view. In the second case the binder and its variable-headed body persist. Read the smaller tail recursively. Removing the extra binder just removes a fresh name unused in that tail. For u=z the final v is literally z followed by r arguments E.

An L as above determines the β-class of j. Suppose R R j and R R k have a common reduct L. If it is an application, the last argument was not consumed, so gives a common reduct of j,k. Otherwise L begins with λq and has body a reduct of s Uⱼ(q E) and of s Uₖ(q E), by the same head argument. Strip all initial s constructors. By (2) the final application has an operator which is a strictly smaller common reduct of R R j and R R k, with the fresh binders removed. Induct on size. This proves the assertion. It also gives, for arbitrary open u,v,

    Uⱼ(u) = Uₖ(v)   iff   j = k and Tʳ u = Tʳ v for some r≥0.           (3)

Read a common reduct by (2). The number of initial constructors is determined since the remainder is an application. Conversely expand r times and use congruence. In particular **all** these clocks induce the same equivalence on inputs.

### Cutting at a common depth

In any reduction after substitution on the left of (1), track as a unit each pending application L(Tʳ z). It is closed apart from z and cannot itself supply a binder without an internal step. Exterior steps only copy, move or erase these units. An internal step can advance L or replace the unit by some s constructors ending at a new pending application of the same tag and correspondingly increased depth. This follows from (2) applied at input Tʳ z, since the old operator was a reduct of R R j. Thus at every step all free occurrences of z are in disjoint units.

At a common endpoint the units can be read identically on both sides. From each free z climb left operand edges to the first right operand edge. The number of left edges is r and the application at that right edge is precisely L(Tʳ z). Its operator determines the tag by the preceding argument. This does not require recognizing a chosen subterm of the operator, nor any bound on computations in a tag.

Take d bounding the depths over **both whole finite reductions**, including erased units. Replace every unit with label j and depth r by sᵈ⁻ʳ nⱼ. Internal steps now leave identical syntax. Exterior steps replay by substitution. The two endpoints are still identical, proving (1). Parallel rounds can also be replayed without extra rounds, doing the inner replacements before outer contractions. The bound d obtained this way concerns the given paths. It need not be computable from the input pair alone.

## 2. Which solutions transfer?

Take any expression C(n,r) with just these possible free variables. Use capture-free insertion throughout. Fix the first tag I. Compare

    F x = λn.C(n,x(s n)),          G y = λz.C(Uᵢ(z),y(s z)),

where Uᵢ denotes U with tag I. The closed solutions for F correspond bijectively to exactly those closed solutions for G that have form

    λz.A(Uᵢ(z))                                                        (4)

in β for some closed A. The count includes every closed spelling. In particular there is no requirement that a term in (4) normalize.

Send X to (4) with A=X. It is fixed by commutation with s. If two such images agree, (1) gives X(sᵈ n)=Y(sᵈ n) openly. Apply d layers of C to obtain X n = Y n. Both terms are convertible to abstractions because they are fixed, so reabstracting proves X = Y in β.

Conversely if (4) is fixed, applying to z and commuting s gives A(Uᵢ(z)) = (F A)(Uᵢ(z)). By (1),

    A(sᵈ n) = (F A)(sᵈ n).

Increase d to at least one by substitution if necessary. Applying the d outer layers gives Fᵈ A = Fᵈ⁺¹ A, with both terms already convertible to abstractions. This is the required solution. Its image is (4) since substitution of Uᵢ intertwines F and G and (4) is fixed. This last direction cannot infer A = λn.A n for an arbitrary A.

All these arguments hold for a finite tuple of input variables advanced by s together, using (1) with independent tags. In particular a proposed solution tested on the clocks only needs the fixed equation **there**, openly. One need not already know that the candidate was fixed everywhere.

## 3. Even the full equivalence on inputs does not suffice

**Dichotomy for G.** If some positive power Fᵏ x is independent of x at a free variable, F and G each have exactly one closed fixed class. Otherwise G has a closed injection of all closed β-classes into solutions outside (4). Every one of the extra solutions respects the entire relation in (3) on arbitrary inputs. This gives count ℵ₀ for G in the latter case.

Write C₀(n,r)=r and Cⱼ₊₁(n,r)=C(n,Cⱼ(s n,r)). For k≥1,

    Fᵏ x n = Cₖ(n,x(sᵏ n)),          Gᵏ y z = Cₖ(Uᵢ(z),y(sᵏ z)).

In the first case specialize x to a constant with arbitrary value r, so Cₖ(n,r) is independent of r. The second power is thus constant too. A constant positive power gives exactly one fixed class, since the constant value is fixed by commuting with the operator and every fixed point equals that value.

### The unused coordinate

Let the new recursion take two state arguments.

    H x = λn w.C(n,x(s n)(s w))
    Q = λr h.h(r r h),           Z = Q Q H.

Then Z is H-fixed. In the second case Z n w has no w-free reduct at fresh variables n,w.

To prove this, mark Q Q. Its contraction creates one new such mark in λh.h(Q Q h). All other steps carry the entire closed mark, possibly copying or erasing it. If w disappears by a finite reduction, take k≥1 strictly greater than every generation used, starting at 0. Replace a generation k mark by a fresh variable p, and each earlier one by the one-step body with the following replacement already made inside it. Marked steps become equalities. Other steps replay since the replacements have only p free. The new endpoint still omits w. At the source the replaced expression applied to H, n, w reaches

    Hᵏ(p H) n w = Cₖ(n,p H (sᵏ n) (sᵏ w)).

Supply p = λl a b.h(Tᵏ b) at fresh h. This makes Cₖ(n,h w) convertible to a w-free term. In a reduction to such a term every copy of the neutral h w must have disappeared. Replace h w by a fresh variable and replay. Thus Cₖ is independent of its last input, contradicting the second case. This is the single-call [truncation argument](guarded-arguments.md#2-a-general-erasure-lemma) with no conditions on use of the recursive result by C.

### A closed family outside the image

For any closed tag t put

    Vₜ = λn w.Z n (Uₜ(w)),               Yₜ = λz.Vₜ (Uᵢ(z)) (Uₖ(z)),

where Uₖ has tag K = λx y.x, distinct from I. There is one closed expression with t as parameter. Commutation with s makes Vₜ H-fixed and Yₜ G-fixed.

If Vₜ = Vᵤ with inequivalent tags, apply (1) at the w input to obtain

    Z n (sᵈ w) = Z n (sᵈ w′)

for fresh independent w,w′. Substitute sᵈ n for n, then put back the d layers of C. This makes Z n w independent of w, impossible. The same reasoning with just one clock shows Vₜ n w itself cannot be independent of w. Applying (1) now to the **two inputs together** shows Yₜ = Yᵤ implies Vₜ = Vᵤ, by §2 for tuples. The tags t,u can be arbitrary, including either of the outer tags.

An equality of Yₜ with (4) would give

    Vₜ (sᵈ n) (sᵈ w) = A(sᵈ n)

on independent n,w after another application of (1). Putting back d layers contradicts dependence of Vₜ on w. The same exclusion holds for expressions in any finite set of clocks omitting the tag class of K, by the same independent substitution. Yet (3) shows that Uᵢ(u)=Uᵢ(v) implies Yₜ u = Yₜ v even on open inputs. Thus respecting the relation does not yield a single term A witnessing (4).

## 4. An obstruction for the original operator

For the following special form we can also force infinitude **before** supplying the clocks. Take

    F x = λn c.D(n,c,c(x(s n)))

with arbitrary open D(b,c,h) as in [Hidden state](hidden-state.md#1-operator-and-test), now with the constructor s at the update. Suppose some N(z) has no z-free reduct and for every j≥0,

    D(sʲ N(z),c,h) has a z-free reduct but no h-free reduct.             (5)

Here z,c,h are fresh and distinct. Extra fixed parameters are allowed in N. There need not be one uniform reduction in (5). For example a bit of the state may be buried farther and farther inside a prefix, with no uniform bound on the computation erasing it.

Then the count for F is ℵ₀. Use the [plain tagged calls](hidden-state.md#3-a-collision-forces-recovery)

    L = λr q t.q(r r q t),                X(v) = L L F v.

Apply to m₀=N(z) and put mⱼ=sʲ N(z). As there, any reduct of X(v) mⱼ continues to a finite presentation with old leaves L L F′ v′ mᵣ′, with F,v,mᵣ reducing to the indicated operands. At a field the h sites in a reduct of D(mᵢ,c,h) are the old sites. Each contains the local c applied to a child. Here allow the state itself to reduce. To check this modification, insert mᵢ **before** treating h sites as variables. All reductions involving the state can then take place in D(mᵢ,c,h), and separately inside the child. The wrapper c prevents any crossing. For a further opening of a terminal, complete the application of F′ to a free recursive input and the current state by confluence with the literal opening, then insert the recursive call. At each field there is at least one old site by (5). Under a parallel round track the whole family, completing surviving leaves independently as in the cited proof. In particular every reduct of the application still contains z, by the surviving final state. This works starting at any j and after any advance of the initial state.

Compare X(v) m₀ and X(u) m₀ to an endpoint which has such a presentation from the v side. At a presented field read both arms by exact head factorization to its single binder c. We claim there is a site old on **both** sides in that actual endpoint.

Indeed, temporarily collapse the old sites of the v side to h. The resulting body is a reduct of D(mᵢ,c,h). Extend to a z-free reduct using (5) and confluence. Lift this extension to the actual body, treating the old wrappers as inert units with independent fillings. Every remaining z is now inside such a unit. On the other side at least one old wrapper must still survive, and its operand contains z by the preceding paragraph. It must coincide with a surviving first-side wrapper, since neither operand can contain the local c free. Moreover these two sites already coincided before the extension. The root application of an old wrapper is never contracted. Under the same extension a surviving copy has a unique antecedent for that application node, even at a step copying an argument. This proves the claim without imposing a z-free condition on off-path payloads in the original endpoint.

Follow a coincident site, reading the strictly smaller presentation there. Eventually the u side must reach a v terminal with four operands. Only the initial stop has this arity. The tag reductions therefore give u=v. This is a closed injection even though the comparison used an open state. The visible recording of the whole state in [Bound arguments](bound-arguments.md) prevents (5) there.

For an explicit example with copying and unbounded erasure lengths take

    N(z)=λd.d (λr.I) z,       J=λr w t.w (t (r r)),
    D(b,c,h)=λk.k h h (b (J J)).

Each s layer passes J J to its tail, and N(z) applied to J J returns I. At an arbitrary free n in place of N(z) the same expression (sʲ n)(J J) reduces to n(J J), which cannot lose n. Therefore an erasure must contract a copy of the N binder, since otherwise replacing it by n would replay the erasure. Its enclosed z is its only variable part and the body is normal. All j enclosing s binders must fire first on the way to supplying that copy. Each inner cell is an operand of an expression with a locally bound variable head until its enclosing cell fires. Thus at least j+1 parallel rounds are needed, even allowing work inside J J in advance.

## 5. Periodic inputs miss a real difference

The following fixed points of the **same** simple operator

    F x = λn a.a(x(s n))

agree on exactly those inputs u for which u,T u,T² u,… repeats in β. This includes every periodic input for s, even with extra free variables. Their classes are distinct. The total count for this F is ℵ₀ by §4 with N(z)=z and D(b,c,h)=h.

### Testing a repeat

Use a separate inner list. These templates are local to this section. Take t₀=λh.h I and tⱼ₊₁=σ(tⱼ), where σ(t)=λh.t h I. Thus at index j the normal form supplies j+1 copies of I. Put

    B(t) = q p q c b t
    C_b^{p,q}[x] = λc.p p q c b t₀ (c x) B(t₀)
    D = λd p q i b.C_b^{p,q}[d d p q i (b E)]
    J = λr m d.d (λw.r r (m E)) m
    N(t,b) = t (t I J J (b E)) E
    V(t,b) = t I D D p q I (b E)
    U(t,b) = t I D D p q K (N(t,b))
    f = λp q c b t w v.p p q c b t (c V(t,b)) ((p p q c b σ(t) w B(σ(t))) v)
    g = λp q c b t.p p q c b σ(t) (c U(t,b)) B(σ(t)) B(t).

Install p=f and q=g, write C_b for the installed field and Gᵢ = D D f g i for i=I,K. All four D,J,f,g are closed normal. We have

    Gᵢ b →* C_b[Gᵢ(T b)],             N(tⱼ,b) →* Tʲ⁺² b.

Indeed J J m I advances to J J (m E) while J J m E returns m. The [front and back identity](bound-arguments.md#1-the-operator) at j therefore gives

    C_b[Gᵢ(T b)] = C_b[Gₖ(Tʲ⁺² b)]

where in this identity the left tag is I and the right tag K. If Tʳ u = Tᵗ u with r<t, take b=Tʳ u and j=t−r−1. The right state is then Tᵗ⁺¹ u = Tʳ⁺¹ u. Propagate equality back through r fields to get Gᵢ u = Gₖ u.

Conversely suppose the sequence never repeats. Complete a proposed join along an old route from Gₖ u through finitely many fields to a literal D D f g K v, where v is a reduct of the corresponding state Tᵐ u. This uses the same parallel completion as in §4. To check the terminal, D D is initially the sole redex outside the state. One contraction suffices to expose the body under the waiting binders. Completing the supplies gives the literal field with child D D f g K (v E). The field reading works with nonnormal state arguments and retained old wrappers.

Read the same route from Gᵢ u. Each old choice or new front passes on the I tag at the next state, up to work in the payload. For a front at any partially normalized index, the head steps of t I with the remaining operands pending clear the identity arguments, then supply D D f g I with the indicated state. Indeed reducts of tⱼ are spines of the successor template with some of the applications to h already contracted. Until that spine clears, the final five operands D,f,g,I and the state remain pending. At any possible five-operand stop the penultimate tag is I. Once D D f g I consumes any argument only smaller arities remain before the binder. Hence neither a front nor an old I call can reach the K terminal at depth zero.

At a first back choice the tag K is possible but the state has advanced by j+2 instead of one. At positive remaining depth the next finished field displays the state, giving equality of two different tails of u. At zero depth the five-operand stop forces this same equality from its **last** operand, since N(t,b) has the indicated reduct. This excludes every back. Thus no join exists. This argument uses the actual head stops for the newly printed expressions, since mere convertibility to their stated outputs would not justify a claim about reaching a literal terminal.

### Carrying the test into fixed solutions

Take the closed normal half

    V₀ = λr p q n h a.a(r r p q (s n) (C_{s n}^{p,q}[h]))
    W(n,h) = V₀ V₀ f g n h
    Xᵢ = λn.W(n,Gᵢ n).

The computation Gᵢ(s n) = C_{s n}[Gᵢ n] gives Xᵢ=F Xᵢ. On a repeating input u the two G values agree, so Xᵢ u=Xₖ u. To see the converse, take the smallest common reduct over all comparisons of W(m,h) with W(m′,h′), allowing any j≥0 and

    m = m′ = sʲ u,             h = Gᵢ(sʲ u),             h′ = Gₖ(sʲ u)

in β. Such a comparison exists if the two X applications agree. At an application endpoint the last arguments have not been supplied. They have a common reduct, impossible by the inner test since prefixing a nonrepeating tail sequence gives a nonrepeating one. A binder endpoint has form λa.a Z by head factorization. Its operand gives the same comparison for j+1 at a strictly smaller common reduct. This is also impossible. Taking u fresh proves distinctness. Thus even testing **all** periodic inputs is insufficient in contrast to (1).

## 6. One actual class, infinitely many extra ones

Here is the promised growing list. Take the normal [seven-operand generators](bound-arguments.md#1-the-operator) for B_b, now with the following two outputs. Put

    F x = λn.B_n[x(s n)],       S = A A,           A = λl n.B_n[l l(s n)].

Thus S is fixed. Let j range over all pairs consisting of closed syntax x and a proposed finite β-proof of F x = x. Let xⱼ be x on a valid proof and S otherwise. Use the gate g₀(b)=I and for j>0

    gⱼ(b) = (Tʲ⁻¹ b)(λh t.I).

At index j require the front and back outputs to reduce respectively to

    gⱼ(b) (xⱼ(s b)),               gⱼ(b) (S(s b)).

The gate takes effect at b=sᵈ n with n free exactly when j≤d. Then it returns I. Otherwise the result has neutral head n after the tail steps and cannot reach an abstraction. There are only finitely many active indices at each such input.

For implementation use the [protected program and index construction](nested-cuts.md#5-a-computable-test-for-the-threshold). At free p,q,t,b use t I applied to a normal protected program and p,q,t,b for each side. After the index is read, compute the syntax of the indicated functions of b, using a bound parameter for b in the output, and apply to b. Equivalently the application to b can be outside the protected program. For the free numeral t the test t I itself guards applications in the program template. On each supplied numeral it reduces to I. Given the integer program index, syntax for F and S is obtained without running the program. The only self-reference is the usual program recursion theorem to supply this index when checking the finite proofs. Every test terminates regardless of any fixed-set hypothesis.

Take **any** closed fixed X. Choose j with xⱼ=X by its finite proof. At b=sʲ n the front and back identity at j yields

    X(sʲ n) = B_b[X(s b)] = B_b[S(s b)] = S(sʲ n).

Lift through the j earlier layers, then abstract n. This proves the entire count one. No positive power of F is openly constant. At a free input the original wrapper child of each field persists, ultimately carrying x(sᵏ n) in the k-th power. State and payload reductions cannot consume its variable head. This is the field reading used in [§5](#5-periodic-inputs-miss-a-real-difference). Consequently G in §2 has count ℵ₀ by §3. Every index is active at its clock state, and even imposing respect for the whole input equivalence leaves infinitely many extra classes.

### What would still be needed for two?

This control deliberately accepts every fixedness proof. Restricting the prints to a family of certificates which still covers all solutions outside P,S would give at most two by the same lifting. The guard alone supplies no reason that an accepted input cannot already equal a proposed P. Moreover detecting an extra class of G requires the **single expression** (4) before it can be transferred back. A periodic comparison or invariance under (3) will not do. The next question is whether all solutions of a suitable modified G with that expression can be classified while keeping two of them inequivalent. The [negative walk](nested-cuts.md#6-an-operator-with-a-conditional-count) was proved under different hypotheses and is not assumed for this construction.
