# Permutations from changing a factorization

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7780693240) · [Exchange](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7780896080) · [Two tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7781082130) · [Review](../reviews/factor-loops.md)

Factor a closed operator D in a way depending on a closed parameter. Reverse the two factors. If two parameters give the same reversed operator, transport to it at one parameter and back at the other. Can the resulting permutation of the **whole** fixed set move even an answer from ordinary self-application?

**Yes.** In §2 one such exchange acts freely in pairs on an injection of all closed classes. It also leaves another such injection pointwise fixed. The moved answers rule out finite count, by a criterion that applies to arbitrary D. Yet a uniform construction using only a tuple of distinct fixed inputs has a strong limitation. Just two tests of returning a listed member force an open power of the operator on one coordinate. They even force a parameter used in the construction to drop out. Neither test assumes the list exhausts.

Terms are finite, equality is pure β, and fixed points are closed classes, including those without any normal form. No η or ω-rule is used. Products of maps in the text denote composition.

## 1. The permutation and its fixed points

Let P,Q be closed binary terms, Pₜ x = P t x and Qₜ x = Q t x. Suppose

    Pₜ(Qₜ x) = D x                  for all closed t,x.                    (1)

Put Gₜ = λy.Qₜ(Pₜ y). On solutions Pₜ maps S(Gₜ) bijectively to S(D) with inverse Qₜ. Indeed both fixedness implications and both inverse equations follow by composition at closed arguments. For S(Gₐ) = S(Gᵦ) the map H = Pᵦ Qₐ therefore **permutes** S(D), with inverse Pₐ Qᵦ. Call this a loop. Even if we only know inclusion in the forward direction we obtain an injection into S(D).

Let z be a single closed term with z t in S(Gₜ) at every closed t. Put xₜ = Pₜ(z t). If z a = z b then H xₐ = xᵦ. Every computable integer classifier invariant and total on the D-fixed promise agrees on **all** xₜ. Indeed its composition is total and invariant on closed terms. If two labels differed, a waiting term computing its own label could return the input with a differing label, a contradiction by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). A finite exhaustive list gives a separating classifier by positive search against distinct representatives. Hence at finite count all xₜ give one class, fixed by **every** such loop for this z. See the [Lean test](../reviews/factor-loops.md#transport-under-an-actual-cover).

* In particular take z t = Y Gₜ for any closed Y selecting a solution of every closed operator. Use Gₐ = Gᵦ as terms, sufficient even when Y pays attention to the spelling up to β. At finite count the permutations for **all** these operator equalities fix the same class for the chosen Y. If there are exactly two solutions all these permutations are the identity. This common-point conclusion uses one family P,Q throughout. With multiple families one can also propagate it along coincident selected answers.
* Equality of the two solution sets alone suffices for the permutation but does not give z a = z b. If **all** Gₜ have the same fixed set, constant z may be used for each member. Then every loop is trivial at finite count. More generally if an individual y solves every reversed equation, all loops fix Pₐ y at finite count.
* If (1) holds with t **free** even separately at each closed x, then Pᵦ(Qₐ x) = D x always. Join the sides. The common reduct has no t. Split the two sources of t into separate variables and replay the first reduction. Identifying free names creates no redex and neither variable can survive. Substitute b,a. Compare the [closed diagonal test](diagonal-actions.md#1-passing-the-parameter).

This differs from rotating at a [single fixed cut](moving-cut.md) and from following [arbitrary chains](arbitrary-factors.md) to ask how many answers they reach. It is the change of the identification at the **same** reversed program that will separate two selected answers.

## 2. An exchange at an actual closed operator

Write T,E for the first and second Boolean projections, Ω = (λv.v v)(λv.v v), and ⟨u,v⟩ = λk.k u v with k fresh. Use π₀,π₁ for the two projections. A zero has no abstraction reduct.

### An unordered pair

Use the short swapping loop, related to the [cyclic codes](cyclic-quotients.md#1-actual-fields-at-a-reduction-endpoint),

    R = λr x y.r r y x,              M(u,v) = R R u v.

Three steps exchange the arguments. Conversely M compares its two entries exactly up to interchange, even openly. Induct on the size of a common reduct, allowing arbitrary free names. By [weak head factorization](../research/claims/C019.md) the stops before restricted reduction have spines of length three, two or one at a binder, repeating after interchange. The lengths must match. At the first two stops both arguments compare separately. At the third the expressions are of the form

    (λs.M(s,u)) v

with s fresh, up to order of the original entries. The last arguments compare separately, and the bodies give a smaller common reduct. The induction hypothesis and freshness recover u since neither of the old entries is convertible to s. At **every** stop the final operand remains a reduct of one of the two original entries. This last fact will suffice for the descent below.

### The factors

Choose two distinct normal tags for bits i = 0,1. By the [exact list construction](finite-without-return.md#2-normal-generators) take L identifying ⟨T,i⟩ with ⟨E,1−i⟩ for each i and making no other identifications beyond β and the equivalence laws. Set

    lᵢ(t) = Ω (L ⟨t,i⟩).

These zeros are distinct in each row by cancellation at Ω. Two different parameter classes have disjoint label sets except for T,E, where the order reverses. Take a second classifier J(s,l) on pairs ⟨s,l⟩. For all closed t put

    ⟨lᵢ(t),lⱼ(t)⟩     in block c for i=j and block d for i≠j.

The blocks are disjoint since their entries are respectively equal and different. They are computably enumerable up to β by generating the displayed terms and saturating, with no inequality test on inputs. Link the members of each to one of its representatives. Exactness makes the two resulting output classes c,d distinct. These lists need no circular reference. The open use below only applies congruence to J. It never calls its block law at an open t or s.

Suppress t in lᵢ. Put

    Pₜ y = ⟨y l₀, y l₁⟩,
    Qₜ x = λs.M(⟨J(s,l₀),π₀ x⟩, ⟨J(s,l₁),π₁ x⟩),
    B(u,v) = M(⟨c,u⟩, ⟨d,v⟩),
    D x = ⟨B(π₀ x,π₁ x), B(π₁ x,π₀ x)⟩.

The product law (1) holds even with x free, by the block laws and one interchange. For the reverse we have

    Gₜ = λy s.M(⟨J(s,l₀),y l₀⟩, ⟨J(s,l₁),y l₁⟩).

Consequently G_T = G_E, **under both binders**. Even pointwise equality of these reversed maps at two parameters requires the same unordered set of labels. Apply to I = λv.v and then to I again and read M. Thus the only nonidentity possibility on S(D) from equal reversed operators is the coordinate exchange. Indeed P_E Q_T x swaps the fields of D x. Every fixed x is a pair by (1), so this acts on all of S(D) as the ordinary swap. No pair expansion of arbitrary inputs has been assumed.

### A choice that the exchange moves

Take Curry's choice z t = (λr.Gₜ(r r))(λr.Gₜ(r r)). Reducing inside its halves gives z t = Wₜ Wₜ where

    Wₜ = λr s.M(⟨J(s,l₀),r r l₀⟩, ⟨J(s,l₁),r r l₁⟩),
    uᵢ(t) = Wₜ Wₜ lᵢ(t).

Then xₜ = ⟨u₀(t),u₁(t)⟩. The exact test is

    uᵢ(t) = uⱼ(v)     iff     lᵢ(t) = lⱼ(v).                             (2)

Sufficiency uses equality of parameters or G_T = G_E. For necessity take a common reduct of least size over failures. Before consuming the final label the last operand is still a zero. After consuming it the result comes from the literal M body, with a last operand reducing from a Church pair. These cases cannot meet. Two early stops recover the label. Two late stops compare two such pairs, at proper subterms. The first fields force **the same relative position** on each side, either both the queried index or both its opposite, by c ≠ d. The second fields give a smaller join comparing the corresponding u's. Simultaneously reversing both indices preserves disagreement of the labels by the exact L kernel, contradicting minimality. Factorization here allows arbitrary reductions inside the pending binder even before its operand is supplied.

Thus t ↦ xₜ injects all closed β-classes. Each xₜ moves. In particular x_T and x_E are genuinely exchanged, so the diagonal law cannot hold openly in t. For an injection of **unmoved** solutions use

    V = λr s.B(r r s,r r s),        v(t) = V V (Ω t).

Then ⟨v(t),v(t)⟩ is fixed. The same last-operand descent works. Two late stops always give a smaller comparison of v's, and two early ones cancel Ω. This example has exactly countably infinitely many closed fixed classes by either injection and finite syntax. There is no claim that these two families exhaust them.

## 3. Two tests for an arbitrary operator

Can one instead do this uniformly starting with distinct fixed x₁,…,xₙ of an arbitrary f? Here is a restriction even without requiring an open factor law. It concerns a **single λ-expression**, with no access to the syntax of f or the inputs.

Fix n ≥ 1. Choose distinct closed normal b₀,b₁,N and closed normal tags eᵣᵢ pairwise distinct for r = 0,1 and 1 ≤ i ≤ n. Put

    Hᵣ = Ω bᵣ,      Lₕ = λd v.h (d d v),      Xᵣᵢ = L_{Hᵣ} L_{Hᵣ} eᵣᵢ.

The Xᵣᵢ are distinct Hᵣ-fixed zeros in each list. In fact each reduces in two steps to Hᵣ Xᵣᵢ. The displayed forms Hᵣᵐ Xᵣᵢ are cofinal. Each such advance includes a full parallel development, since the only other redexes are Ω self-steps. Use the [triangle argument](finite-without-return.md#cofinal-finite-forests). At a common reduct continued to a finished form on one side, each already exposed Hᵣ layer on the other can be cancelled against a matching layer. An unexposed seed application still has an immediate operator reaching a binder, unlike an exposed layer. At two unexposed stops the tags agree. This proves distinctness and works for any further distinct normal tags. Neither list exhausts.

**Test.** Suppose C(f,x₁,…,xₙ,t) returns a member of the indicated list at each of the two substitutions

    f = Hᵣ,       xᵢ = Xᵣᵢ,       t = Ω N.                                  (3)

Different indices are allowed. Then for some k ≥ 0 and j,

    C(f,x₁,…,xₙ,t) = fᵏ xⱼ                  with every variable free.         (4)

The converse is immediate. This strengthens the projection test in a different direction from [protecting a prescribed set with one coding](forcing-power.md#1-stronger-form). Here the **operator** is itself a variable. Compare the [two tests for productivity](closed-choices.md#2-why-the-tests-can-be-repeated), which require periodicity but do not restrict to a list.

**Proof.** Suppose the first result is X₀ⱼ. Take a reduction from that instance of C to H₀ᵐ X₀ⱼ as above. Mark all the supplied inputs, including f and t. Every mark remains a closed zero. No mark can act as a binder, so the reduction lifts with those variables free by ignoring internal steps and copying or erasing entire marks.

The only closed zero positions in this target are the suffixes down to and including the seed X₀ⱼ, the H₀ guards and the Ω subterms in them. In particular the applications in the L bodies involving the local d,v are open there, the halves themselves are binders and their self-application can reach a binder. The normal pieces contain no closed zero. Neither H₀ nor Ω is H₀-fixed by rigidity. Thus any surviving xᵢ must occupy a whole suffix, forcing i=j. Only H₀ can carry an f mark. No position can carry Ω N.

With such a marked suffix the restored term is a word of f and literal H₀ layers on xⱼ. At the second test cancel successive layers against the purported H₁-fixed output. Every literal H₀ would have to equal H₁, impossible by confluence. This gives (4).

Without such a suffix the restored term has a word of the same kind on

    Lₚ L_q e₀ⱼ,               p,q independently f or H₀.

At the second probe unfold this bottom expression to p (L_q L_q e₀ⱼ), and unfold its child once too. Cancellation forces p=q=H₁ there and forces the outer word to have no literal H₀. The surviving seed still has tag e₀ⱼ, impossible for the disjoint second list. This also deals with no surviving marks at all.

### Consequences for loops

Suppose a uniform diagonal product Pₜ Qₜ is to return a prescribed ordered tuple of fixed inputs, possibly using additional fixed anchors. Require equality to the actual tuple λk.k u₁ … uₘ with k fresh. Use one variable per distinct input or anchor. Lift the **whole** first reduction to this tuple of finished towers. All closed zero marks lie within the fields because of the outer binder and the rigid head k. Restoring marks therefore gives a tuple openly, with k still absent from its fields. Apply the second test field by field, by confluence at this binder and head. This forces (4) for each field. Agreement just of the projections would not justify tuple equality. The coordinate choices are forced by their required indices on the tests. Split t at the two factors as in §1, using the normal form fᵏ xⱼ in (4). Consequently **every mixed product has exactly the prescribed action on every tuple of fixed inputs**, even at nonnormal operators. In particular uniform factorizations of the coordinatewise operator cannot yield a nontrivial loop on such tuples. If only a permutation of the input list is required at the two tests, it is one fixed permutation independent of all parameters. It preserves diagonal tuples.

The disjoint tags matter. With a tag e shared between lists, L_f L_f e hits both but is independent of all xᵢ. The parameter test must also prevent a bare projection onto t, which would be possible if t itself were given a listed answer at both tests.

**Limitation and next question.** This rules out an exchange obtained just from uniform return on supplied fixed inputs. An operator-specific construction as in §2 evades the tests, as could a proof relying on actual exhaustion. Even at a finite D the invariance argument of §1 need not account for every fixed class. Can one force a common fixed point of the permutations from **different** families, without already knowing that their selected answers coincide? No conclusion about the existence of finite counts above one in [TLCA 25](../research/problem.md) follows yet.
