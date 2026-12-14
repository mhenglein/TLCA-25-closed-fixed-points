# Attaching every tagged call to one anchor

14 December 2026 · [A134](../research/approaches/A134.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7706894751) · [Numbering](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7706915370) · [Review](../reviews/A134.md)

## 1. What can be imposed together

There is a closed [C016](../research/claims/C016.md) classifier at n = 1 with its exact label kernel, two readers U,V correct on every datum, and the following properties for reversal after these readers.

* Exactly two classes of data are fixed. The diagonal anchor A and the transposition anchor B are distinct.
* All [A132](returned-arguments.md#4-the-cost-of-two-readers) tagged calls with these readers give A, even with arbitrary divergent tags. In particular A's label satisfies [the persistence conclusion](returned-arguments.md#what-one-fixed-label-must-contain).
* All programs passing [the two A108 tests](closed-choices.md#1-which-programs-agree) choose A at the operator F defined below. This includes every pointwise fixed-point choice.
* Infinitely many fixed classes lie outside both the data and the components of **all** productive specializations. The first reader gives a label exactly on the data.
* Just two [A118 tests](finite-interpolation.md#1-result) exclude every proposed closed return to this same data set, even with new readers.

These assertions concern one construction. In particular the last conclusion limits its use for interpolation. The original [count problem](../research/problem.md) remains open.

## 2. The terms

Use pure untyped λβ on finite terms. Write = for conversion up to bound renaming and →* for reduction. All inputs are closed except for the explicitly indicated variables. Put

    I = λx.x,   δ = λx.x x,   Ω = δ δ,
    eᵢ = λx.x(x(…x)) with i+1 copies of x,
    ⟨x,y⟩ = λz.z x y,      Bⱼ(x) = ⟨x,eⱼ⟩,
    w(x) = λz.z x,         W = λu a b.w(u u b a),
    T(a,b) = W W a b,      L = λx.w(x).

Thus T(a,b) →* w(T(b,a)), and L reverses T's two recoverable slots. For p = (u,v), write p* = (v,u). Let E identify all diagonals, separately identify (I,δ) and (δ,I), and otherwise use coordinatewise equality. Use [the C021 literal classifier](literal-return.md#2-one-closed-classifier) J with the list below. Its output J(t) means the actual abstraction after the input substitution. Define

    D(p) = B₀(⟨u,v⟩),     c(p) = J(D(p)),     Z(p) = T(c(p),c(p*)),
    C x = J(B₀(x)),       U x = J(B₁(x)),     V x = J(B₂(x)),
    b(x) = w(T(J(B₁(x)),J(B₂(x)))),          F = λx.b(x),
    H = λr t.b(r r t),    Y(t) = H H t.

Take U,V as closed abstractions with the displayed actions. Inside b, insert the literal J bodies, also when x is an expression with variables. In particular F X = T(V X,U X) by reversing once. The data are all terms convertible to some Z(p). Put A = Z(I,I) and B = Z(I,δ).

Call P passing when for each g in {Ω,Ω Ω} there is some n > 0 with gⁿ(P g) = P g. Different n are allowed. A term p(f) in just one free variable is productive when it exposes arbitrarily long sequences of unary f heads. By [A108](closed-choices.md#2-why-the-tests-can-be-repeated), if P passes then P f is productive. It takes weak-head steps to f q(f) with λf.q(f) passing. Peeling also preserves productivity without the passing hypothesis.

## 3. The list and its literal stops

Use the following pairs of endpoints as links. Each row involving j uses the two separate cases j = 1,2.

| Left | Right | Parameters |
| --- | --- | --- |
| D(u,u) | D(I,I) | every u |
| D(I,δ) | D(δ,I) | none |
| B₁(Z(p)) | D(p) | every p |
| B₂(Z(p*)) | D(p) | every p |
| Bⱼ(Y(t)) | D(I,I) | every t |
| Bⱼ(P F) | D(I,I) | every passing P |

The last two rows have diagonal assignments. The first four have their [original assignments](literal-return.md#2-one-closed-classifier), including p for the left term in row four. Every link has E-related assignments. The A108 tests involve no F.

Here are details of the ordinary existence proof. Use the [literal dispatcher](literal-return.md#why-the-list-has-the-required-literal-reductions) with eight link types, two directions and two sides. Use the residue modulo 32 to select an endpoint and the quotient for its parameters. Repeat every parameter code unboundedly, for instance by taking one projection of a numerical pairing. Decode terms and pairs as there. For passing programs use the [A108 enumeration](../formal/FrontierResearch/ClosedChoices/List.lean) on the parameter, choosing a passing default for failed certificates. Equivalently enumerate finite syntax codes with two positive periods and two finite derivations witnessing the tests. Checking those certificates is decidable. A Turing fixed-point combinator supplies a default. Decoding may return an expression convertible to the program. The decoder expression itself then passes. No productivity decision is used.

In the body of the dispatcher, write each of the 32 literal endpoint templates with the free enumerator variable in every occurrence of J, including those inside F and H. The unrun decoder applied to the numerical expression is part of the template. In particular a passing endpoint has payload literally of the form P F with this decoder term for P. It is productive after replacing F by free f. The fixed point of the dispatcher is obtained as in the linked construction by Θ applied to its two-argument body, with Θ = (λr y.y (r r y))(λr y.y (r r y)). Replacing the enumerator variable by that very self-application gives the printed syntax.

The selector applied to fresh placeholders reaches the appropriate placeholder by weak-head steps, by confluence with the variable and weak-head factorization. Substitute the branches, each of which abstracts an ignored final argument before its literal endpoint. Keep the original numerical expression last until that contraction. This proves the required dichotomy at **any** reduct of a list program. Either an application remains with last argument convertible to the address numeral or the term is a reduct of the assigned literal tag. Distinct addresses are distinct normal Church numerals, all different from I. The arithmetic and selection only have to work on these inputs. For coverage, the full link at each desired row is obtained up to β by choosing a parameter code. Coverage alone would not justify the dichotomy.

The [positive link calculation](../formal/FrontierResearch/LiteralReturn/Kernel.lean) equates J on the two sides of each link. This gives preservation of E and both data equations. For X = Y(t) and X = P F for every passing P we get U X = V X = c(I,I), so F X = A. Now Y(t) →* b(Y(t)) and hence Y(t) = A. For P, use the passing tail from §2. Then P F = F ((λf.q(f)) F) = A. It is important that the link was available on the **tail** too. These computations use no negative information about the kernel.

## 4. A condition on pending applications

Let S consist of all Y(t) and all p(F) with p(f) productive. The following test on a closed operator M uses only its closed applications.

    M Ω has no abstraction reduct,  or  for every y there exists z with M y = b(z).   (1)

Every reduct of any X in S is either an application whose operator passes (1), or a reduct of b(X′) for another X′ in S. For Y(t), take the two head steps up to b(Y(t)). At an earlier application stop the operator is convertible to H H, which satisfies the second alternative. This includes stops reached by reducing under the two pending binders.

For p(F), specialize the weak-head path p(f) →* f q(f). At a stop M(f) N(f) along that path the remaining steps still lead to f q(f). Apply M(f) to a fresh variable y. The open computation either exposes y with some arguments, possibly none, or exposes f with exactly one argument. Indeed, lift the remaining steps through the substitution of N(f) for y up to the first use of that substitution as operator. If no such use occurs, the result before substitution can also be y or y applied to one argument when the substitution itself provided the final head. Otherwise the displayed f was already present. This is [Unary.pull](../formal/FrontierResearch/AnchoredTags/Unary.lean). In the y case put y = Ω and f = F. A spine headed by Ω has no abstraction reduct. In the other case every y gives F applied to an argument. This proves (1) at the specialized stop. The alternative survives reductions of the operator by confluence. Factor the reduction at its actual endpoint. The part below an application head only reduces its operator and argument. At the last application F q(F) the operator F passes (1) too. Crossing its root gives b(q(F)). This proves the dichotomy.

No W W a passes (1). At Ω it reaches a wrapper. At I its second slot is I, whereas b(z) has second slot J(B₁(z)). No J-output converts to I, since under its binder the stage never reduces to a variable. This uses [slot recovery](../formal/FrontierResearch/Slots.lean). Therefore a reduct of X in S meeting a reduct of Z(p) must be past the outer application stops on both sides. One exposed wrapper cannot meet a pending application, and in the pending case on the data side the operator is convertible to W W c(p). When both are exposed, we have actual reductions from

    w(T(J(B₁(X′)),J(B₂(X′))))      and      w(T(c(p*),c(p)))

to the same endpoint. Strip the wrapper and follow the first slot. There is a strictly smaller actual common reduct of J(B₁(X′)) and c(p*).

## 5. Separation and the first reader

[Prove reflection](../formal/FrontierResearch/AnchoredTags/Table.lean) by induction on the size of the actual common reduct of two J-outputs. Inputs in the induction may be raw D(p), assigned p, or Bⱼ(X) for positive j and X in S, assigned (I,I). The conclusion is E-equivalence of the assignments. In [the extracted C021 chain](../formal/FrontierResearch/Links.lean), also assign every literal list program the pair from §3. These names agree on equal syntax by projection, the tag numbers and address uniqueness. Links preserve E. It remains to compare sources at strictly smaller common reducts.

An unfinished list program can meet only another unfinished one of the same address. For exposed tags project the outer Church pair. The numbers coincide. Raw pairs agree coordinatewise by another projection. Two extra tags have diagonal assignments. For two data payloads Z(p),Z(q) read a smaller comparison of the first slots and apply induction. In tag 2 reverse both assignments, which preserves E. For an extra payload and a datum use §4 and induction to put the datum's reversed pair in the diagonal class. Its forward pair belongs there too. These are all cases. The descent uses the actual unreplaced X′ in S. Replacing an extra payload by its already proved value A at the outset would give no bound on the size after confluence.

Thus c realizes E exactly. Since F agrees with L on the data, Z(p) is fixed precisely if p E p*. These are exactly the two stated blocks. Slot recovery distinguishes A and B.

Suppose U X is a label c(p). Compare J(B₁(X)) and J(D(p)). In the chain the initial tag is an abstraction, distinct from the final tag and from every literal program. The first nontrivial edge is a smaller join. It cannot join the raw tag, by the tag numbers. A printed program meeting B₁(X) must expose a tag of kind 1. All such printed payloads are data up to conversion by §3, so projection puts X in the data. Conversely the prescribed data equations hold. This proves both [the first-reader assertion](../formal/FrontierResearch/AnchoredTags/Image.lean) and that the two readers give labels from a common pair in opposite orders precisely on the data.

With these same readers the A132 calls written with unreduced reader applications convert to Y(t) by contracting inside the recursive half. Both readers distinguish the two anchors. Hence [A132 §§5–6](returned-arguments.md#5-comparing-histories-at-an-anchor) apply directly. For any finite collection of t, the one label c(I,I) has a reduct all of whose further reducts contain, for each t, a closed application in A's class ending in a reduct of t. No increasing sequence of different readers is needed here.

## 6. Infinitely many fixed points outside the data

Use one indirect slot and one literal reader. Define

    s(h) = λu.u h,
    K = λd z.T(z (λh.V (d d s(h))), J(B₁(d d z))),
    R = K K,       Xᵢ = R s(eᵢ).

Unfolding R at z takes two head steps to the raw slot pair

    T(z (λh.V (R s(h))), J(B₁(R z))).                                      (2)

At s(eᵢ) the first slot converts to V Xᵢ and the second is literally J(B₁(Xᵢ)). Thus every Xᵢ is fixed. The operator R fails (1) since R Ω reaches a wrapper and R (λu.I) has first slot I. It also differs from every W W a since R I has a J-output as second slot. All three facts follow without exactness.

Fix i. The rivals are the data in their literal Z form, all of S and all Xⱼ with j different from i. Suppose Xᵢ and some rival have a common reduct of smallest size over all rivals. On the left a stop before (2) has operator convertible to R and last argument convertible to s(eᵢ). This cannot meet any slot pair, by the operator comparison or the wrapper. It cannot meet a pending stop from S by (1). At a pending stop of Xⱼ, the final arguments would give s(eᵢ) = s(eⱼ), hence i = j by applying to I. These exclusions also show that Xᵢ is syntactically different from each rival.

After (2), a pending stop of Xⱼ is impossible by the same comparison with a slot pair. A pending stop from S is impossible because no W W a satisfies (1). For an exposed b(X′) from S use the reduction from T(J(B₂(X′)),J(B₁(X′))) to that exact term. Thus on both sides we have literal slot pairs reducing to the common endpoint. Reading the **second** slots gives a smaller common reduct of J(B₁(Xᵢ)) with either a raw label or J(B₁(X′)) for a rival X′.

Take the first nontrivial edge again. A join with the raw tag is impossible. A join with the opposite kind-1 tag gives a smaller meeting with that rival. A join to a printed program gives a smaller meeting with a datum or a member of S. All contradict minimality. This proves [disjointness](../formal/FrontierResearch/AnchoredTags/Escape.lean). Every forward iterate of p(F) for productive p is another productive specialization. Since Xᵢ is fixed, even allowing different iterate counts on the two sides cannot bring them together. There are countably infinitely many fixed classes by countability of finite syntax.

## 7. Two inputs exclude even a different return

This is an ordinary proof. It uses the [adaptive matches](literal-return.md#6-more-links-even-for-infinitely-many-inputs) with **one indicator for both comparisons**. Let k = λx y.x, k′ = λx y.y, π(x) = (x k,x k′). A closed Q passes at x if Q x belongs to the data and Q fixes Z(π(x)). Define

    p = π(Ω),      a = t k,       a′ = t k′,       M = T(a,a′),       q = π(M),

where t will be chosen below. We exclude any common Q passing at Ω and M. This is optimal in the number of tests since a constant map to Z(π(x)) passes at x.

The two coordinates of p are unequal and have no abstraction reduct. Their only reducts are themselves. In particular p is in neither exceptional block. Also M k′ = I by one unfolding, so q is outside the E-class of p for every t.

### Choosing the test

For r = p and r = q separately use matched reducts, denoted ≈ᵣ. The match is structural on identical variables, applications and binders. A mark may instead match two whole slot shapes with positions convertible to

    (a,a′)    and    (c(r),c(r*)),

allowing column exchange and simultaneous reversal. Positions must be closed and follow the slots even under pending binders. The [replay proof](general-return.md#choosing-the-two-hidden-arguments) applies to any fixed t, including one containing the classifier. It gives a symmetric c.e. relation stable under conversion of either source. It requires no transitivity. If M = Z(r), slot recovery identifies the two columns componentwise, so ≈ᵣ implies conversion.

Use the [same totalizer and recursion theorem](general-return.md#choosing-the-two-hidden-arguments) to search on the code of t. For either r, search for a **last-two-row** endpoint of §3 with payload X matching Z(p) by ≈ᵣ at kind 1 or Z(p*) by ≈ᵣ at kind 2. On success return the Church pair ⟨c(r),c(r*)⟩. Also search for a binder reduct of t and return Ω on that event. Use a fixed rule for ties. All expressions, including q and the response at q, are computable from the finite code used by the search. There is no evaluation of t in forming q.

The first response would give M = Z(r) and make the very match that triggered it a conversion. But X = A by §3, and neither Z(p) nor Z(p*) equals A by §5. The second response is impossible by confluence. Thus neither event occurs. In particular a,a′ have no abstraction reduct.

### Reading the same class twice

For **each** r use the indicator h(s) of s E p. Then

    c(s) ≈ᵣ c(s′)    implies    h(s) = h(s′).                               (3)

Here are the checks for the [stage comparison](literal-return.md#3-the-kernel-and-the-test-for-all-return-maps) and [its extra endpoint case](literal-return.md#6-more-links-even-for-infinitely-many-inputs).

* Neither Ω k nor Ω k′ has a subterm of slot shape. In particular δ is normal, Ω cannot reach a binder and the same holds after application of a selector. Since these terms reduce only to themselves, matching one of them up to reduction implies conversion to that term. Thus h is unchanged by matched coordinate changes. No such claim is needed for q.
* In the stage comparison give the raw tags and literal list programs weight h of their assigned pair. Link weights agree. As in the cited descent, an outer stage cannot be marked, its visible last argument has a free head variable and a pending operator opens to a stage incompatible with the body of a wrapper. The smaller left-size comparisons of list stops retain the address test. At a mark between unfinished programs one last argument would have to convert to a or a′, impossible for a numeral. A pending program cannot match an exposed Church pair.
* Project two exposed pairs to the same tag number. For raw tags the preceding coordinate check suffices. Between original data tags of that kind, no whole-slot mark can intervene since one column would have to convert to a pair of zeros and both data slots are J-outputs. Under a pending binder a bare variable is not a closed position. Thus one gets the smaller comparison of the **appropriate** slot, the first at kind 1 and the second at kind 2. Both extra weights are zero. In a mixed comparison with unequal weights the original tag's assigned pair must be E-related to p. The extra payload would therefore give one of the forbidden matched comparisons above.

These checks give (3) by the same induction on the left size. In particular we never reverse just the assignment p while retaining its indicator.

If Q passed at Ω, then Q Ω would be a slot pair. By [uniform splitting](../formal/FrontierResearch/Slots.lean) there would be closed G,H with Q x = T(G x,H x) on all closed inputs. If Q also passed at M, slot recovery would give

    G Z(p) = c(p),       G Z(q) = c(q),       G M = c(s) for some s.

But M ≈ᵣ Z(r) for each r. Apply G and use (3). This gives h(s) = h(p) = 1 and h(s) = h(q) = 0. This contradiction excludes the pair, hence every retraction and every A118 representative for this classifier. By [A101's two-zero argument](../research/approaches/A101.md#passing-pairs-of-zeros) there is also a failing pair of zeros.

### A necessary condition for larger lists

Let xᵢ be Ω followed by i arguments I. The same two-input test works starting from any xᵢ in place of Ω. Indeed the coordinates of π(xᵢ) still have only trivial reductions, contain no slot shape, and have different final selectors. For uniform splitting at a zero z, take a joint reduct of Q z and a slot pair and finish pending binders as in [Slots.openSlots](../formal/FrontierResearch/Slots.lean). In the resulting syntax, wrappers around a raw T, any surviving mark for a reduct of z is inside an entry. All closed subterms outside the entries have abstraction reducts. In particular W is normal, W W and W W a reach binders, and a variable-headed prefix of a wrapper body is open. No marked zero can supply a head contraction. Replaying with a variable in place of z thus gives an open slot pair by removing wrappers with the required reversals.

Consider more generally an exact list with the same three tags, address discipline and old data endpoints. Allow any c.e. extras B₁(X), B₂(X) assigned pairs s and linked to D(s). If no extra assignment meets the E-class of p = π(xᵢ), the proof still applies. In fact X = Z(p) in kind 1 or X = Z(p*) in kind 2 would give c(s) = c(p) by the link and data equation, contrary to exactness. This is exactly the exclusion used at activation. Thus even passing **all pairs** forces extra assignments in each of these infinitely many distinct, nonexceptional classes. No conclusion about arbitrary classifiers follows from this condition.

## 8. Next question

The size induction works whenever additional payloads continue in an assigned family after one wrapper and their pending operators avoid W W with one argument supplied. For the unary family we obtained the stronger test (1). The escape deliberately violates that test. Can both readers be allowed to compute their slots indirectly, with a verifiable condition still forcing smaller comparisons, so that **every** closed fixed point outside the two anchors would enter an assigned family? The two-input argument also shows a limitation of trying to use only additional diagonal answers for finite interpolation. Neither argument applies to an arbitrary closed operator.
