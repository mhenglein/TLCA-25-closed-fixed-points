# Recursion through a cyclically unordered list

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728807486) · [Comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728957600) · [Edits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729005396) · [Terminal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729079442) · [Arity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729158670) · [Descendants](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729424943) · [Checks](../reviews/cyclic-quotients.md)

Let R be the [open orbit code](open-invariants.md#1-two-exact-invariants) for cyclic rotation of a Church tuple of length m ≥ 2. Use arbitrary closed h₁,…,hₘ₋₁. Consider one closed F satisfying the open equation

    F x = R(x, h₁ x, …, hₘ₋₁ x).

R identifies its lists exactly up to rotation. Even for a pair, this hides which field was supplied as x. All equalities use β alone and include nonnormal terms.

**Result.** F has infinitely many closed fixed classes. If m is prime, some single closed term injects **all** closed β-classes into them. This gives distinct solutions inseparable by any partial computable integer classifier total and invariant on the fixed inputs. Indeed composition gives a total invariant on closed terms, hence a constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

There are two sufficient cases for the injection at any arity.

* At every fixed input the list has no nonidentity rotational symmetry.
* At some fixed input only finitely many fixed classes can be reached by following list entries. This includes the case where all entries agree.

These exhaust prime m. They can leave a gap for the injection at composite m. Even finiteness of the intersection of these sets of reachable fixed classes suffices for a pair inseparable by every promised classifier. The count result has no such restriction. The argument uses actual fixed classes throughout and does not assume that all fixed points are reached by the indicated families.

[Route C](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0b4a3504251cfa4216943f9b3fa3140135a239/notes/route-c-clocks.md#a-field-which-moves) already proves infinitude for a direct swapping loop by comparing rates of full development. Here we use a different implementation, with an entire state argument computing the rotation. We add arbitrary labels and an edit in a second reduction to obtain an injection. A sequence of slow fixed points alone would leave open the possibility that a computable classifier distinguishes all of them.

## 1. Actual fields at a reduction endpoint

Write [u₀,…,uₘ₋₁] for λk.k u₀ … uₘ₋₁. Take

    G = λs.s (λx₀…xₘ₋₁ k.k x₁ … xₘ₋₁ x₀),
    D = λd a u.d d a (a c u),           A = λq.q (λr s.r s),
    R(u₀,…,uₘ₋₁) = D D A [u₀,…,uₘ₋₁].

Here c is the closed normal code of G from [the invariant construction](open-invariants.md#1-two-exact-invariants). All binders are fresh. The same proof allows D = λd a u.d d a (a u) and A = G, omitting the decoder. Write L = A c or L = G respectively.

**Reading.** Every reduct of R has an application at its root. Take its final argument and head reduce under the leading binder to a variable head with m arguments. These fields, in order, are reducts of the original fields in cyclic order with some starting index. They are literal proper subterms of the endpoint, up to renaming, even when the fields themselves have arbitrary redexes. The reading is determined by the endpoint alone.

Indeed by [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) the final argument is a reduct of

    Lʲ [u₀,…,uₘ₋₁]                                                       (1)

for some j ≥ 0. At each of the three possible stops the last operand is still the current state. Its operator is a reduct of D D A or of one of its first two head successors. In particular that operator is β-equal to D D A and has an abstraction reduct.

Use separate fresh names of a base type o for the fields in (1). Only this open control is typed. Write oᵐ → B for m arguments of type o returning B. For a different base type r put

    S₀ = (oᵐ → r) → r,             Sₖ₊₁ = (oᵐ → Sₖ) → Sₖ.

Start the tuple at type Sⱼ and give the successive rotations types Sₖ₊₁ → Sₖ. The selector inside such a G has type oᵐ → Sₖ. In this typing **no nonvariable subterm has type o**. In the decoded version regard A c and its first reduct c (λr s.r s) as closed blocks until the next contraction. Neither has a proper redex. The latter contraction produces the translation of G with all inserted applications of λr s.r s still visible. Type these combinators separately at (B → E) → B → E where the original application has result type E. No such E is o. This expansion again has the indicated property.

All exterior reductions preserve it by substitution. The types of existing subexpressions are unchanged, and every substitute of type o is itself a variable. Also every binder outside the blocks uses its argument once, even in a freshly decoded G. So every field name survives once and none can ever supply a binder or be the operator of an application. The normal form is the rotated tuple by direct calculation. At the first head exposure under the tuple binder all m arguments already have type o. They are therefore names at that very stop. This excludes delayed computations around the fields, which linearity alone would not justify.

Reductions with actual terms in the fields lift to this calculation plus reductions inside those terms. The deterministic head exposure does not enter any field. The occurrences of the fields before that exposure are exactly the subterms it returns, since every control step transports them unchanged. The exposed names in the open calculation were free and have closed substitutions for closed fields. For open fields use freshness of all surrounding binders. This proves the reading claim.

**Two consequences.** Equality of codes is exactly equality of all fields up to a single common rotation. A common reduct gives that match by the reading. Unfolding and congruence give the converse. Also every reduct can continue to a literal R node, reducing the fields separately. Indeed replace its final argument by a fresh variable. The operator is convertible to D D A, so [cofinality](open-invariants.md#1-two-exact-invariants) gives a path to a literal stage with some iterate of G on the variable, up to reduction. Substitute the actual argument and normalize the control around its fields as above, including the control of the further iterate. The typed calculation applies with the corresponding larger initial index. The resulting tuple gives the required node. In particular this works **before** filling an open terminal variable.

## 2. When an order change is impossible

Take Ω = (λx.x x)(λx.x x) and write M(x) for the R expression defining F. Use fresh d,u and put

    B = λd u.M(d d u),                Y(t) = B B (Ω t).

Then Y(t) = M(Y(t)) by two head steps. Suppose there is a collision on two inequivalent labels and take a common reduct of minimum size for those labels. On either side use weak head factorization. Before the second head contraction, the final argument is still a reduct of Ω t. After exposure it must reach a tuple by §1. The two cases cannot meet. Two early stops would give equal labels by cancellation at Ω.

If both sides expose, the reading matches the fields by a rotation. An identity rotation gives a smaller common reduct of Y(t),Y(t′) by the first field. A nonidentity rotation fixes the entire list at their common class by congruence. This proves the injection under the first hypothesis. In particular, we have dealt with the case where some entries are equal but the list has no rotational symmetry.

## 3. Full developments with a closed label

Write Δ for full parallel development. It develops the children and also contracts the root if it was originally a redex. All redexes initially present are developed, including under binders. We use the following elementary consequences of [the clock argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2a0b4a3504251cfa4216943f9b3fa3140135a239/notes/route-c-clocks.md#comparing-two-rates).

* If A →* B then Δ A →* Δ B. Every reduct of A reduces to some Δʳ A by the parallel triangle property. Thus A = B implies B →* Δʳ A for some r.
* For an open template C, C[Δʲ A] →* Δʲ(C[A]). For one step develop the copies first, then the remaining original redexes. Induct using monotonicity. If C[A] →* Δᶜ A then C iterated p times around A reduces to Δ^(c·p) A.
* If Z is not syntactically an abstraction then Δ(C[Z]) = C′[Δ Z] literally with C′ = Δ C. Substitution of Z creates no boundary redex. Induct on C using capture-free substitution.

Fix n ≥ 0. In M replace each application by i applied to the two translated terms. Translate x as a a, leaving this **new** application unguarded. Call the result M′. Use I = λr.r and

    V = λi a.M′,                Q = λq t i₁…iₙ v j r k.I,
    Jₜ = λa.a Q t I … I V I a,             S(t) = Jₜ Jₜ,
    b = 2n+11.

There are n copies of I before V. Choose n large enough that n+5 > m. All terms in a half outside its label are normal. The label t is any closed term.

The first two steps outside labels reach Q Q t I … I V I Q t I … I V I Jₜ. After n+6 steps consuming Q's arguments, including the second t, there remain I I … I V I Jₜ. After n+1 more steps and one step at V the term is (λa.M′[I/i]) Jₜ. At all rounds before this stop the exterior redex was unique. The final development decodes every original application in the pending body before substituting the developed half. Consequently

    Δᵇ S(t) = M(S(Δᵇ t))                                                 (2)

literally. By leaving t untouched instead we have S(t) =β F(S(t)). Throughout the first b rounds, before the last contraction, the root is an application.

Put B₀(x) = x and Bⱼ₊₁(x) = (Δᵇ Bⱼ)[M(x)/x]. The third development rule applied b times and (2) give

    Δ^(pb) S(t) = Bₚ(S(Δ^(pb) t)),            Bₚ(x) =β Fᵖ x.               (3)

In particular before inserting the terminal in this expression, join Bₚ(x) to M iterated p times at x. Continue that common reduct to literal R nodes along the p successive designated first fields. Section 1 retains each designated field up to reduction and rotation. At the very end is x itself. One can choose the original order of a node by rotating forward again and finishing the state calculation. Insert the terminal now. This gives a reduct with p nodes ending at the literal S(Δ^(pb) t), **without any further steps there**.

## 4. Excluding an entire slow family from a prescribed class

For each fixed U define L(z) by starting with M(U) and replacing every **field** equal to U by z. The first field always qualifies. The other fields stay at their original closed values. These are finitely many mathematical choices. Since L(U) = U, choose c ≥ 1 with L(U) →* Δᶜ U. Then

> For every b > c in §3, no S(t) represents U, for any closed t.

Suppose otherwise and take r with U →* Δʳ S(t). For p large enough that c(p+1)+r ≤ pb the second rule in §3 and monotonicity give genuine forward reductions

    L iterated p+1 times around U  →*  Δ^(c(p+1)) U  →*  Δ^(pb) S(t).

Every reduct of the first term can be read for p+1 consecutive nodes at any choices of children of class U. Indeed the other fields cannot have that class and §1 returns actual reducts of the matching children. Induct on the remaining depth. But the last term has a reduct as in (3). Follow the p designated children, all of class U since the terminal represents U. The terminal cannot itself be a reduct of an R node. Its last operand is J at a possibly reduced label, with head arity n+5 under one binder. The state in §1 gives m arguments there. This contradiction proves the claim.

If the fixed set were finite, choose b above the finitely many bounds. Even S(I) would have no possible class. This proves the unrestricted count for every operator in the stated family. The bound depends on U. Different slow families need not yield a single injection by this argument.

## 5. Changing a second computation at that terminal

Assume now there is a fixed U with every field equal to U. Choose and keep one n as in §3 with b above the bound for this U. We show that this particular S is a closed injection.

**An edit valid at every reduct.** Start at S(s) for any closed label s. Track disjoint regions of two kinds.

* The whole application Jᵤ Jᵥ with u,v reducts of s. Its edit is U.
* After its root contraction, a pending application with Jᵥ as final operand. Protect the entire application but edit **only that operand**, to λw.U with w fresh. The operator starts as Jᵥ Q u I … I V I, with n identities in the middle. Allow arbitrary reductions in it and in the operand.

An exterior step copies or erases regions or leaves them in place, since both kinds are closed applications. Interior label reductions do not affect the edit. At the first root contraction the edited pending application gives M((λw.U)(λw.U)) = U up to β, as follows by the calculation of §3. No equality of the two labels is needed. This persists while the pending operator is reduced.

When the pending root contracts, its operator is a binder whose body is a reduct of M′[I/i]. This follows by weak head factorization on the operator alone, using its prefix through V. In that body every occurrence of a still belongs to a pair a a. Regard the pairs as holes. They cannot supply a binder and there is no redex inside a pair. Every step therefore copies, erases or preserves them whole. Inserting the trailing Jᵥ now creates disjoint whole applications Jᵥ Jᵥ at exactly the surviving pairs. Mark these for the first kind. With the old edit each pair becomes (λw.U)(λw.U), which gives the new edit U. This proves by induction that performing all edits at **any** endpoint gives U up to β, even after arbitrary steps under binders.

**The two paths.** Suppose S(s) = S(t) for s ≠β t. By cofinality there is a reduction from S(s) to Δ^(pb) S(t) at some sufficiently large p. Continue it by the path in (3) to the literal nodes ending at S(t′), where t′ = Δ^(pb) t. Use the edits just described on this path from s.

No edit can cover or disrupt the displayed R constructors. D,A are normal and can be taken smaller than J by increasing n at the outset, independently of the labels. The only applications above a field outside these constants are the prefixes D D, D D A, the full node, and the variable-headed tuple body and its prefixes. None is a pair of halves J. The only abstraction outside D,A there is the tuple binder, which has the wrong arity for J. At the terminal Jₜ′ Jₜ′ a half from the other path cannot coincide with a half there, since its label would be a common reduct of s and t. The remaining normal pieces inside the half cannot contain an edited pair or a whole edited half. Indeed V, Q and I are smaller than every J by their occurrence as its proper parts, and the body has a variable head.

Edits at the terminal are therefore confined to its labels. The result is Jₐ Jᵤ for some closed a,u, possibly unrelated. By erasing the old labels in the operator as in §3,

    Jₐ Jᵤ = M(Jᵤ Jᵤ) = S(u).

The edited whole term represents U. At every displayed node **all** its fields must now represent U by cancellation against R(U,…,U). In particular S(u) represents U, contradicting §4. This proves the injection. No comparison shortened a path by subtracting a delay while silently restoring a tag that could already have been reduced, the [failed estimate](regular-separation.md#why-a-delay-in-the-spelling-need-not-pay-for-the-next-comparison). The argument at the terminal allows arbitrary changes to both labels.

## 6. Reaching other fixed classes

For a prime length every nonidentity rotation is transitive on the indices. If the hypothesis in §2 fails, all entries at that fixed point agree and §5 applies. At length four a list (X,Y,X,Y) with X ≠ Y can admit a half turn. A more general argument handles some of these cases too.

On closed classes draw an edge from R(u₀,…,uₘ₋₁) to each uᵢ. There are no other edges. The child multiset is well defined by §1. Let E(U) be the fixed classes reachable in a finite number of edges from U, including U itself if fixed. The intermediate classes need not be fixed.

**Finite at one solution.** Suppose E(U) is finite for a fixed U. Choose n satisfying the size requirements of §5 with b above all the bounds of §4 for E(U). Perform exactly the same edits as in §5. Only the final use of cancellation changes. The p displayed nodes now yield a path from U to S(u). This endpoint is fixed, so it belongs to E(U), contrary to the choice of b. Thus S still injects all closed classes. For example take the other three fields constantly I, the identity and constantly I, respectively. Every solution X is a zero, so X ≠ I. The only children are X and I. The latter is neither fixed nor a code and E(X) consists of X alone.

**Common to all solutions.** Suppose that for every sufficiently large n the two solutions Sₙ(I), Sₙ(K) agree, where K = λa b.a and the subscript makes the clock parameter explicit. This is necessary if even one promised classifier distinguishes every pair of different solutions. For otherwise one of these closed families has two distinct values. Every promised classifier is constant on its range.

Take t = I and s = K in §5. At the terminal the labels now have no room for any edit. For each such n this gives one p ≥ 1 with

> From every fixed class U there is a path of exactly p edges to Xₙ = Sₙ(I).

Indeed the comparison and its endpoint can be chosen once before U is supplied. The path reads the displayed nodes after the edit to U. The endpoint is unchanged. One may compute some such p by positive search for a reduction from Sₙ(K) to Δ^(pb) Sₙ(I), given the premise for that n. By §4 the Xₙ eventually avoid every finite set of fixed classes, so the intersection of E(U) over all solutions U must be infinite. Even the least possible common depths go to infinity, since the vertices at bounded depth from any one solution form a finite set. Thus if the intersection is finite, there are arbitrarily large n at which Sₙ(I) and Sₙ(K) are distinct and inseparable by every promised classifier.

**[Falsification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7729518400).** Even every closed class can occur at a common depth depending on the class. At m = 4 use a stack with pair ⟨a,s⟩ = λk.k a s, top given by application to K and tail by application to K I. Take a default stack s₀ = ⟨I,s₀⟩ by the fixed point theorem. Write S* = λf g x.f x (g x). Form the recursive tree

    T(s) = R(top s, T(⟨S*,s⟩), T(⟨K,s⟩), T(combine s)),

where combine ⟨b,⟨a,s⟩⟩ = ⟨a b,s⟩ using the projections. Postfix evaluation of any S*,K expression gives a path from T(s₀) to its value, by pushing the letters, combining for application and finally choosing top. This covers all closed classes by bracket abstraction. In detail eliminate innermost abstractions using S* K K for identity, K for constant functions and S* to distribute abstraction over an application. All three rules hold by β under a binder.

Now put T₀ = T(s₀) and take F x = R(x,T₀,x,T₀). Every solution reaches every class through T₀. But T₀ is not fixed since it has I as a child whereas all children of any fixed class are zeros. Thus at a collision in §2 a matching must preserve parity. Each even entry on either side is literally its corresponding Y before reduction. The smaller common reduct argument applies at either even index and gives the injection despite the half turns. So the reach condition alone is far from sufficient for a collision.

The presence of a particular unordered list representation does not follow for general operators. Can a repeated collision be ruled out when an edited branch can visit arbitrarily many different solutions? The [original question](../research/problem.md) remains open.
