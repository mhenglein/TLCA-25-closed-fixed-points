# The fresh link leaves infinitely many fixed points

28 December 2026 · [Plan](fresh-plan.md) · [Full Lean input](Fresh12.md) · [Limits](fresh-limits.md) · [Review](../../reviews/moves28/fresh.md) · [Replay](fresh-replay.md)

All equalities between terms below are β-conversion on finite untyped terms. A displayed λ is part of the term. In particular no argument uses η.

## Result

Let L(z,a,x) be the body of the [C021 list](../../research/claims/C021.md) with fields (I,I,λ_.z,a) and payload x. Use the literal row, including its initial λ. The new name a can occur free in this expression. Define

    δ = λx.x x                         Ω = δ δ
    W(z,x) = λa.Ω a L(z,a,x)           P(z) = λa.Ω a L(z,a,a)
    S = λs.P(s s)                      A = S S
    F = λx.W(A,x).

The same a occurs as the list's initial index and as the seed of P. Its occurrence in the body of W is disjoint from the free names of z and x.

* A is fixed for F. For every closed z, W(z,x) = W(z,y) iff x = y, for all closed x and y.
* A closed supplier maps **all** closed β-classes injectively to fixed points of F different from A. Hence the total count for F is ℵ₀.
* For **any** closed J a modified anchor Aⱼ and operator Fⱼ exist with Fⱼ(x) = W(J Aⱼ,J x). Its kernel on closed terms is exactly that of J. This last result asserts no count for arbitrary J.

The first two results settle this proposed simple example. The last separates control of the open link from the question of which additional closed payloads to identify.

## 1. The link and the kernel

In the open expression, the first two printed endpoints are I a and I ((λ_.z) a). The actual β-paths through the row give L(z,a,a) = L(z,a,z). See `Loom.pairPrint` and `link`. Thus A reduces at the head to P(A), and P(A) = W(A,A).

Suppose W(z,x) = W(z,y). Apply both sides to z and cancel the two unchanging applications headed by Ω using Church–Rosser. In the two remaining lists the printed terms at **every** index equal z. Looking from the left, x must equal y or z. Looking from the right, y must equal x or z. The two disjunctions give x = y. Congruence proves the converse. This uses a single specialization of a possible only after both sides have been given the **same** z. No reconstruction of a bound variable from an observation is needed.

## 2. A closed family

For fixed z use the finite expressions

    R_z = λr a t.Ω a L(z,a,λb.r r b t)
    V(z,t) = λa.R_z R_z a t.

The indicated three head steps inside the binder give V(z,t) = W(z,V(z,t)). Use the closed supplier λt.V(A,t). It remains to separate these terms, even though all their heads and all their successive recursive equations agree.

The descent measures the number of application nodes in a common reduct. Variables cost zero and λ carries no extra charge. Substituting I at an opened binder therefore preserves the measure. The [two-list argument](TwoLook.md) can be used after that substitution, with a strengthened strict estimate already at the list body. At a visible argument the containing application supplies strictness. In all recursive cases an application is removed before recursion. See `bsizeSub`, `readOp2`, `compare2` and `closedTwoListLook`.

## 3. What can meet

Start with any reduct of V(z,t). Its λ persists. Open it at I. The result is a reduct of R_z R_z I t, at exactly the old measure. Factor its first steps.

* If the last substitution has not happened, the result is h t′ with t reducing to t′. Also h Ω equals Ω I applied to a λ. Therefore h cannot literally be Ω b, since Ω would then have to equal a λ. Such a pending form cannot agree with the exposed case below. If both sides are pending, their last arguments give t = u.
* Otherwise the reduct has the form Ω b p, where p is a reduct of L(z,I,V(z,t)). In a comparison with another exposed list that has the same fields and seed y, the two-list argument supplies a strictly smaller common reduct of V(z,t) and either y or a literal endpoint on the right.

The first kind of endpoint equals I. This is impossible since applying V(z,t) to I exposes Ω with two arguments and applying I to I gives a λ. The second kind is literally I ((λ_.z) j) for some index j. Its common reduct with V(z,t) is a λ. Both wrapper applications must therefore have fired on the head path. Factorization gives a reduction from the written z to that **same** endpoint. Mere convertibility to z would not give the needed size estimate. This is `rightLiteral`.

## 4. Two descents

If V(A,t) and A have a common reduct, that reduct is a λ. So the head step S S to P(A) is forced on the right. Opening at I gives the exposed shape with seed I. The pending case is impossible. The seed I and every first-kind print are impossible. A second-kind print gives a smaller common reduct of V(A,t) and A. This contradiction proves `noFirst`.

More generally if V(z,t) differs from z, a common reduct with V(z,u) forces t = u. Two pending last arguments give this directly. In the exposed case a print would imply an equality already excluded. The other seed gives the same problem on a strictly smaller common reduct. Apply this to z = A and compose with the supplier. The sequence of arguments `witness i` consists of pairwise distinct closed normal forms. The declarations `witnesses` and `infinitely` check the separation and fixedness. Countability from finite syntax supplies the matching upper bound.

## 5. A second program

Let Aⱼ be the ordinary Curry point of λs.P(J s). Define Fⱼ = λx.W(J Aⱼ,J x). Then Aⱼ = P(J Aⱼ) = W(J Aⱼ,J Aⱼ), so Aⱼ is fixed. Section 1 applied at z = J Aⱼ gives exactly

    Fⱼ x = Fⱼ y   iff   J x = J y.

For J the [closed list classifier](../../formal/FrontierResearch/Links.lean), this relation is exactly the least equivalence generated by β and its listed pairs. There is no implicit closure under arbitrary term contexts. The Lean input uses `Links.kernel` in `innerList`. For two solutions x and y, equality is also equivalent to J x = J y.

The descent in §4 does **not** automatically cross the new J. After opening the outer layer one can be left with a comparison of J x and J Aⱼ. A list can match a printed endpoint on either side. The [next question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8168073431) asks whether a literal second list can name the recursive family in the very equation it defines, separate it from the fresh anchor and account for all other solutions. The global problem remains open.
