# Surjections on all fixed classes

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861861292) · [Two tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861892533) · [Finite lists](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861927960) · [Finite factor](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7861944682) · [Review and replay](../reviews/self-fibres.md)

Use finite untyped λ-terms modulo pure β, including divergent terms. Inputs are closed except at specified free variables. Write Λ for the closed classes, S(F) for the fixed classes of F, and Fⁿ for iteration, with F⁰ the identity. A zero is a term with no abstraction reduct.

A surjection of a set onto itself with a collision would prove it infinite. Can we build one on S(F) from F and two different fixed points? **No single λ program can do this in general.** Even just requiring the surjection at two explicit operators forces the program to be a power of F, openly in the operator, the two points and the input. On fixed inputs this acts as the identity. One of the tests already excludes a collision for *any* closed program selected after seeing that operator.

There is a further restriction using **actual finite exhaustion**. If S(F) is finite, a uniform surjection of S(F) × S(P) onto itself, with P varying, must leave the P coordinate unchanged on solutions and give a permutation on each remaining fibre. In a λ program the P coordinate must even be a power of P on arbitrary inputs in that coordinate. This gives a sufficient test for infinitude. We have no way to force a violation from two arbitrary fixed points. [The original spectrum](../research/problem.md) remains **open**.

## 1. How a split equation gives an actual surjection

Let F,R,B be closed with the following laws on all closed inputs.

    F x = B (R x) x,                 R (B v x) = F v.                      (1)

Then R sends S(F) onto S(F), and its fibre over v in S(F) is exactly S(B v). Indeed at x fixed by F, applying R gives R x = F(R x). If x is fixed by B v and v is fixed by F, then R x = v and hence F x = x. Conversely use the first equation at any fixed x with R x = v. Every row has a solution by self-application, uniformly in v. Thus a second solution in even one such row would suffice for infinitude. The same calculation with G in place of F on the right of the second law gives fibres over S(G), the triangular count used in [C027](../research/claims/C027.md). Commutation alone would be inadequate. A constant map to a fixed point commutes with F and can miss other fixed points.

A real collision can occur even when **all fixed classes have the same Böhm tree**. Take Church pairing ⟨u,v⟩ = λs.s u v with fresh s and projections L,T. For arbitrary closed A choose H by self-application so that

    H x = ⟨A(L x), H(T x)⟩,            B v x = ⟨A(L x), H v⟩.

Here R = T satisfies (1) with F = H. Each fixed class is exactly a pair with first member in S(A) and second member in S(H), and every such pair works. Thus deletion of the first member gives a surjection with every fibre in bijection with S(A). For A = Ω = (λu.u u)(λu.u u), every A-fixed point is a zero by the fixed equation. There are infinitely many by §2. Every H-fixed point therefore has the infinite rightward tree of pairs with all first fields unsolvable. Only the finite one-step decomposition is used for the bijection. We have made no inference of β-equality from equality of infinite trees.

## 2. Two rigid operators

Use a closed zero p having cofinal reducts with no proper closed zero subterm. That is, every reduct can be further reduced to one of these stages. Examples are

    C = λa u.u c u,                    p = C c C

for arbitrary closed normal tags c. Such p have a two-step cycle, with no other redex, and different c give inequivalent p. Another example is Ω. More generally we use the [clean waiting programs](binder-return.md#a-waiting-program-with-a-specified-failure-path) in §5. A zero cancels its argument by confluence. Also p cannot be periodic for its own action since p = pʳ p with positive r would give a proper closed zero in a cofinal stage.

For d ≥ 1 and a closed normal t define

    D = λa u.pᵈ(u t u),                X(d,t) = D t D.

These are zeros. They unfold to pᵈ X(d,t). The classes of pⁱ X(d,t) agree for the same d exactly at equal tags and congruent i modulo d. Different d give disjoint orbits. In particular the least period is d.

Here are the reduction details. First replace the displayed copies of p by a fresh variable. An exterior path lifts because no copy supplies an abstraction, and internal reductions of a copy can be skipped. With the variable in place the only possible contractions starting at a call are the application of D to the tag and the subsequent application of the resulting binder to D. They can be completed to a whole number of unfoldings. Restore the finitely many surviving copies of p and advance them to cofinal stages, using confluence for any reductions already taken inside them. Thus cofinally the form consists of a string of p operators over a fresh setup D t D, with independent stages of p allowed. No enclosing application of a p ever contracts. At a common reduct finish one such path. On the other path the count of exposed p's is forced by the first application whose left child admits a binder. Its right child is D up to work inside the p copies. The subterm u t u there recovers the tag even at the intermediate setup, and the prefix length differs from the initial one by a multiple of d on each side. This proves the same-d assertion, then least period and disjointness for different d.

**Reading a hit.** Suppose a term M(z₁,…,zₘ) takes a tuple of p-periodic inputs to X(d,t). Mark the supplied inputs. All are zeros since each equals a positive power of p applied to itself. Join to a cofinal expansion as above. A surviving mark is a whole closed periodic subterm. It cannot occupy a stage of p or a proper part of it, a normal piece, a binder or the application D t admitting a binder. Inside the body of D any remaining candidate containing a local variable is not closed there. The only possibilities are the suffixes of the displayed string, including its setup. They are nested, so at most one mark survives.

Exterior replay with fresh variables, omitting reductions inside marks, now gives one of

    M(z) = X(d,t) openly,            M(z) = pⁿ zⱼ openly.                 (2)

In the second case n ≥ 0 and the supplied j-th input lies in the target orbit. In particular a second hit with a different output excludes the first case. The test needs no effective decision that a term is a zero.

## 3. A finite test for coverage by a list

Fix positive integers a₁,…,aₘ and b₁,…,bₖ. The source and target at operator P are

    ∏ⱼ S(P^{aⱼ}),                    ∏ᵢ S(P^{bᵢ}).

Take a list of h ≥ 1 tuples of k λ programs with arguments P,w,z. Here z has m entries. The additional finite list w in each tuple of programs can be pinned to any P-periodic inputs, chosen separately for every P and every member of the list but held fixed while covering the targets. For example w can consist of two different P-fixed inputs. Take m,k positive.

**Test.** Choose h+1 different operators p of §2. At each one ask to cover h+1 tuples

    (X(b₁,t₁),…,X(bₖ,tₖ))

using a different normal tag at every position of every tuple at this operator. Cover means some list member, evaluated on some source tuple, gives that target tuple. The member and preimage may both change with the target. Even wrong answers on other inputs are allowed.

**Conclusion.** Some one member has entries of the following form in pure β with P,w,z all free, for an injection j from target to source indices and some nonnegative nᵢ.

    Uᵢ(P,w,z) = P^{nᵢ} z_{j(i)},                bᵢ divides a_{j(i)}.           (3)

This condition is sufficient for full coverage for every closed P. If the member must also send every permitted input into the target at a tested p, the corresponding exponents a and b agree. In particular, a uniform surjection S(P)ᵐ → S(P)ᵐ must permute the coordinates. At higher periods the powers of P can also rotate the values. The programs can use different numbers of auxiliary arguments. There is no η inference from agreement on closed inputs.

**Proof.** At each p one member hits two entire test tuples. Apply (2) to *all* arguments except P. Constancy in any output coordinate is impossible, and so is selection of a pinned w, because the two target entries differ. No two output entries can select the same source coordinate, since their orbits are disjoint. The input supplying the i-th target is in its orbit and hence has least period bᵢ. This gives divisibility.

One member succeeds in this way at two different p,q. For an output of this member we have U(p,w,z) = pⁿ zⱼ with w,z free. Mark the occurrences supplied for P in that comparison, extending the right-hand side to clean stages. Surviving marks are closed zeros equivalent to p. Thus they occupy whole operator positions in the prefix. They cannot cover the suffix containing free zⱼ. Replaying with P free gives a string of n operators, each P or a closed term equivalent to p, over zⱼ. At P = q this must equal a string of q's over a free variable by the other test. Cancel the applications at zero heads. Both lengths and final variables agree, and no p is possible since p ≠ q. This proves (3).

Conversely every point fixed by P^{bᵢ} has a preimage in its own orbit under P^{nᵢ}. Use these independently and arbitrary fixed points at unused inputs. For the assertion about mapping into the target, take an input of least period a_{j(i)} at the clean operator. Its image still has that period. This gives reverse divisibility.

Both h+1 bounds matter if wrong answers are allowed. For m = k = a₁ = b₁ = 1, testing just h different operators pᵢ lets member i return pᵢ z independently of P. Testing just h targets with fixed tags at every operator lets member i return the corresponding X(1,tᵢ) built with P, ignoring z. Neither list has a member of form (3).

The list may hardcode arbitrary closed parameters, including every tuple from a hypothetically finite S(F). For a single program with one free input and two named fixed points, **two operators and two hits at each** already suffice. Compare the different [finite list obstruction to producing a third point](finite-templates.md), and the [endpoint argument for a fixed suffix](invariant-levels.md#3-why-other-paths-introduce-no-extra-points).

## 4. A finite set as an extra factor

Let A be any finite nonempty set of classes, in particular an exhaustive S(F). Consider λ programs V,U for which

    (a,z) ↦ (V(P,a,z), U(P,a,z))                                          (4)

maps A × S(P) onto itself for every closed P. At each a in A there is an n(a) ≥ 0 such that

    U(P,a,z) = Pⁿ⁽ᵃ⁾ z                  with P and z free.                (5)

Thus (4) is a bijection on the indicated product. At each fixed z the map on A is a permutation. It suffices for (5) that for two clean operators each of |A|+1 different X(1,t) is covered together with **every** first value in A. Additional pinned P-periodic arguments as in §3 are allowed, and disappear openly from (5).

Indeed at one such p discard every target t hit by a row a whose second output on S(p) is constant. At most |A| tags are discarded. At a remaining target any contributing row has second output pⁿ z by (2), so the preimage must have z equal to that target. Each contributing row supplies just one first value there. Hence every row must contribute. The two-operator comparison now proves (5) at every a. This uses exhaustion in both the discard and the count of preimages. A fixed subset of the inputs need not account for all preimages. On actual solutions the second coordinate is unchanged, giving the permutation claim by finiteness.

For a control take A = Λ = S(I) and let the output be (a I,z) where I is the identity. The map is onto via constant functions in the first coordinate and has a collision already at a = I and a = λu.I. Thus the conclusion about collisions can detect infinitude. In the other direction even infinite A can force (5). Take A = S(Ω) and a clean p of §2 different from Ω, of the form C c C. Mark the a and z in any hit on X(1,t). Neither a nor any of its reducts can be a stage of p, since a = Ω a has a permanent zero operator and a p stage has an operator admitting a binder. Nor can it be a p-fixed suffix, by cancellation of the Ω and p heads. So a cannot occur in the replay. Two hits at this p give an open power in z independent of a, and two such p give that power openly in P too. This illustrates why (5) is only a necessary condition for finiteness.

## 5. When the program is computed from the syntax

Suppose P ↦ U(P) is a partial computable assignment of k programs of m arguments. On a set of classes containing all the clean zeros of §2 it is defined on every spelling and respects β as **returned programs**, or at least after application to fresh variables. On clean zeros it gives a surjection between the indicated products of periodic classes. Then one injection j and one vector of exponents in (3) work at every P in the specified domain, with z free. Now P itself is an input on syntax. There is no open P in this assertion.

At one clean zero take the projection data supplied by (2) as reference. They are unique by cancellation at zero heads and the distinct free inputs. Fix an arbitrary P in the domain. At a clean waiting term w search for the assignment on its own syntax and a tuple of open β proofs exhibiting projection data for w. Return the text of P if the data match the reference and that of the reference operator otherwise. An unanswered wait would be clean, so all the proofs would be found. The second answer is impossible by invariance and uniqueness at the reference. The first gives the required equations at P, even if there are other possible exponents there. This uses only the [one wait construction](binder-return.md#a-waiting-program-with-a-specified-failure-path). In §4 the same argument works at each fixed a by searching just for a power in that row, using full coverage at each clean wait to ensure success.

### Named fixed points on syntax

The preceding proof allows extra names computed invariantly from P on the necessary inputs. It does not immediately cover **arbitrary** additional names A,B satisfying P A = A ≠ B = P B, since a wait answering P would also need to recover the prescribed pair. Here is one transfer in which arbitrary names do work.

Let (F,A,B) ↦ U(F,A,B) be a partial computable invariant assignment of unary programs on all such triples. Require that each give a surjection of S(F) onto itself. For every closed E,D satisfying D(E x) = x on all closed x, put

    F = λx.E(D x).

**At this F the assigned action on S(F) is the identity for every pair.** Indeed set F_P = λx.E(P(D x)). Then E,D identify S(P) and S(F_P) bijectively. For t one of two different normal tags put

    Qₜ(P) = R t R,                     R = λa u.P(u t u).

These are always P-fixed and distinct at every clean P by §2. They are also distinct at I by the calculation of C c C. At every P where they differ, use as the two names for F_P their E images. Transport the assigned U by applying E before it and D after it. This is an assignment of the preceding kind. At P = I it gives the identity on Λ by the power conclusion. This proves the claim for one pair.

For arbitrary distinct x,y, put A = E x and B = E y. Transport U(F,A,B) to Λ in the same way. A surjective closed map W on Λ must reach the head z with some number k of operands at W z with z free. Indeed it can have no binder there since a zero is in the range. Its weak head computation cannot diverge either, since some substitution gives a binder. Hence k can be computed on this promise and is invariant by confluence. This uses only [weak head factorization](../research/claims/C019.md).

Every computable invariant integer on **distinct pairs** of closed classes is constant. Use two waiting terms. If their equality is discovered first, return two distinct constants, which contradicts the discovery. Otherwise return one of two supplied distinct pairs whose value differs from the computed integer, assuming two values possible. No permanent wait is possible since either equality or a result will be found. This proves constancy. So k is always zero as at the first pair, making W the identity. Transfer back by E,D. This does not establish the transfer for arbitrary F.

## 6. Surjections chosen at a single operator

There is a larger family where even an individually chosen surjection has finite order. Take

    F x = x M₁(x) … Mᵣ(x),             Pⱼ(x) = x M₁(x) … Mⱼ(x)

with r ≥ 1 and equality at free x. Call such an H a surjection here if its restriction sends S(F) onto S(F). For arbitrary Mᵢ, every surjection H acts as some Pⱼ, 0 ≤ j < r, on all **zero** fixed points. If all Mᵢ are β-normal this holds on **every** fixed point, and Hʳ is the identity there. In particular every surjection on the closed solutions of x x = x acts trivially.

There is a fixed point reaching a binder, for instance any solution of W = λv.W with v fresh. There is also a fixed zero, by following the leftmost recursive call of the ordinary self-application solution of F. More explicitly use B = λd.(d d) M₁(d d) … Mᵣ(d d). The weak head run of B B repeats on the left with r more pending operands each time. Therefore H z at a free z reaches z with k operands by the head argument of §5.

At any fixed zero X, its image Y = H X is a fixed zero of the form X with k operands. Let n be least with nr ≥ k and put d = nr−k. Write Y as itself with n successive blocks of r operands Mᵢ(Y) and cancel k right operands against the display headed by X. All operators involved are zeros. This gives X = P_d(Y). If d = 0 the answer is Y = X. Otherwise compare this last equation with X = Pᵣ(X) and cancel d operands to obtain Y = P_{r−d}(X). Hence the claimed j is k modulo r. Composition adds the head operand counts, so Hʳ already acts trivially on zero solutions.

### Extending from two zero solutions

Suppose the Mᵢ are normal with free variables among x. Use two distinct normal tags t and s. For each of them take

    Lₜ = λa u.Pᵣ(u t u),               Zₜ = Lₜ t Lₜ.

Here the P expression is inlined, with capture avoided. The halves are normal since substituting a variable-headed term into normal syntax preserves normality. In two steps Zₜ gives Pᵣ(Zₜ), with no other redex at either setup. These are fixed zeros. Write a normal expression N with a fresh variable v at any number of sites. All reductions of N(Zₜ) take place in the substituted calls, which cannot give an outer redex. Completing any pending second steps yields another normal expression with copies of Zₜ, obtained by expansions v ↦ Pᵣ(v). These expansions stay normal.

Two such expressions using distinct tags cannot agree if either contains its tag. To see this at a join, in addition to intact setups there can be pending second steps with operator λu.Pᵣ(u t u). Every redex is a first or second setup step, and every such redex exhibits the same tag of its reading in a bound occurrence u t u on the leftmost spine of the body. A first setup redex has an operator with two initial binders and a second has one. An expression containing a call retains at least one since the spine always uses its input. A normal expression with none has no redex. More generally, in an expression with both sorts of calls, reduction preserves the exact set of tags present, which is therefore visible in any common reduct.

Now mark the copies of the input in H Zₜ and join to Pⱼ(Zₜ). Finish all pending steps on the latter side. A surviving mark is a closed zero. It cannot be strictly inside a literal Zₜ, since its proper closed pieces are normal or admit a binder. It is itself a reduct of Zₜ. At this finished endpoint all redexes have operators with two binders, so the mark has no pending second step either. Consequently the subtree at the mark is an expansion of Zₜ. Reading those literal calls as v gives an expression equal to v after filling by **any** fixed point of F, by reversing the finite expansions with the fixed equation.

Replace the marks by a fresh z using exterior replay. There can be no remaining unmarked call Zₜ. Otherwise putting Zₛ for z yields a term retaining tag t although H Zₛ = Pⱼ(Zₛ), which has only s. Thus filling by any fixed X gives H X = Pⱼ(X). Formally, replace every literal call of the finished right-hand side by X. Each marked subtree now equals X, and the whole term equals Pⱼ(X) by reversal of expansions. Applying the result to Hʳ proves the assertion. The argument works also for normalizable Mᵢ by first changing representatives. A divergent operand can introduce further redexes unrelated to the tags. We have used no tag reading in that general case.

## 7. Remaining test

The operator H of §1 has a real surjection with a collision, while the clean operators of §2 already have infinitely many fixed classes and allow none. Consequently the individual surjection criterion is sufficient but cannot cover every infinite case. The additional factor in §4 is a way to use finite exhaustion. Can one force a failure of (5), or of the fibre permutation conclusion, from two fixed points in the case where all uniform choices agree and the points have the same observations? The existence of such a map has not been shown. Neither an example of finite count above one nor a general exclusion follows.
