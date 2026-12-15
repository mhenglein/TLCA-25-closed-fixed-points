# What a fixedness proof can tell us about the first binder

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7724844196) · [First criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7724997714) · [Asymmetric calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725064786) · [Review](../reviews/pointed-decision.md)

Use closed untyped λ-terms and β alone. Write D = λx.x x, I = λv.v. A zero has no abstraction reduct. The **pointed promise** consists of all (G,X) with G X = X. A classifier is a partial computable integer function on syntax, total and invariant under conversion on the promise. One can also fix G and ask for such a classifier on just its fixed inputs.

* A finite graph decides whether X reaches a binder on a class of fixedness proofs at strict operators, including divergent inputs. It allows unrestricted reductions on one side and some duplications on the other.
* At **D itself**, there are infinitely many disjoint closed injections into zero fixed points missed even by every productive specialization. The first result recognizes these zeros. No chain of families of solutions at D connects the different injections or takes any of them to an ordinary choice. Allow both coordinates to vary and every one is connected to the ordinary choices. Thus **every classifier on the full pointed promise must agree on all these examples**.

This answers neither the general classifier question in [the earlier test](pointed-tests.md#boundary) nor [TLCA 25](../research/problem.md). These are ordinary results.

## 1. A graph of application positions

Suppose G y reaches y with k > 0 arguments by weak head reduction, y fresh. Specialize y to X and call the arguments U₁,…,Uₖ. Use a supplied join

    X →* R ←* X U₁ … Uₖ.                                                    (1)

If the right path fires a spine application, X has a binder reduct, by the first such step. Otherwise the right path acts separately on its components. Write B for the reduction X →* V of the first component, so R = V W₁ … Wₖ. Call the left path A. Each application in R has a unique source application along A. In a contraction the applications of the body persist except for contracted roots, and a substituted copy takes its positions from the operand. Even an application newly becoming a redex has an old application node.

Use application positions of X as vertices. Start at the A ancestor of any of the k spine applications of R. From a vertex p follow all its copies through B.

* For every application still present at the end put an arrow to its A ancestor at that position of V inside R.
* If a copy itself fires at any stage, include a stop. If it is merely discarded it contributes nothing.

Both tests are finite. Consider only vertices reachable from the start.

**No stop implies zero. No cycle implies a binder.** Hence if each reachable position has only one possible outcome, counting a stop as one outcome and ignoring multiplicities, this decides the question. In particular it works when B never copies a subterm containing an application. There is no corresponding restriction on A or on the reductions of the other components. Several copies yielding the same destination are harmless.

**Proof.** Use the [machine](pointed-tests.md#1-the-cost-of-an-observation) with positions retained. In a reduction every push in the final trace comes from a push at its source in the original trace, with the same height before it. In the forward direction, each original push either is deleted at a contraction of its own application, or survives at one of its residuals, still at its original height. A discarded residual does not account for a visit. These statements follow by inlining the binding for one step and composing. In particular a permanent push always survives in both directions by [the interval argument](divergent-cost.md#completed-intervals).

If X reaches a binder, take its finite trace through the first display. Transfer the starting spine push of R backwards along A. Given such a visited position in X, if its push is not deleted in B, it appears in the trace of V. This trace to the first binder occurs in R with k extra frames pending. The binder now pops instead of displaying. The push under consideration preceded that binder, so it is present with height increased by k. Pull back along A and repeat. A strictly increasing sequence of heights in one finite trace is impossible. Thus a stop must be reachable.

If X is a zero, V is a zero too. All k spine pushes are permanent. Pull one back along A. Its survival through B is guaranteed. The entire infinite computation of V occurs in R above the pending frames and adds k to the height. The particular push is again permanent. This gives an infinite walk and therefore a reachable cycle. This proof also applies when some other copies fire.

**At self-application.** Take G = D. Any certificate from §1 for a zero gives X ≠ I. When X reaches a binder, expose λv.M. With v free, M must reach another binder or v with some arguments. Divergence would persist on substituting X, whereas M[X/v] = X. Thus equality to I is decided by a bare v. These algorithms concern the indicated presentations. One can also search over equivalent representatives and joins. Whenever a conclusive certificate exists for the class, the search applies to every writing of it.

## 2. Why both sides of the test matter

* Merely seeing the outer application at a join does not exclude a binder. For X = (I I)(I I), take R = X and reduce each right copy of X to I I. For example contract the left I I and then the original root in the head copy.
* A stop in one branch is inconclusive. Put E = λd.d d (d d), Z = E E and X = (λg.(λt.g g)(g I)) E. Then X →* Z → Z Z, so X = X X and is a zero. Take R = Z Z on the left. The root descends from the outer application in the body of E. On the right first reduce X to (λt.E E)(E I). Before discarding E I one can use E I → I I (I I) and fire its outer application after reducing the left I I. That fires a copy of the designated site. A different copy survives in E E. Erasing earlier avoids the spurious stop.
* A cycle alone is inconclusive too. Use X = (λg.g (g I)) D. It reaches (D I)(D I) and then R = (I I)(I I), hence normalizes to I. Both the root and its left child at R descend from the single application p in D's body. On the right take each X to R and then reduce its two I I subterms to I. The root copy of p survives to V = I I, giving an arrow back to p. Other copies fire. Thus a one-vertex reachable graph with both a loop and a stop can occur for either answer.

A second sufficient test at D concerns a whole pointed family. Require (1) with k = 1 and U₁ = X. Seek a subset of the application sites of X. On the left mark this subset. On the right mark it in **both** copies of X and mark the outer application. Require that no marked application fires on either path and that the residual sets at R agree exactly. This is a finite test on the proof.

Replace a marked application P Q by h P Q recursively, with h fresh. Every step lifts on both sides. The altered applications cannot be contracted sites, and a marked application was never a binder supplying an exterior redex. The common residual set makes the final decorated terms identical. Thus the changed X(h) satisfies

    X(h) = h X(h) X(h).

At h = λp q.p q we recover the original pair with operator D. At h = λp q.I we have a constant operator. This gives a connection on the pointed promise. It also proves the original X is a zero by the no-stop criterion. Indeed the start and every reachable vertex belong to the marked subset, and none can be a stop. This extra test uses agreement of residual sets, which the first test did not require.

## 3. Two times at a permanent application

A closed zero X with X X = X has infinitely many permanent pushes in its initial run, and every stored operand there inlines to the class X. Indeed X X first pushes X permanently and continues with the run of X. The [ordered permanent pushes and their arguments](long-arguments.md#1-a-configuration-preserved-by-conversion) are preserved by conversion. Comparing the lists gives the assertion.

For each permanent push j starting at zero, measure two times.

* Lⱼ counts from entry into the operator just after the push through the next permanent push, inclusive.
* Rⱼ counts from entry into the stored operand with an empty stack through its first permanent push, inclusive.

Keep the actual closures and every variable lookup. Both times are finite. A conversion with b steps changes each by factors at most 4ᵇ in either direction. Indeed under a contraction a permanent push is retained. The interval for Lⱼ begins immediately after a retained visit and ends at a retained visit. Grouping at most three deleted visits with each retained one works there. For Rⱼ descend at a matched push by [closure replay](divergent-cost.md#time-along-a-path-with-permanent-arguments) and apply the prefix estimate. No term need decide which pushes are permanent.

**Productive inputs at D.** If p(f) can expose arbitrarily many nested unary f heads, its weak head computation reaches f q(f) with q productive by [A108](closed-choices.md#2-why-the-tests-can-be-repeated). At D it then exposes the body x x with both occurrences using the very same binding to q(D). Its push is permanent. To see this, repeat at q. Each pass through the open prefix arrives at one new argument on top of the old pending arguments. D consumes exactly that one before pushing its own argument. No earlier argument is consumed. No setup argument of the open prefix is left beyond the single one consumed by D. This reasoning works with the stored closures by inlining, retaining the lookups on actual evaluation.

At each new permanent push the two variable visits thus have identical continuations up to the old pending stack, which is never used. Hence Lⱼ = Rⱼ for the literal p(D). In particular any term convertible to such a specialization has **bounded ratios**. This applies even to Y D when the only assumptions on Y are positive periods at Ω and Ω Ω as in [A108 §1](closed-choices.md#1-which-programs-agree). Every pointwise fixed-point choice passes those tests. The argument does not identify a closed-input rule with an open equation.

## 4. Unequal times at self-application

Let m ≥ 2, write uᵐ s for m successive applications of u to s and use

    C = λd u w.(d d (λs.uᵐ s) w) (u (d d I w))
    Xₘ(t) = C C I (Ω t).

The field w in this version of the [first example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7725064786) distinguishes arbitrary closed inputs. Three contractions give a call with λs.Iᵐ s on the left and I applied to the initial call on the right. Reducing the identities yields literally Xₘ(t) Xₘ(t). In particular §1 recognizes the zero with B empty. One can also see this directly.

At the j-th permanent push the environment of u has been updated j times. The setup d d, the updated state and the field take three pushes, j+1 lookups through d, then three pops. Thus Lⱼ = j+8 including the next permanent push. On entering the operand, u costs sⱼ visits after pushing its argument and before dispatching it, where

    s₀ = 3,                  sⱼ₊₁ = 3 + m(1+sⱼ).

Count a lookup, pop and final lookup around m applications of the preceding state. Only then does the operand enter the setup with I and the current d binding. Hence Rⱼ = 1+sⱼ+Lⱼ. In particular the operator continues to push forever and no pending argument from these pushes is popped.

Consequently the j-th root of Rⱼ tends to m and Rⱼ/Lⱼ tends to infinity. Different m give disjoint families and §3 excludes all productive specializations. Even a meeting of forward orbits under D would give equivalence to a productive specialization, since an extra D layer specializes an extra f layer.

**Injection.** In every setup the push storing the field is completed. Its length through the third driver pop is j+7 in the setup after push j. After inlining, the operand is Ω t. The other two setup operands have abstraction reducts, and the only other pushes in the initial segment are permanent. Through any given conversion sufficiently long completed pushes survive with their operands unchanged modulo β by [the survival theorem](long-arguments.md#1-a-configuration-preserved-by-conversion). Thus equality of two outputs at the same m forces equality of Ω t and Ω t′, hence of t and t′. This works for arbitrary nonnormal tags. A classifier total on the fixed inputs of D must give a single label throughout each image, by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

## 5. Fixed and varying operators

Take a closed family A(t) satisfying A(t) A(t) = A(t) for every closed t. Suppose one value is a zero. Run A(z) with z free. A binder is impossible by that value. Reaching a head z with k arguments would, at Ω, identify an Ω spine of length k with one of length k+1, impossible by confluence. Hence the computation diverges openly. Every closed substitution has exactly the same control trace and all are zeros.

At each permanent argument, the inlined operand agrees with A(t) at every closed substitution by §3. The same reasoning applies to this operand with z free, since every value is itself an idempotent zero. Consequently its actual closure run never enters the parameter either. All Lⱼ and Rⱼ are identical across this family. Through any finite chain of such families allowing conversions between values, times change by at most a single constant factor. Thus different m cannot be connected this way at D. Nor can any member reach any specialization of a productive term at D.

Now allow **both** entries of the pointed promise to vary. With h a binary parameter replace the outer application P Q in C's body by h P Q. Write X(h) for the resulting call with the same field. Then

    X(h) = h X(h) X(h),          G(h) = λx.h x x.

At h = λa b.a b this gives the original pair up to β. At h = λa b.I it gives the unique solution of a constant operator. Every pointed classifier is constant on this family, since its composition with the family is defined and β-invariant on all closed h. The same holds on the family (g,Y g) for any pointwise choice Y. All meet at the constant operator. Thus no pointed classifier distinguishes these examples from any choice pair. This conclusion uses a computable classifier on the full pointed promise. It does not prove existence or nonexistence of one distinguishing the images on D alone.

## 6. What remains

The algorithm of §1 is inconclusive when a cycle and a stop are both reachable. No proof here supplies a conclusive join for every idempotent zero. Even deciding equality to I on that single promised row would not immediately give a classifier total on the whole pointed promise. A classifier on a hypothetical finite fixed set can search that set alone. It need not extend to the varying-operator promise.

All strict operators of §1 already have infinitely many fixed classes. In their ordinary unrolling, each generation visits only the finite weak head prefix to the next copy, leaving k more arguments pending. Thus no bounded set of generations recurs infinitely often, contradicting [uniform recurrence](recurring-visits.md#2-where-to-mark) at finite count. The application to the general problem would require transferring a classification or a separation through non-strict operators. Can a finite exhaustive set support the same kind of variation of the two coordinates **with a closed map back to the original fixed set**, distinguishing two of its classes? [Q001](../research/questions/Q001.md) stays open.
