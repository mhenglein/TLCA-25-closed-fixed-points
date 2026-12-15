# One side of a comparison between powers

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753261540) · [Strict inequality](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753399480) · [Growth](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753418741) · [Example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753489662) · [Checks](../reviews/periodic-retraction.md)

An identity between different powers of F on closed terms gives a retraction onto all periodic classes. The [previous test](periodic-open.md#4-which-comparisons-lift-to-a-free-variable) detects an **open** identity with budgets on both sides of a join. Can we charge just the shorter power?

Here is a necessary condition using only that charge. It applies, for instance, whenever some fixed point has no abstraction reduct and two fixed classes exist. Count separately persistent occurrences of z in the successive complete developments of F z. A uniform bound on one side for the indicated closed tests forces one of two alternatives.

* There is an open identity and the count stays one.
* The count grows at least doubly exponentially.

The second possibility is real. We compute exact one-sided costs at every point of a closed injection into the fixed set of an operator with F³ z = F z. The costs are logarithmic, unbounded even at each individual solution, and have asymptotic rate zero. Neither the mere retraction nor that cost behaviour gives a finite count. The [unrestricted question](../research/problem.md) stays open.

## 1. Count the surviving copies

Use finite untyped terms with equality by β alone. Write D for complete development, contracting all redexes present initially, inside first. Write d(U,V) for the least number of parallel rounds from U to a common reduct with V, with infinity for no join. Use the [triangle property](replication-rate.md#4-comparison-costs)

    d(U,V) ≤ b   iff   V →* Dᵇ U.

In particular D preserves forward reduction. One parallel step U ⇒ V gives V ⇒ D U and then D U ⇒ D V.

Call a free occurrence of z live if, on changing just that occurrence to a fresh name, every reduct still contains that name. Let μₜ(M) count live z sites in Dᵗ M, for an expression M with designated input z. Use the same test on a group by changing the whole group at once. All free names here act as variables. M needs z if the full group is live.

1. A live group contains an individually live occurrence. Give the sites separate fresh names. A path losing any one of them lifts to this joint naming, since changing names creates no redex. If every site can be lost individually, join these finitely many paths by confluence to lose them all.
2. Separate live groups have separate live descendants under any reduction. Follow each variable occurrence through substitution. If a group could later disappear, concatenate the paths. Thus μₜ is nondecreasing, and any reduction M →* N gives μₜ(M) ≤ μₜ(N) by monotonicity of D.
3. At a substitution of a term T without an abstraction reduct, mark whole copies of T. No contraction crosses such a boundary. A live occurrence in the resulting input copies is exactly a live site of T in a live exterior position. Indeed either individual erasure replays, and conversely some marked copy always remains and keeps its site. If both expressions have just z free, this gives

       μₜ(M[T/z]) = μₜ(M) μₜ(T).                                          (1)

   Here D commutes with substitution if all inserted terms are also developed once and none starts with a binder. This follows by structural induction, since substitution creates no new redex across a boundary at the start. Apply this repeatedly, using absence of an abstraction reduct for all later rounds. The persistence argument also works with more variables kept distinct, including in erasures of exterior positions.

## 2. One bounded side

Let r be Ω applied to a closed normal form, with Ω = (λx.x x)(λx.x x). It has only itself as reduct. Suppose

    d(M[r/z],N[r/z]) ≤ b,             |r| > |Dᵇ M|,

counting syntax nodes. One such r suffices. Then for every t

    μₜ₊ᵦ(M) ≥ μₜ(N) + ε,               ε = 1 if M ≠β N, else 0.             (2)

Indeed the right term reduces to (Dᵇ M)[r/z]. Project that path back to N with its input free. Every occurrence from the substituted input must land at a displayed r. It cannot be inside another r by size. It cannot straddle an inserted r, or lie entirely outside, by the same size comparison. The other displayed copies are made by the computation itself. Mark these newly made positions by a separate variable w, obtaining S with

    Dᵇ M = S(z,z) literally,                N →* S(z,r).

If S drops w, both forms reduce to the same term. Otherwise in Dᵗ S the w positions contain at least one live site. The live z count there is exactly μₜ(S(z,r)), by inert substitution and D r = r. Identifying w with z leaves each individually live site live, since a variable identification cannot supply a binder. This proves (2) by item 2 above.

Apply this to M = Fᵃ z and N = Fᶜ z with 1 ≤ a < c. Assume that F z needs z and has no abstraction reduct. This holds if F has two fixed classes and one fixed point has no abstraction reduct, by substitution and confluence. All positive powers on z then have no abstraction reduct. Indeed substituting a term without such a reduct for z does not create one. Write u(t) = μₜ(F z). Equation (1) gives

    u(t+b)ᵃ ≥ u(t)ᶜ + ε.                                                  (3)

If u is always one then ε = 0, giving the open identity. Otherwise choose t₀ with u(t₀) ≥ 2. Then b > 0 and

    u(t₀+kb) ≥ 2^((c/a)^k)

by induction. In particular if the count is bounded but ever exceeds one, no open identity is possible. An open identity would give a uniform budget by substitution. The conclusions also hold for a literal one-hole or many-hole template F(z) iterated by insertion, under the same hypotheses.

### Implications for actual fixed sets

For **any** F with an open identity at a,c as above, put p = c−a. For every fixed or periodic X and every positive n returning X,

    d(X,Fⁿ X) = O(1 + log n).

Indeed choose m ≥ a divisible by p and use E(z) = Fᵐ z. There is a fixed open cost h from E(z) to E²(z). Apply this comparison simultaneously in any number of layers to turn k such layers into k+j, 0 ≤ j ≤ k, at cost ≤ h. This uses the [maximum rule for substitution](positive-rate.md#1-rate-and-return-time), leaving k−j layers alone. From one layer reach any k ≥ 1 at cost at most h times the ceiling of log₂ k. For n = km+r with 0 ≤ r < m, compare X first to F^(m+r) X at one of finitely many costs for returning residues, then use the estimate at Fʳ X. Small n require only finitely many comparisons.

Under finite fixed count above one, [replication-rate §4](replication-rate.md#4-comparison-costs) also forces d(X,Fⁿ X) → ∞ on returns. In fact just one collision of the indicated different normal tags suffices with two fixed classes. A bounded subsequence would give two distinct fixed points on which **every** computable β-invariant classifier total on fixed inputs agrees. In the case of (3) these observations and the multiplicity test are separate constraints. A closed law alone has not supplied the one-sided budget.

## 3. Exact logarithmic costs on infinitely many fixed classes

Here F(x) denotes the **literal** expression below. The closed operator for the count is λx.F(x). All cost formulas in this section use insertion, avoiding extra application wrappers. Set

    J(x) = Ω x x
    L    = λd u.d d (J(d d (J(d d u))))
    H    = L L                        F(x) = H (J(x))
    P    = λr x.F(r r x)              W(a) = P P a.

Two head contractions give H y →² F²(H y). Thus F³ z = F z openly. Every F(x) has no abstraction reduct by the infinite weak head run. Also W(a) →² F(W(a)), so every W(a) is fixed.

### Checking distinctness, also at nonnormal a

[Weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) splits a path to any reduct of H y at a stop with subsequent reductions in the two children. Its operator equals H up to β, and the last operand is y or J(F^(2i−1)(H y)) for i ≥ 1, by the two head steps. At either of the two stops before W(a) reaches F(W(a)), the operator is convertible to P P and the last operand is a. The stops in question are applications, including when the operator is a binder. Ω has only its idle contraction. Thus a join of J terms gives a strictly smaller join of their inputs in corresponding argument positions.

For fresh z, Fᵐ(H z) and Fⁿ(H z) cannot agree at opposite parity. Otherwise minimize the size of a common reduct over all such exponents. If an operand z occurs it cannot meet a J operand and two such z stops would require both exponents zero. Two J operands give a smaller join of the same kind. The new exponent on each side is the previous one minus one plus some nonnegative even number, still nonnegative at the stops with J. This is impossible. In particular H ≠ P P since P P z is fixed.

Now minimize in the same way over supposed joins of Fᵐ(W(a)) and Fⁿ(W(b)) for inequivalent a,b and arbitrary exponents. Two pending W stops require agreement of a,b. One pending stop against an H stop would identify P P and H. In the remaining case two J operands give a smaller join, allowing the two occurrences of W to unfold independently. Consequently

    W(a) = W(b)    iff    a = b.

This proves countable infinity for the full fixed set and gives a single closed injection. Every promised classifier is constant on the injection by [waiting](marked-answers.md#2-what-a-classifier-can-see). This conclusion uses no normalization of a or b.

### What one development does

Use the template B(x) = (λu.F²(H u)) (J(x)). Since L is normal except for idle Ω contractions, for any x

    D(F(x)) = B(D x),                 D(B(x)) = B³(D x).

The second identity develops both F layers and H under the binder before contracting. For t ≥ 1 set q = 3^(t−1). Then Dᵗ(F(z)) = Bᵠ(z) and μₜ(F(z)) = 2^q. Indeed every binder uses its variable, so reduction cannot erase any marked free occurrence. This property persists by substitution. At t = 0 the count is two. For odd n > 1 one has exactly

    d(F(z),Fⁿ(z)) = 1 + ⌈log₃ n⌉.

There must be at least 2ⁿ occurrences, giving the lower bound. Conversely increase n to q by steps of two using H, then change each F to B by contracting its L L only. This gives the specified development. The same argument counts the actual applications of a rigid tag at all levels if needed, but the open variable suffices here.

### Exact prices at the fixed points

For every closed a and n > 0,

    d(W(a),Fⁿ(W(a))) = min { t ≥ 1 : (t−1)3^(t−1) ≥ n }.                 (4)

Put Pₜ = λr x.Bᵠ(r r x), for t ≥ 1. Then Pₜ = Dᵗ P literally. With fresh y put

    Cₜ(a) = (λy.Bᵠ(Pₜ Pₜ y)) (Dᵗ a).

Direct development gives

    Dᵗ(W(a)) = B^((t−1)q)(Cₜ(a)).

For t = 1 only the two P copies are contracted together at the head. For the induction step each outer B triples. The pending Cₜ binder contracts, exposing another 3q layers with Cₜ₊₁ inside. The old Pₜ Pₜ in its body contracts at this same development.

Every reduct of Fⁿ(W(a)) has at least n layers with operator convertible to H and last operand a reduct of J on the remaining argument. More precisely one can peel a layer by taking the last child and then its last child. At a positive remaining exponent m the result is a reduct of F^(m−1+2i)(W(a)) for some i ≥ 0 by the stop analysis. At Cₜ(a) the operator is convertible to P P, as is clear by developing P P without a final argument. The same holds at W(a). Hence Dᵗ(W(a)) cannot be reached for t = 0 or with fewer than n outer B layers. Conversely unfold the inner W(a) sufficiently many times to attain exactly (t−1)q outer F layers. Change all these to B as above. Reduce the remaining W(a) to Cₜ(a) by developing its operator and argument separately for t rounds. This proves (4). In particular the comparison never needs to charge a separate delay inside the label.

## 4. What the retraction does not decide

A computable action on names can satisfy the cubic law with exactly two fixed classes even when the ambient numbering has the usual waiting property. For instance take the [column model](finite-powers.md#1-choosing-periods-by-connected-components) with two anchors, replacing **all** moduli by two. The same proof gives precompleteness and separation of anchors. Every remaining component has period two by the phase argument, since all positive circuits were collapsed. On a product with another copy use (x,y) ↦ (σ x,c) where σ is the shift and c one chosen anchor. This gives a proper periodic image, still precomplete by coordinatewise totalization, and exactly the two fixed classes there. The [numbering isomorphism](../sources/README.md#computable-maps-of-β-classes) transports the action to β-classes on names. This does not realize application by a closed term.

Suppose the same budget in (2) works at arbitrarily large rigid r but M ≠β N. Then the one fixed source N reduces to S(z,r) for arbitrarily large r, with S taken from a **finite** menu and the second argument needed. Indeed there are only finitely many subsets of sites in Dᵇ M. We could not rule this out for sources with unbounded development. Even an open identity itself allows the exact growth in §3. Can a collision of the [bare calls](replication-rate.md#1-calls-and-two-ways-to-use-the-input) force a stricter growth bound when the periodic set is a power image? The example controls the costs without supplying such a collision. No exclusion of finite counts above one follows here.
