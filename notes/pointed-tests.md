# Finite fixed sets force comparable sequential costs

15 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722496024) · [Equal parallel times](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722747030) · [Weights](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722772748) · [Lower bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722794743) · [Two axes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722813333) · [Review](../reviews/pointed-tests.md)

**Theorem.** If a closed F has finitely many fixed classes, every two closed periodic points have the same finite weak head observations in all contexts. On each path to such an observation their sequential costs are within a **constant factor in both directions**, uniform in the context and path. This also holds separately for the work between two successive observations. Count syntax visits in a call-by-name machine, including variable lookups. If the test fails, at least one of two explicit sequences gives infinitely many pairwise inequivalent fixed points. No decision of which sequence succeeds is required.

In §6 the parallel times agree **exactly** on every finite observation in every context. The sequential costs on the same infinite unary head tree grow as different exponentials. Thus no operator fixing even two of those examples can have finite fixed count. In §7 they also cannot be connected by varying the operator and its solution together along any finite chain of closed families. Such separation does not by itself supply a computable classifier on the full promise of fixed inputs.

This is an ordinary proof in finite pure λβ, without η, on arbitrary closed terms. The [unrestricted count](../research/problem.md) remains open.

## 1. The cost of an observation

Use the [finite views](../research/claims/C004.md). Starting in any context with the closed input inserted, follow one path through the weak head tree. At a binder one may enter its body with a fresh name. At a variable head one sees the name and number of arguments and may enter any one of them. Stop on seeing a requested constructor. A finite view is obtained by testing finitely many such paths. All comparisons of costs are for successful paths. The context can be a single hole. It suffices to treat one occurrence at the start, since a surrounding abstraction applied to the input can supply many. We also allow any fixed finite number of input occurrences.

Use the following closure machine. Start with an empty stack and environment. Count one visit on dispatching a syntax node.

* At an application push the operand closure and enter the operator.
* At a lambda with a pending argument pop it, bind the variable to that closure and enter the body. With an empty stack display a binder. On descent use a fresh rigid name for its variable.
* At a variable bound to a closure go there, retaining the pending stack. This costs one even for a mere alias. Otherwise display the rigid head and the pending list. On descent enter the chosen closure with empty stack.

Looking up a binding costs one visit to the variable, irrespective of its depth. Count a displayed constructor once, at the end of the segment exposing it. These rules implement deterministic weak head evaluation by delayed substitution. Inlining the environments gives the current term and pending arguments. A pop contracts the head redex, and stack pushes and lookups simply expose its spine. Between contractions the spine traversal is finite, since closures have acyclic environments. We compare a whole path or a single such segment.

**Local comparison.** One ordinary β-contraction reduces the visit count by a factor between 1 and 4. More precisely, if the counts before and after are a and b,

    b ≤ a ≤ 4b.

This holds even counting just visits inside a marked region containing the contraction. Visits to all nodes outside that region are identical in order, including their multiplicities.

To see this, give the contracted binder a distinct name. In the original traversal delete each visit to the contracted application, to its operator lambda and to a variable occurrence bound by that lambda. The remaining visits give exactly the traversal after the contraction, distinguishing copies of the operand by the occurrence that supplied them. Indeed each visit to that application pushes the operand closure and the next lambda uses it immediately. After dropping those two visits the body has precisely the inlined environment. A lookup of the eliminated variable jumps to the operand with its original environment. In the corresponding substituted copy any extra local bindings are irrelevant to the operand by freshness. All other pushes, bindings, lookups, displays and descents correspond one for one. This argument can also be run backwards by inserting the omitted operations. The deleted steps cannot diverge on their own.

A deleted lookup is followed by a retained visit at the operand root, and the application and binder are consecutive. Thus at most three visits disappear before a retained one. No displayed node is removed. Each such charge stays inside the region, since the operand and body are there. Disjoint simultaneous contractions have the same bound. Nested parallel contractions need no such bound here. A conversion with b individual steps in either direction therefore gives a factor at most 4ᵇ. The same applies to disjoint copies of a single conversion, performing the corresponding step together in all copies. We use syntax positions in the starting program to identify visits, even when closures are reentered many times.

## 2. A fixed point that slows every node

Fix a literal F and a fresh variable y. Write T for the template F y, including the application node. For a fresh u decorate **each node**, using

    [v] = u v,       [λv.M] = u (λv.[M]),       [M N] = u ([M] [N]).

Bound variables are renamed to avoid capture. Write I = λs.s. For m ≥ 2 let Uₘ(u) = λs.u(u(…(u s))) with m calls. With d,r also fresh, put

    Φₘ(r) = λu.[T][y := r (Uₘ(u))]
    Dₘ = λd.Φₘ(d d)        Aₘ = Dₘ Dₘ        Sₘ = Aₘ I.

Choose the displayed u binder to bind the occurrences in Uₘ(u) too. These are finite templates. Each Dₘ is normal, since even the operator of an original application has u at the head after decoration. The replacement for y has variable head when r is d d. There is one original y. The single initial redex of Aₘ contracts to Φₘ(Aₘ). As Uₘ(I) reduces to I and every decoration at I erases, Φₘ(r) I =β F (r I) openly in r. Thus Sₘ is fixed.

## 3. The weights of the successive calls

An observation path in a context H is **available** if H[Fᴺ Ω] displays it for some N ≥ 0, with Ω = (λx.x x)(λx.x x). No successful run can visit that Ω. So all longer prefixes and arbitrary terminal fillings give the same exterior run. Use as many disjoint copies of the displayed input as H requires.

For an available path count c visits in H and nⱼ visits at level j of the unrolling, starting at zero. Each level is the application node of F y and the whole of F. A visit entering the plugged y counts in the next level instead. Indices follow the static nesting of the terms. A jump by variable lookup can revisit a much earlier level. Count all repetitions. Put

    W(r) = c + Σⱼ nⱼ rʲ                  (r > 0).

For any given run these sums are finite. The same definitions can be used for just one specified segment. The coefficients can vary with the test.

**Cost at Sₘ.** H[Sₘ] displays exactly the available paths. Its visit count is between W(m) and a constant times W(m), uniformly in context and path. For the upper bound on individual segments we assign any entry instructions to the first template node reached. Here is the simulation.

* A visit to an original node first evaluates its extra application of u. At depth j the environment for u implements Uₘ iterated j times on I. From the application to entry into the unchanged node itself this adds aⱼ visits with a₀ = 4 and aⱼ₊₁ = 4 + m aⱼ. The four are the application, the lookup of u, a pop, and the lookup of the final argument. Each of the m nested calls uses the previous environment. The original pending stack is unchanged on entry to the node. A variable pointing back to a closure from a different generation uses its captured environment, without updating that generation.
* The recursive call at the original y is also decorated. Its extra aⱼ visits precede the root at level j+1. The setup of the new copy by d d and the argument Uₘ(u) takes O(j+1) more visits. The d binding refers to Dₘ initially and then to the previous d, making a chain with at most one extra lookup per generation. The initial setup takes constant time. Each setup is charged to a visit to the new root, which is itself counted. No administrative steps display a head before reaching the original node. All these charges are bounded by a constant times m to the power of the receiving level.
* Erasing these steps leaves exactly the original machine path. In a successful finite run only finitely many generations have been entered, so we could stop the unrolling beyond them with Ω. Conversely a finite run avoiding that terminal is simulated by the rules above. External steps are identical. This proves the claim, also for any single segment.

**Cost at a periodic input.** Suppose Fᵈ X =β X with d ≥ 1 by b individual conversion steps. Take K = 4ᵇ. Take N a multiple of d with the path already available at that depth. For j = 0,d,…,N count Lⱼ visits inside the terminal occurrences of X in H[Fʲ X]. In particular L_N = 0. Work backwards by replacing the disjoint Fᵈ X regions with X. By §1 each replacement preserves every exterior visit, so the counts of the earlier levels are exactly the nᵢ measured in the long unrolling. Restricting the factor comparison to the changed regions gives

    K⁻¹(nⱼ + … + nⱼ₊d₋₁ + Lⱼ₊d) ≤ Lⱼ ≤ K(nⱼ + … + nⱼ₊d₋₁ + Lⱼ₊d).

Consequently the cost c+L₀ at X satisfies

    K⁻¹ W(1/K) ≤ c+L₀ ≤ K W(K).                                       (2)

Indeed a visit at level i is weighted by K to the power ±(1+⌊i/d⌋) before relaxing to (2). This works for either sign and for one segment at a time. No change of representative at the next level is being reversed for free.

## 4. What a finite list forces

If Sₐ =β Sᵦ with 2 ≤ a < b, then W(b) ≤ C W(a) for one constant C independent of the test. This follows from §1 and the simulation, also on individual segments. For any fixed 0 < r < a, choose 0 < θ < 1 with a = rᶿ b¹⁻ᶿ. Hölder's inequality for the finite sum gives

    W(a) ≤ W(r)ᶿ W(b)¹⁻ᶿ,          W(b) ≤ C^(1/θ) W(r).

Thus **all** fixed weights in (0,b] are comparable to W(b) by monotonicity. Finitely many fixed classes give collisions with b arbitrarily large. Even a single such collision with b at least the two K values in (2) suffices to compare two specified periodic terms on all available paths.

One more consequence concerns the greatest level j visited in a segment or path. For each integer m ≥ 2 there is a constant Cₘ with mʲ ≤ W(m) ≤ Cₘ W(1) under finite count. Therefore j = o(log W(1)) uniformly as W(1) grows, and the same holds for the cost at any fixed periodic X. A run of bounded cost has bounded depth. These conclusions concern levels actually visited, including those visited only once.

### Which paths are available?

Finiteness gives availability at every periodic point by [A106 §1](visible-recursion.md#1-two-tests-for-infinity). In fact one collision of the [C012 sequence](../research/claims/C012.md) suffices. We recall the short argument to specify which kind of collision is used.

A collision gives a fixed S with M(x,S) =β M(S,x) =β Fⁿ x on all closed inputs for some n. Every view using S can be obtained with S replaced by Fᵏ Ω for all sufficiently large k, by [finite approximation](visible-recursion.md#2-a-collision-with-a-controlled-finite-approximation). If H[Q] shows a view and Q is periodic, take a previous phase Q′ with Fⁿ Q′ =β Q. Both H[M(Q′,S)] and H[M(S,Q′)] show it. Replace S on both sides by Fᵏ Ω with one sufficiently large k. Now write Q′ =β Fᵏ V using another phase V. The context

    H[M(Fᵏ v,Fᵏ w)]

shows the view at (V,Ω) and (Ω,V). [Two-variable projection](visible-recursion.md#4-moving-the-estimate-to-an-arbitrary-point) gives it openly. Substitute Ω and S. Since Fᵏ S =β S, use the first axis to get the view at H[Fⁿ⁺ᵏ Ω]. Conversely any available path holds at Q by inserting a suitable previous phase for the unvisited terminal.

This proves the theorem. If a path differs, C012 itself is pairwise inequivalent. If a ratio is unbounded, either that sequence works or all Sₘ with m at least the maximum of 2 and the two K values work by (2). An available path with an unbounded ratio across tests already forces the second alternative directly. For the quantitative test a large ratio on one path alone is insufficient.

### Why use two sequences?

The [attempt](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722813333) to do everything with Sₘ left a [dependence on the cutoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722860245). In a join for two distinct m,l mark each Aₘ before applying it to I and replace a mark at generation j by Φₘ iterated n−j times on h. This gives axes

    M(h,Aₗ) =β Fⁿ(h I) =β M(Aₘ,h).

Indeed the new mark at a contraction is the function Aₘ itself. Marked occurrences on the two paths are disjoint since the halves are distinct and normal. Take n above all generations used, as in C012. The restoration is at h = Aₘ or h = Aₗ. The untouched function can be cut at a large finite depth for any **fixed** opposite h. But if one replaces h by Φₘ iterated k times on another input, agreement at I says nothing about the required depth of the other cut uniformly in k. We use the original C012 for availability.

## 5. Computation and uses of the criterion

The proof does not use a decision procedure for existence of a view. Given successful finite tests one can compute individual costs and the corresponding finite weights once an unrolling admitting the test is found. Under the hypothesis of finite count the search terminates on any such test of a periodic input. Neither a time cap nor a bound on syntax proves that the ratios stay bounded.

The machine cost matters here. Merely slowing down entry to the next recursive level would weight the number of calls, leaving the work done **inside** F uncontrolled. Counting all visits, and gating the operator of each application as well as its operands, supplies the coefficients of (2). The comparison is complementary to the [additive bound for parallel rounds](fastest-point.md#1-a-necessary-condition-on-the-whole-list). It involves all periodic points, with a multiplicative factor.

## 6. Equal parallel times do not suffice

Put B(x) = λa.a x with fresh a. Let G = λx.x I. Use m ≥ 2 and Uₘ as in §2, but here take the simpler half

    D = λd u.u (B(d d (Uₘ(u))))          Xₘ = D D I.

One unfolding gives Xₘ →* B(Xₘ). Hence also G Xₘ =β Xₘ since B(Xₘ) I reduces to Xₘ. All Xₘ have the infinite unary tree of B layers, so none has a normal form.

**Parallel.** Write C = λu.u (B(D D (Uₘ(u)))) and R = I (B(C (Uₘ(I)))). The [complete development](fastest-point.md#3-changing-representatives-in-an-image) contracts every existing redex in one round, innermost first. Its successive effects are

    Xₘ  ↦  C I  ↦  R  ↦  B(R).

The crucial fact is Uₘ(I) ↦ I in one round, independently of m. Each of the three states has an application root. Consequently a complete development in any surrounding syntax can treat these states as symbols with the indicated transitions. An outside redex cannot use their binders until a later round. Outside substitutions copy or erase closed symbols. No symbol itself can display a required binder or variable head. Thus every finite view in every context has the same minimum parallel time for all m. Indeed p full rounds show every view attainable in p rounds by the parallel triangle property. In particular k ≥ 1 unary layers take k+2 rounds.

**Sequential.** In a path down k layers the ith call, indexed from zero, executes its initial u on B of the next call. The cost contributed by u and its application is aᵢ of §3. The d chain costs O(i+1) and the other visits are bounded per layer. The observation descends from the head a directly into its only argument. Thus the total is bounded above and below by positive constant multiples of mᵏ for k ≥ 1, with constants depending on m. This proves inequivalence by §1. By §4 **any closed operator fixing two of these classes has infinitely many fixed classes**. The same conclusion holds for two distinct m if the given points are only periodic, with any positive periods.

**Persistent data.** One can require every representative to generate every closed term somewhere in a reduct. Let P = Ω U with U the [C007 generator](../research/claims/C007.md). Then P has no abstraction reduct, and every reduct of P still generates all terms. Now put

    D = λd z u.u (B(d d z (Uₘ(u))))      C = λz u.u (B(D D z (Uₘ(u))))
    Xₘ = C P I
    K(Q) = λu.u (B(C Q (Uₘ(u))))         R(Q) = I (B(K(Q) (Uₘ(I)))).

Again Xₘ →* B(Xₘ) by reducing the next D D to C. For arbitrary closed Q a complete development, denoted by a superscript circle, gives

    C Q I  ↦  K(Q°) I,         K(Q) I  ↦  R(Q°),         R(Q)  ↦  B(R(Q°)).

Parallel agreement follows as before. Passing the extra argument takes bounded additional work per call and the machine never looks it up. With a fresh variable for P every binder is used. Contraction preserves that property and cannot erase the last free occurrence of the variable. Since P cannot supply a binder, reductions of Xₘ project onto this open calculation. Every reduct therefore contains a reduct of P. An arbitrary representative reaches such a term by confluence. It cannot be recurrent, since arbitrarily long exact B prefixes persist under reduction. These controls do not assert that every possible syntactic separation test fails.

## 7. Can one join the examples by varying both terms?

The [pointed promise](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7722363821) consists of all closed pairs (g,x) with g x =β x. Allow one move between any two values of a closed family (g(t),x(t)) satisfying that promise at every closed t. A partial computable invariant total on this promise must be constant on each family by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). This section shows a limitation of trying to prove its constancy by chains of such moves.

### Counting consultations

Suppose two terms agree modulo β after every closed substitution for t, allowing other variables held free. When running either at a specified closed t₀, count how often the machine consults t. Equivalently, run with t free, and only at an exposed head t supply t₀ to that occurrence with its arguments still pending. Continue in the same way, allowing calls to other occurrences of t. For each successful weak head observation the two counts agree. This concerns a marked parameter and pointwise agreement before supplying it. Ordinary β-conversion of two unmarked closed terms would not justify recovering such counts.

Here is the proof. If one open weak head computation diverges, this persists after every substitution. Otherwise the two open heads are both binders, matching variable spines, or both t spines. Indeed Ω makes a t head unable to reach any weak head constructor, and a suitable constant function of the indicated arity makes that same spine return a binder. A different displayed head or divergence is impossible. For matching binders or rigid heads use ordinary confluence on each closed substitution, opening the binders with the same fresh name. At two t heads use Ω to see equality of arities, since Ω has only itself as reduct. At every closed zero, meaning a term with no abstraction reduct, cancel the equal-length spines to get pointwise agreement of the corresponding arguments on all zeros. It extends to every closed t by [zero avoidance](zero-return.md#2-all-zero-arguments), applied separately to each equality with the other names free.

Hence supplying t₀ just to the exposed head preserves agreement on all closed substitutions for the remaining t. Repeat until the desired display. The same proof continues after any chosen descent. This uses only pointwise equality and never applies an ω-rule.

### Strict operators

Suppose at t₀ the operator applied to a fresh y exposes y with k ≥ 1 arguments, and x(t₀) reaches a binder. To expose the first binder in g(t₀) x(t₀), the calculation has to reach the head y in g(t₀) y and then reach the first binder of x(t₀) before using it. Up to each of these positions the same head steps occur with the argument still pending. If the two parts cost q and p consultations, respectively, the count is at least q+p. At x(t₀) alone it is p, so q = 0. Thus g(t) y already exposes that very y spine openly. Also x(t) exposes a binder openly. Divergence would persist at t₀, and an open t spine would, at Ω, be equated with itself applied to k further arguments. That contradicts the arity test.

If x(t₀) =β I then x(t) =β I openly. After the first binder the only obstacle to exposing its bare bound variable is a t head. But at Ω applying this binder to at least one argument and then supplying the remaining arguments must return a binder by the fixed equation. An Ω head cannot do so.

In particular every normal pair (λy.T(y), I) with T a binary application tree of at least two y leaves is isolated under these moves. To see this, evaluate g(t) I at t₀ down through its binder to the bare bound variable. Both displays must use zero consultations by the equality to I at every closed t. This evaluation traverses the whole normal tree of g(t₀) y. More explicitly, each exposed y with pending children is replaced by I, and the first pending child becomes the next head with the rest still pending. This visits all subtrees in left-to-right order and ends with one last I. With y free, the exposures of y at the necessary arities occur before each replacement, including at the leaves. None can require t. Thus g(t) y reduces openly to T(y). Since g(t) must itself expose a lambda to reach this result on a fresh y, this gives g(t) =β λy.T(y) openly, without η.

### Nonnormal pairs

At any pair (G,X) of §6, and more generally with the same G and any solution displaying the infinite unary tree, every such family through the pair has g(t) =β G and x(t) displaying that same tree for all t.

Indeed g(t) y exposes y M(t,y) openly by the strict argument. We have M(t₀,y) =β I with y free. Also x(t) exposes λa.a V(t,a) openly. A parameter head in the body would again fail at Ω, and the displayed arity follows from t₀. Thus M(Ω,x(Ω)) applied to V(Ω,M(Ω,x(Ω))) must produce a binder. In M(t,y), neither before the first binder nor just inside it can the first head be t, by this test at Ω. A head y or another incompatible display would fail at t₀ with y free. Hence M(t,y) reduces openly to I. This gives g(t) =β G openly.

The equation is now x(t) I =β x(t) for every closed t. After any openly exposed prefix of j unary layers, fill its j enclosing variables with I. The remaining term is convertible to x(t) for all closed t by applying this equation j times. If the next binder required t, this would fail at Ω. A t head just inside the binder would fail on applying to I once more. At t₀ the head and arity force precisely the next unary layer. Induction gives the whole open tree.

In the open computation to any such layer there is consequently no consultation of t. All closed substitutions have literally the same visit count on that path in this family template. Changing representatives costs at most a fixed factor by §1. Along any finite chain of moves these factors multiply to a constant. This rules out a chain between any two distinct m of §6, allowing both coordinates to vary. It also separates them from all ordinary fixed-point choices. A choice Y with g (Y g) =β Y g for every closed g gives a move to the identity operator, which is excluded by the strict argument.

### Boundary

The [candidate test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722611240) at the self-application operator remains incomplete. On the promise x x =β x with a binder reduct, expose λv.M. Weak head evaluation of M with v free must give a binder or v with a spine since M[x/v] reaches a binder. Bare v decides equality to I. A zero satisfying the same equation need never expose the first binder. The directed certificate x →* x x excludes a binder since the minimum parallel time to expose it would have to increase on reduction. An arbitrary join x →* V W with x →* V and x →* W does not, as (I I)(I I) shows. We have no total classifier here on the full pointed promise.

The strict operators with a binder solution already have a different view from the ordinary recursion, which can never expose that binder. They have infinite count. For the original question we have the cost constraint of §4 for **all** operators. It gives no discrimination on a path that never displays a constructor. Can one still obtain a finite observation of comparable work when the first difference of two proposed solutions is hidden forever behind the same divergent head?
