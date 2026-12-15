# Open invariants of forward orbits

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728256393) · [Exactness](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728283800) · [Return](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728551321) · [Classifier](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728564261) · [Systems](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7728506897) · [Checks](../reviews/open-invariants.md)

For every closed F there is a closed H with

    H(F z) = H z             with z free,
    H x = H y    iff    Fⁱ x = Fʲ y for some i,j ≥ 0.

The times may differ. Call the equivalence classes **components**. Equality is finite β-conversion, also for open arguments. Thus H distinguishes all fixed points. This fact by itself gives no further fixed points. Even a closed injection with just one periodic point can have infinitely many components.

**Three limits on using such an invariant.**

* We can put the codes H x for every F in one set C of closed zeros, for closed x. If a closed operator takes even one zero to C, it acts as the open identity or has exactly one periodic class. Thus two distinct codes cannot be common fixed points of any family of unary operators unless **all** terms are common fixed points.
* Positive search on syntax recovers a fixed representative from its code. A closed term cannot recover even two distinct ones. With n fixed classes, successive returns of two codes to two different fixed classes can give at most n−1 successive unequal pairs, counting the starting pair. The closed terms may change at every step.
* Given a computable classifier total and β-invariant on the fixed promise, we may choose the exact codes so that **no** closed map returns two fixed classes with different labels. There is no uniformity restriction on the map. A classifying algorithm reading syntax can still recover both labels.

The last distinction uses actual membership in the promised domain. A finite exhaustive list supplies a classifier by positive search. The results do not prove that two different fixed points of an arbitrary F must agree under that classifier. [TLCA 25](../research/problem.md) is open. These are ordinary proofs without any normalization hypothesis on F or its solutions.

## 1. Two exact invariants

First take the terms

    D_G = λd u.d d (G u),         Q_G x = D_G D_G x.

Unfolding once advances the state to G x. At a finite weak head stop, the final argument is Gⁱ x for some i ≥ 0. The operator there is D_G D_G or λu.D_G D_G (G u). Factor each reduction to a common reduct into a head prefix and a suffix reducing the two children separately, by [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). The final arguments give the required meeting. The reverse implication follows by unfolding. In particular, for G = F this is the advertised invariant. The outer zero in [A108](closed-choices.md#carrying-an-argument-around-the-recursion) instead keeps the times synchronized.

For the second construction use a closed normal code c of G. For example replace every application M N by j M′ N′ recursively and abstract over j. Then c (λr s.r s) reduces to G by restoring just those applications. Put

    A = λq.q (λr s.r s),
    D = λd a u.d d a (a c u),    P_G x = D D A x.

D is normal. There is a head path of three steps to P_G(A c x). In particular

    P_G x = P_G(G x).

The three head stops, before zero, one or two steps in a round, all keep the current final argument. The same proof gives the exact meeting criterion and both kinds of code have an infinite weak head computation. We call a closed term with no abstraction reduct a **zero**. An **unsolvable** has no head normal form, possibly admitting leading binders.

Every reduct of P_G x continues to a literal P_G v with v a reduct of Gⁱ x for some i, allowing extra decoder reductions before choosing v. Indeed the only initial redex outside the state is D D. Do a full parallel development, finish the other two head steps and restore the code. This takes P_G x to P_G(G x′) for x′ the developed x. Such rounds are cofinal by [the triangle argument](finite-without-return.md#cofinal-finite-forests). In detail, after a path of r parallel steps a full development on the source can be joined using at most r−1 further steps on the development side for r positive. Push that bound past the extra steps by parallel diamond and repeat. This includes reductions under pending binders.

**A change of operator.** For the first construction Q_G x = Q_L y also implies G u = L u openly at a fresh u. Here and below agreement on an applied variable does not license η. To check this, every reduct has form R v. Its operator R has the following grammar.

* It can be the application of two halves λd u.d d E(u), with independent reducts E(u) of G u.
* It can be λt.R′ B(t), with R′ another such closed operator and B(t) a reduct of Gⁿ t for some n ≥ 1.

The final v is a reduct of Gᵐ x for some m ≥ 0. These descriptions are closed under reduction. A self contraction creates one binder layer. Removing a pending binder substitutes into its B, adding exponents, with the same argument also applying inside another pending binder. Descend through all the leading binder cases in a shared operator. The final two halves give the required open equality. Conversely that equality identifies the halves up to β, so the meeting test suffices.

## 2. Lifting a single hit

Take closed unsolvables Z₁,…,Zₖ. Suppose an open row T(z), meaning an expression in k input variables, satisfies

    T(Z) = P_G u

for some closed u. Then one of the following holds **with the inputs free**.

1. T(z) = zⱼ B₁(z) … Bₛ(z) for some s ≥ 0.
2. T(z) = P_G(b(z)) for a single expression b.

For zero inputs only s = 0 is possible in the first case. The second case gives a closed lift on the entire input space. Wherever the output was P_G u, the value of b belongs to the component of u.

Join to the right-hand side and continue to a literal stage D D A v as in §1. On the left mark the inputs. Keep an expression with input names free, recording at each outermost mark a call zⱼ applied to a list of expressions. At the actual filling this call reduces to the marked subterm. Initially the lists are empty. Ignore steps inside a mark. Exterior steps substitute into the annotations too. If a marked operator supplies a binder, absorb the whole application into the mark, appending the expression for the argument. The new call at the original filling still reduces to the actual result. The open expression is unchanged in this case. This is the [unsolvable call argument](paired-feedback.md#2-projecting-the-equations). Application preserves unsolvability by head reduction, so no marked subterm can be inside the normal D or A. For zeros no argument is ever absorbed.

If a mark covers the root or a proper application prefix, restoring its call and the remaining arguments gives case 1. The two proper prefixes D D and D D A expose binders and cannot be marked zeros. Otherwise every surviving mark is in v, giving case 2, including the case of no marks. The same lift works from all earlier arguments even if some are later erased.

**Why the representation matters.** For Q_G at a zero tuple the second case instead permits a variable operator Q_{g(z)}(b(z)). Use the grammar of §1 at the join. A zero cannot cover R since R exposes an abstraction. A mark covering a pending body R′ B(t) leaves a bare input after all enclosing pending binders are consumed. A mark at the whole answer does the same. Otherwise marks are confined to state arguments, expressions B, or expressions E inside the halves. Restore the variables. Consume the pending binders and perform the first self-application and state step. The restored second half determines g(z) = λu.E₂(z,u), and the first contributes E₁ to the new state b(z). The restored E's still have no dependence on d, since the marks removed closed subterms. This yields the stated form. At each hit the open operator test of §1 applies. If G is normal, g(Z) u = G u forces g(z) u = G u by genericity. The reduction to normal form cannot enter a marked zero, and no marked zero can survive there. The protected implementation P_G obtains the uniform conclusion without this condition on G.

## 3. One common set of codes

Write Θ(X,Y) for the least applicative congruence on closed terms containing β and X = Y. Use a closed injection J with the contraction property of [A149](congruence-feedback.md#1-the-condition). Namely, let D(X,Y) be the theory generated by β and

    J(h X) = J(h Y)       for all closed h.

If X = Y follows in D(X,Y), then X =β Y. For X ≠β Y, D(X,Y) is strictly smaller than Θ(X,Y). An expression made by applying closed terms and values J(h X) in any combination has equal evaluations at X and Y in D(X,Y). Call such an expression guarded. Composition with closed contexts on the outside and arbitrary closed precomposition both preserve guardedness. A closed context with holes for whole expressions uses ordinary application by abstracting over its holes.

Use the [literal classifier implementation](contractive-tails.md#1-contracting-all-the-lists-together) with one list and no prescribed links. Thus J x exposes a binder. We use also its ordinary open injectivity. Here are details to avoid an inference from the ω-rule. In this implementation every printed pair is β-equal by the contraction argument. In the [finite forest comparison](finite-without-return.md#reading-a-finished-forest) allow finitely many extra free names in the initial payloads. Keep them distinct from the stage binder and rename all other binders freshly. Cofinal developments act on open payloads just as on closed ones. The bound head protects the payload at a completed block. The spine lengths distinguishing the pending cases and the tail induction are unchanged since the extra names occur only in payloads. Score by the indicator of the **open** β-class of the first payload. Each printed pair still has matching scores. The two readings of a common finished forest give equal scores, hence the original payloads agree openly. Only the closed contraction property itself will be used on theories.

Set

    C = { [P_J v] | v closed },          H_F x = P_J(Q_F x).

Every P_J b equals P_J(J b), hence is guarded as a function of the inputs in b. This proves the one-zero assertion of the introduction. If T Z belongs to C at a zero Z, §2 gives T z = z or T z = P_J(b(z)). In the second case every positive power is guarded, and any two periodic values X,Y agree in D(X,Y) by taking a common power. They coincide by contraction. Existence of a fixed point is the ordinary fixed point theorem.

H_F is exact even on open arguments. Equality gives Jⁱ(Q_F x) = Jʲ(Q_F y). Cancel the common iterates. Unequal exponents would equate a term reaching a binder with one having an infinite weak head calculation. Equal exponents give the exact test by §1. In particular H_F(F z) = H_F z openly. J itself has just one periodic point by contraction. Its H_J still has infinite range. For example the zeros Ω t at distinct normal t lie in distinct J-components by the same cancellation. Here Ω = (λx.x x)(λx.x x).

## 4. Recovery on a finite promise

Given syntax for H_F X with X fixed, even up to arbitrary β-conversion, search in parallel for a closed solution and a proof of agreement of its code with that syntax. Fixed points in the same component agree. Thus every successful answer represents X. This also gives a program recovering any partial computable β-invariant label total on that promise. It need not halt outside the promise.

By contrast, suppose a closed h sends H_F X,H_F Y to U,V. If X ≠ Y then

    Θ(U,V) ⊆ D(X,Y) ⊊ Θ(X,Y).

Indeed h after H_F is guarded. Thus no such h can recover even two different points, or exchange them. This argument does not require that X,Y be fixed. Even a common further iterate of F after h cannot recover X,Y or exchange them, since it can be included in h.

Start with any two different fixed classes. Allow each next pair to be obtained this way with **any** h for which both outputs are fixed, retaining only unequal pairs. The undirected edges given by all pairs in succession form a forest without repetitions. Otherwise the first edge of a cycle would already be provable from the later edges, contradicting strict decrease after the first edge. A fixed set of size n thus permits at most n−1 pairs, counting the start. In particular when 1 < n < ∞ some unequal pair has no such successor. For n = 2 neither ordering can have one.

### Blocking all detectable disagreements at once

Take any computably enumerable relation R of pairs of closed terms. Construct a waiting name w by [precompleteness and self-reference](../research/approaches/A019.md#a-general-waiting-argument). Search for a listed equality derivable in the theory with the one extra equation w = K I, where K = λx y.x and I = λx.x. All derivations are finite. On success return K I. Concurrently search for an abstraction reduct of w, returning Ω if this wins. That return is impossible by confluence. This uses the literal code of w inside a computable program, with no quoting operation on arbitrary λ-inputs.

If R consists of true inequalities the first return is impossible too. It would make the extra equation true by β and hence identify the listed pair by β. The continuing search implies w is a zero, and the extra equation protects all of R. If R contains any equal pair the first search succeeds and w =β K I. This is a single-equation version of [protection](../formal/FrontierResearch/Equations.lean#L146).

Use instead

    Hᵂ_F x = P_J(w(Q_F x)).

In the sound case w(Q_F x) is still a zero and application of w cancels by confluence, also for open arguments. Section 3 gives exactness. In the theory with the extra equation **all** these codes on closed arguments agree, even across different F. In the unsound case the codes are already constant by β.

For a partial computable classifier total and β-invariant at the fixed inputs of a given operator, enumerate pairs of certified fixed inputs receiving different labels. R is sound. Thus no common closed context can take two codes to two of those differently labelled answers. Even separate finite lists of codes of the same length can be used as inputs to that context. With an actual finite exhaustive list this prevents every unequal pair of returns, for a choice of w depending on the list. The syntax search still works for the protected coding. Nothing shows that the original fixed inputs themselves can be put in place of those codes in the extra equation.

## 5. Periodic solutions of a finite system

Let T have k ≥ 1 rows in k variables. Suppose some positive power sends a tuple of zeros to a tuple in Cᵏ. For instance just **one** periodic tuple in Cᵏ suffices. Then every row of T itself, on free variables, is either a projection zⱼ or P_J(b(z)). Indeed no open row can expose a binder, since that would persist at the final step. Hence T preserves zero tuples. A variable head is replaced by a zero with its arguments. A divergent weak head run persists. Apply §2 at the last step.

Draw an edge i → j for each projection row. On a cycle the values are simply rotated. The following gives the **entire periodic part**.

* Take one arbitrary closed class per **vertex** of the projection cycles. There is exactly one periodic tuple extending the assignment. T acts on these free entries by the displayed rotations.
* Fixed tuples therefore have one free class per **cycle**. If there are no cycles, there is only one periodic tuple. Otherwise the fixed tuples admit a closed injection from all closed β-classes. The parametrizations and their inverses are given by closed terms.

To prove this take the least common multiple l of the cycle lengths, using 1 when there are no cycles. Every Tᵐ for m a positive multiple of l fixes the cycle coordinates freely. Freeze those coordinates at their assigned values. Solve the remaining simultaneous equations for Tᵐ by ordinary fixed point recursion on the Church tuple, using the assigned values as parameters. Empty systems have just the empty tuple.

For uniqueness take a power of Tᵐ of exponent at least k. Each path from a remaining coordinate has reached either a cycle coordinate, now constant, or a guarded row whose precomposition remains guarded. Thus all remaining outputs agree in D(X,Y) for any two proposed solutions X,Y packed into Church tuples. Here the frozen coordinates are literal constants and the other initial inputs are projections of the packed tuple. The resulting tuples agree in D(X,Y), so contraction gives X =β Y. Since the extension obtained at l is also fixed at m, it is the unique extension at every such m. Every periodic tuple is fixed at some such m, which proves the description. Rotating a periodic tuple gives another periodic tuple with the rotated free values, as required. In the fixed case varying one free cycle gives a closed injection by projection. Any computable invariant total on the fixed tuples agrees on its entire image by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

In particular even two visits of an arbitrary orbit to Cᵏ suffice, by using the first visit as the initial zero tuple. A proposed bound on all periods by the return time of the initial tuple was false. A swap fixes a diagonal tuple and still has two-cycles.

## 6. Unsolvables that can expose binders

Suppose instead that Tᵈ takes some tuple of unsolvables to Cᵏ for d ≥ k. Then there is **one periodic class or a closed injection into the fixed classes**. In particular for one row a single visit from any unsolvable suffices.

Again no open row can expose a binder. Such rows preserve unsolvability on unsolvable inputs by the head alternatives in §5. By §2 every row of T has one of two forms

    P_J(b(z)),              zⱼ B₁(z) … Bₛ(z)      with s ≥ 0.

Draw i → j for each of the second kind, recording the argument list. With no directed cycle all such paths reach a coded row within k−1 edges. No row can then have s > 0. Indeed at the last visit follow its path back one iteration per edge. The coded row is reached with at least one iteration left. Thus the answer has a zero applied to a nonempty list. Such a term cannot be a code, since its immediate operator stays a zero in every reduct, whereas in the stage of §1 the immediate operator exposes a binder. The proof of §5 now gives just one periodic tuple.

### A cycle gives an injection

This argument works even with arbitrary rows elsewhere. For a cycle consisting just of projections set all its entries to the label and solve the other rows by ordinary tuple recursion. Otherwise choose one cycle with a nonempty list somewhere. Write Rᵢ for the chosen right-hand sides of all rows, cᵢ = λx₁…xₖ.xᵢ and

    V = λv p.p (λu.R₁*) … (λu.Rₖ*),
    Xᵢ(t) = V V cᵢ t.

The star replaces every variable zⱼ by v v cⱼ u. The binders are fresh and t is an arbitrary closed label. Head steps take Xᵢ(t) to Rᵢ(X(t)), proving fixedness on all rows.

At a chosen cycle row, follow through any bare projections to the first nonempty list. Before that first list is exposed, each head stop keeps t as final operand with an operator able to reach a binder. This includes the computation of the selector. After exposure the term has form

    Xⱼ(t) B₁(X(t)) … Bₛ(X(t)),          s > 0.

All calls on this cycle are zeros. Their deterministic head computation passes around the cycle forever, retaining old arguments while setting up each next call. In particular the immediate operator of the displayed application is a zero.

If distinct labels had equal answers at any chosen cycle row, minimize the size of a common reduct over those rows. Weak head factorization down to the first nonempty list on each side allows two alternatives. A stop before exposure retains a reduct of the final tag and the ability of the operator to reach a binder. If exposure is reached, all subsequent reductions preserve the application spine just displayed. The alternatives cannot agree. Two early stops identify the labels. Two exposed stops use the same next row and list length. Peeling that spine gives a strictly smaller common reduct for the next row. This excludes every collision and proves the closed injection into actual solutions.

### Depth k−1 does not suffice for the structural inference

Take k ≥ 2, index from zero and use any C₀ in C. Choose the rows

    x₁ x₀,    x₂, …, xₖ₋₁,    C₀.

Start the last input at λu.C₀ and all others at Ω. At depth k−1 all entries are C₀, since the first row then receives the initial last input as operator. There is no cycle of variable heads. Yet a fixed tuple has remaining entries C₀ and first equation x₀ = C₀ x₀. This has a closed injection of solutions by [A108](closed-choices.md#carrying-an-argument-around-the-recursion) with update I. Thus the short visit does not give the acyclic uniqueness conclusion. It does not refute the counting dichotomy at short visits.

## 7. What is missing

The class C was chosen for the obstruction. An arbitrary fixed point need not occur there, and a component code is not a solution of the original equation simply because its input was. Even allowing a new closed map for each pair does not invert this coding. For finite exhaustion the decisive question is whether there is a different exact open invariant whose values on fixed inputs can be returned to different fixed solutions **repeatedly**, or a direct way to prove classifier agreement without such a return.
