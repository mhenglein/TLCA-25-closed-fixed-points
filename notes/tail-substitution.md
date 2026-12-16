# All tails can fix all solutions until the representation changes

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7753894474) · [All tails](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7754064557) · [Projection](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7754147622) · [Review and checks](../reviews/tail-substitution.md)

Can an infinite computation in [Two exits §3](two-exits.md#3-if-termination-is-undecidable) act identically on the entire fixed set? **Yes, in pure β, at an operator with infinitely many distinct solutions.** Even on the whole periodic part all its tails act exactly like powers. This rules out an inference of termination using only those identities. It leaves open the possibility that they imply an infinite fixed count whenever two solutions differ.

For **every** rotation of length at least two this example fails the stronger test of actual β-equality. Comparison of classifier labels alone would pass vacuously here, since all such classifiers are constant on this fixed set. In fact for this operator different lengths give disjoint sets of answers across **all** infinite programs. And for operators satisfying a path condition in §3, one change of representation suffices to inject all closed β-classes into the fixed set using any infinite commuting program. The operator in §1 obeys the condition. There is no general reduction to that case.

Work with finite λ-terms, with equality by β alone and all terms closed except specified variables and expressions under binders. S(F) contains **all** closed solutions up to β. Put

    T(g,g x) = g(T(g,x))                                                  (1)

as an open condition, with g and x distinct free variables. Say T is infinite if it can expose arbitrarily many unary heads g. Use successive weak-head outputs Tⱼ →* g Tⱼ₊₁, starting at T₀ = T. Weak-head factorization and confluence give such outputs in the infinite case and determine the tails up to β. Each tail inherits (1) by cancellation at the free g. None of the comparisons of fixed inputs requires normal forms. The proofs are ordinary with selected equations checked on stdin.

## 1. An actual counterexample to forcing an exit

Use the [shared reversal](shared-operator.md#1-one-shared-binder) with exactly the following unmodified binders.

    D = λd h y.h(d d h(h y))       V(g,x) = D D g x
    A = λa.D D(a a)                F = A A
    T(g,x) = V(g,V(g,x))          Tⱼ(g,x) = V(g,gʲ(V(g,x))).

Indeed V(g,z) →³ g(V(g,g z)). This gives the stated outputs with an extra layer at each step. Also

    T(g,g x) = g(V(g,g(V(g,g x)))) = g(T(g,x)).

There is no finite exit. One contraction gives F → D D F. Hence V(F,z) = F z and the reversal equation gives F z = F³ z openly. It follows that

    Tⱼ(F,z) = F^(j+2) z.

Thus **every tail fixes every solution**. All periodic classes are the image of F and have period dividing two. Even there the phases agree with exponent −j modulo two. This uses the same F at every tail.

### Separation at F

Take a fresh variable z. For every u, each reduct of F u has application root, operator convertible to F and operand a reduct of F^(2i) u for some i ≥ 0. For precision, the first four weak-head steps end in

    F(D D F (F u)).

Before the last step the operand is u and the operator is a reduct of F. At the end the new operand is a reduct of F² u. Repeat at the head. [Weak-head factorization](../formal/FrontierResearch/WeakHead.lean#L284) gives the assertion for all reducts, since after a finite prefix the two children are reduced separately. In particular F z never reaches a binder or variable. Every reduct ends in z on following right children. To see this last assertion use induction on the size of a reduct of Fⁿ z for arbitrary n ≥ 0. At n > 0 its operand is a smaller reduct at exponent n−1+2i.

No two powers on z of opposite parity agree. Minimize the size of a common reduct over all such exponents. Exponent zero cannot meet a positive exponent, and two positive exponents give a smaller join at the operands, preserving the mismatch. Now put

    P = λp z.F(p p z)              W(a) = P P a.

Every W(a) unfolds to F(W(a)). We have P P ≠ F since P P z is fixed while F z is not. A reduct of W(a) before consumption of the last argument has operator convertible to P P and operand a reduct of a. After consumption it is a reduct of F(W(a)), by the same factorization. Minimize a common reduct of Fʳ(W(a)) and Fˢ(W(b)) over all r,s ≥ 0 and unequal a,b. A pending call cannot meet an F layer. Two pending calls would equate their tags. Two F layers give a smaller comparison by the operand rule. This proves **injectivity of W** even on nonnormal terms.

There are also infinitely many disjoint proper two-cycles. Put Ω = (λx.x x)(λx.x x). For r,s ≥ 1,

    Fʳ(Ω a) = Fˢ(Ω b)     iff     a = b and r = s modulo two.

Use the same descent allowing zero exponents in the necessity proof. A bare Ω a cannot meet a positive power because Ω cannot reach a binder but F can. Two bare applications equate their arguments. Sufficiency uses the cubic law. These conclusions concern actual classes. The [monoid on names](two-exits.md#4-why-residues-and-composition-do-not-decide-termination-on-their-own) served a different purpose, showing that a computable rotation action by itself need not decide termination. We have no undecidability result from the example here.

There is no promised classifier separating any two members of S(F) in this example. Indeed T is the double reversal, so [the common reset](shared-operator.md#1-one-shared-binder) gives one value on its entire image there. The calculation above says the image is all of S(F). In particular this construction cannot be an example of a finite count above one.

## 2. All longer rotations reveal a difference

Keep F from §1. Let m ≥ 2 and use Church tuples ⟨a₀,…,aₘ₋₁⟩ = λk.k a₀ … aₘ₋₁ with m-ary selectors Kᵢ, numbering from zero. Put πᵢ t = t Kᵢ and use the literal operator

    G = λz.⟨π₁ z,…,πₘ₋₁ z, F(π₀ z)⟩.

Let B(g,x) be **any** infinite program, and v any closed term. Write

    Uᵢⱼ = πᵢ(Bⱼ(G,v)).

The claim is that every such U is outside the image of W, and that the sets of all these U are disjoint for different m. The claim even permits different B and v in a comparison. It does not require commutation.

Follow weak-head reduction up to the next selected field. The computation of Bⱼ at free variables up to g with one operand replays before that g is used. That operand becomes Bⱼ₊₁(G,v). The projection therefore gives Uᵢ₊₁,ⱼ₊₁ if i < m−1, and F(U₀,ⱼ₊₁) otherwise. At every earlier stop the root is an application. Its operand is Kᵢ before the tuple consumes the selector. From then until selection finishes it is the **last field**, F(U₀,ⱼ₊₁). The operator at an earlier stop, applied to a fresh z, gives one of

* z applied to m fields,
* z itself,
* a term independent of z.

The first case holds while the tuple is being produced. During selection apply Kᵢ to the first m−1 fields and then z. None of these operators can agree with F or P P. Indeed on z those two always retain z and never reach a variable head. For P P this follows from the pending and exposed alternatives of §1, descending through any exposed F layers to the pending argument. Equivalently, z is retained since all binders in F and P use their argument, a property preserved by substitution and contraction.

Apply weak-head factorization through at most one revolution, stopping when the first outer F has been reached. Every reduct of any U is therefore a pending application as described, with the two children further reduced, or a reduct of F applied to another U. For the comparison with Fˢ(W(a)) allow also Fʳ around U with r,s ≥ 0. Pending operators on the U side cannot match either type on the other side. Two F layers would yield a strictly smaller comparison of the same kind. This proves exclusion of every W(a).

For different arities it suffices to follow right children to the first nonapplication. In any reduct of Fʳ U this **must be a selector of arity m**. At a pending projection with operand Kᵢ it is that literal normal term. A pending stop with last field as operand gives a smaller reduct of F applied to a U. An exposed F layer gives the same induction with altered exponent as in §1. Different arities cannot share a selector.

For any B satisfying (1) and any tuple v of fixed members, B(G,v) is Gᵐ-fixed because Gᵐ v = v. Thus each projection is F-fixed by the [open projection law](two-exits.md#2-one-open-equation). In particular every constant tuple of W(a)'s defeats **every** residue for an infinite B. One such B and one such tuple at each m already give infinitely many fixed classes missing the entire injection W. These comparisons use literal tuple introduction and elimination, without tuple η.

## 3. A single test carrying an arbitrary label

Use now an arbitrary closed F. Assume for fresh z that

1. F z has no abstraction reduct and does not reduce to z.
2. In every reduct of F z, following the operand at applications and entering bodies at binders ends at the free z.

Examples include the F of §1, any closed operator with no binder reduct, and λx.x x. The last operator can use its input as an operator too. This is related to the [rightmost reading of A132](returned-arguments.md#2-the-last-argument-may-be-consumed). We follow the path even through binders and test arbitrary productive programs after a change of representation.

Take an arbitrary closed label a. Use fresh binders in

    Rₐ = λb.b a b               Kₐ = λe.e Rₐ
    C(y) = λk.k(λd.y)           Gₐ t = C(F(t Kₐ)).

Thus C(y) Kₐ = y and (Gₐ t) Kₐ = F(t Kₐ) openly. At any X in S(F), v = C(X) is fixed under Gₐ. In fact C and application to Kₐ give inverse bijections of the entire fixed sets, since Gₐ always outputs a C term.

**Test.** For any infinite B and even arbitrary closed v, write qⱼ = Bⱼ(Gₐ,v) Kₐ. In every reduct of every qⱼ the path of condition 2 ends at the last b of a subterm

    λb.b a′ b,                     a →* a′.

This uniquely determines the β-class of the label from the terminal occurrence and its binding abstraction. Hence even two different computations, tails or inputs cannot have equal results at unequal labels.

**Proof.** First no qⱼ can reach a binder. The weak-head path goes through

    Gₐ (Bⱼ₊₁(Gₐ,v)) Kₐ → (λk.k(λd.F(qⱼ₊₁))) Kₐ → Kₐ (λd.F(qⱼ₊₁))
                      → (λd.F(qⱼ₊₁)) Rₐ → F(qⱼ₊₁).

Here Gₐ takes the whole Bⱼ₊₁(Gₐ,v) as one argument. Weak-head reduction of F z either continues forever or reaches z with a list of operands by condition 1. In the latter case continue at qⱼ₊₁ with those operands added to the existing stack. The four displayed steps recur before each such transfer. Thus weak-head reduction diverges.

In any reduct of F(qⱼ₊₁) mark whole copies of qⱼ₊₁. No mark can supply a binder. Exterior steps replay with z and internal steps just reduce a mark, even through copying and deletion. Conditions 1 and 2 give a **proper** occurrence of a reduct of qⱼ₊₁ on the path of the resulting term.

Use induction on the size of a reduct of qⱼ, simultaneously for all j. Before those four head operations are completed, weak-head factorization leaves a last operand reducing from Kₐ, λd.F(qⱼ₊₁) or Rₐ. At Kₐ or Rₐ the given conclusion holds literally, allowing reduction in a. At the middle alternative enter the body of the abstraction and use the preceding paragraph to descend to a smaller reduct. After all four operations that paragraph applies directly. There is no appeal to a bound on the number of layers a computation might expose.

Consequently with (1) and v = C(X) the closed map

    a ↦ B(Gₐ,C(X)) Kₐ

injects **all closed β-classes** into S(F). Indeed (1) and fixedness of C(X) give Gₐ-fixedness before projection. At a finite exit gⁿ x this same expression always gives X. For an infinite B at most one class of labels can give X, so even two prespecified different labels detect infinity by a failure of equality. This does not give an algorithm for detecting β-inequality. If only the infinite count is wanted, B can be any ordinary fixed-point combinator at g ignoring x. The direct recursion λr u.F(r r u) applied to itself and Rₐ works too by the same path argument.

### Limit

In §3 the path through F is an assumption on **all** reducts. Just keeping some copy of the argument alive will not justify following a uniquely determined occurrence through a join. For instance λx.Ω x I keeps its argument but the path ends in I. Allowing arbitrary representations in [the simultaneous tests](two-exits.md#3-if-termination-is-undecidable) is essential to this approach. At §1 even agreement of all the original tails with powers on all periodic inputs was insufficient. Under finite exhaustion above one and undecidability on (1), a single infinite B would have to preserve all the projections in §3 for every X and every label, without assuming the path condition. Can actual exhaustion force a common surviving occurrence in a comparison of two such projections? Neither the undecidability premise nor this last implication is proved. [Q001](../research/questions/Q001.md) is open.
