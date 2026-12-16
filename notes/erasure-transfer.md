# Erasing a variable after a long unfolding

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760717680) · [Bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760943036) · [Qualification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7760977257) · [Periodic control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7761210635) · [Checks](../reviews/erasure-transfer.md)

Work in finite untyped λβ, including nonnormal terms. A term **loses** a if it has a reduct without free a, equivalently any such representative by confluence. Take X,F closed. Write C(X,a) for any finite expression with the indicated parameters, allowing repeated occurrences. Other parameters can stay free. All replacements avoid capture.

**Bound.** Suppose C(X,a) loses a. There is an effective m ≥ 1 such that

    X →* Fᵐ V    implies    C(Fᵐ z,a) loses a                         (1)

for fresh z and any closed V. The same m works for all F and for all C whose loss has a given bound on inherited binder ranks. Applications in the hypothesis are literal. The F's can even vary up to β at different sites.

In particular, if **one** representative of a periodic point has forward unfoldings of unbounded depth, that point passes exactly the erasure tests passed by *every* deep point. A deep point lies in the image on closed classes of every power of F, allowing unrelated predecessors. Necessity uses (1) and substitution. Sufficiency uses periodicity. This includes literal forward returns X →* Fʲ X with j positive, also unfoldings with changing tails. There is no need for recognizable recursive halves or a fixed-point proof with a bound on the cost. One may change representatives before using this criterion, since loss is β-invariant.

[A142](slot-depth.md#3-the-remaining-erasure-question) gives such a minimum for particular tagged solutions by a different argument. Can finite fixed count imply this for **every** periodic point? A negative instance needs a periodic X and a C as above such that C(Fⁿ z,a) needs a for every n. Indeed in that case one can also specialize z to Ω without losing a, by lifting reductions past an inert zero. To get a single deep counterpoint use a canonical fixed point by the [finite cut](slot-depth.md#3-the-remaining-erasure-question). Section 4 rules out a strategy for building a finite invariant to prove the general implication. [Q001](../research/problem.md) remains open. The results here are ordinary proofs.

## 1. A finite part of the labelled reduction graph

Use the [dates of A015](../research/approaches/A015.md#dates-on-syntax-nodes). Start with zero on every node. At a redex with abstraction label r and application label s, substitute at each bound occurrence of label t with the argument root raised to at least max(r+1,t). Raise the result root to at least max(r+1,s). All raises take maxima. A step has rank r. Labels are inherited throughout a path.

For b ≥ 1 prune each subtree rooted at label ≥ b to an inert symbol ⊥. Use labelled reduction on these finite trees with the same pruning on every operation. Also allow replacing any non-⊥ subtree by ⊥. Each ordinary step projects to a step or equality. Below a pruned root the prefix is unchanged. A redex with visible application but hidden binder turns the application into ⊥. At a visible redex pruning commutes with copying and raising. In particular this projection does not require a bound on the rank of the ordinary step.

**Lemma.** Every finite pruned tree is strongly normalizing for this reduction with pruning. Consequently all the prefixes obtained from any given labelled source have a computable common size bound.

Here are details of termination. Work up to renaming bound variables, so branching is finite. Say SN for strong normalization. Give ⊥ root grade b. Root raising preserves SN. Steps after a raise lift to steps before it followed by the same raise, unless the whole term became ⊥ and has no step. The root grade never decreases in a reduction. Substitution puts the maximum of a variable's grade and the substituend's root grade on the copy, again pruning at b.

We use two elementary compatibilities. Reducing the template before substitution is simulated after substitution. Reducing an argument before substitution is simulated by reducing all its copies afterwards. These allow zero steps on invisible parts. At an existing redex, composition of two substitutions after freshening takes the same maximum at each inserted root in either order, including the increment from that redex. Raising the result commutes with substitution. Pruning a subterm also commutes in this sense. This proves both statements by descent to the indicated positions.

Prove two assertions by descending q from b to zero, in the following order at each q.

1. An SN head with root grade at least q applied to any finite list of SN arguments is SN. Application labels can be arbitrary below b.
2. Substitution of SN terms of root grade at least q for variables of an SN template preserves SN.

At b the head is inert and substitution is just pruning. For 1 at smaller q, before the first contraction on the application spine there are only reductions of finitely many SN components or prunings. Pruning a spine node leaves an inert head with a shorter spine. At the first spine contraction the head has become a binder of grade r ≥ q. Its body and the current argument are SN. Use 2 at q+1 for the body with that argument raised to r+1, then raise the result. Its grade is at least q+1. Use 1 at q+1 for the remaining arguments.

For 2 use lexicographic induction on the template's maximum reduction length and size. Proper components of a spine after substitution are SN by this induction. A variable head uses 1, allowing a raise at the variable or an unchanged inert head. A bare binder uses the body induction. For a binder with arguments, its immediate first spine contraction **in the template** gives a smaller reduction height, so its substituted contractum with the remaining spine is SN. The first spine contraction after substitution gives that same expression or a reduct of it, even after arbitrary prior steps within the body and arguments. This is precisely the two compatibilities above. Pruning a spine node or the binder leaves an inert head. Thus no infinite reduction is possible. This proves 2.

At q = 0 use 1 and structural induction to obtain SN for all trees. A finitely branching reduction from one tree now gives a finite tree of paths. Enumerate it and take the maximum size, counting ⊥ as one node. No feasible complexity bound is claimed.

## 2. Transport and replacement

One can transport a reduction of ranks < b across **any** finite prior reduction so that its residual path still has ranks < b. Use the parallel square with two sets of selected redexes. In a nested selection do inner ones first, retaining the choices made at the start. Project each set past the other, dropping common choices. In disjoint subterms use the separate squares. At a root selected on just one side, copy the other side's selections on the argument with the substitution and keep its body selections. A surviving selected redex keeps its abstraction label, even if its application label rises. If both select the root, use the smaller squares on its body and argument, then the common substitution. The same maximum calculation as in §1 gives matching labels. These are the [labelled projection rules](open-speed.md#2-transporting-a-supply-of-an-argument), before any pruning. Compose squares and serialize the residual selections inside first. When one endpoint has lost a, every further reduct on that side still omits it.

Take b strictly greater than all ranks in the given loss proof, and m the size bound of §1 for X. In any reduct of X, select disjoint sites such that on each path the **first m nodes starting at the root** are closed proper ancestors of the site. At least one of these ancestors has grade ≥ b, since otherwise the pruned tree has those m nodes plus at least one child. The first high ancestors of the selected sites form a disjoint set after removing repetitions.

Reduce every copy of X in C to the given reduct and transport the loss across that prior reduction. Each marked high ancestor is closed. Its root and the roots of all surviving copies stay high, so no such copy can supply a binder to a crossing contraction on the transported path. Exterior substitutions cannot act on free variables inside it. Ignore internal steps there and replay all other steps with arbitrary replacements below those marks which introduce neither a nor capturable variables. Surviving replacements still omit a. The same argument allows changes separately at each copy and different paths at the inputs. This proves the assertion on the first m nodes. Applying it down the chain of m right edges and replacing V by z proves (1). Convertible operators in the chain are sufficient by congruence.

Equivalently one can compare two closed terms by finding reducts agreeing to an arbitrarily long **application** prefix. Allow any common tree of applications with corresponding equal closed leaves or independent closed fillings only at depth at least n. Require this for unbounded n, with the two starting terms fixed. Each passes every erasure test passed by the other, by applying the preceding argument in each direction. In particular the test is insensitive to the number of simultaneous edits at depth n.

## 3. Where the bound stops

* **Conversion.** Use I = λx.x and Ω = (λx.x x)(λx.x x). Put F Y = λs.Ω(Y s) and X = λs.R with R = Ω R, for example R = W W with W = λw.Ω(w w). Then F X = X by β. For C(Y,a) = Y a the loss at X is immediate. Yet C(Fⁿ z,a) = Ωⁿ(z a) needs a for every n, since each Ω is inert at its arguments. Meeting X after consuming the input on the F side is insufficient. In fact the open calculation on that side can take just a bounded number of parallel rounds before meeting a reduct of X. With F written λy s.Ω(y s), first contract the applications of F simultaneously, then the resulting s redexes including the one for X inside the nested bodies. This gives λs.Ωⁿ R, also reached from X. There are infinitely many fixed points, for example by the [zero-operator count](open-speed.md#1-observation-and-cost) for Ω and the constant functions on those points.
* **A high open body.** Put P = λd x.(λy.d d y) x. Unroll P P in λx.P P x under each successive y without contracting any of the added gates. The added applications have high dates tending to infinity, yet each λy has date zero. In particular there is no bound on the number of low closed ancestors if arbitrary open nodes can intervene. A high open body can receive an argument by substitution. This disproves that attempted proof. Whether a separate bound on *edits that destroy a given loss* holds with separated closed ancestors remains open.
* **Changing the source.** Put A₀ = λx.I, Aᵢ₊₁ = λx.Aᵢ x. One parallel round with all binder ranks zero loses a in Aᵢ a, yet replacing A₀ by I defeats the loss. These are different starting points. Section 1 uses one fixed finite source X.

## 4. A periodic control for finite lists of erasures

A natural attempt at forcing more fixed points from a failure of transfer is to extract a finite invariant around the offending X. One might look for finitely many tests Cᵢ(Y,a), with any mixture of positive and negative requirements, all holding at X and guaranteeing loss in C(Y,a). Require each periodic Y satisfying these conditions to return to them after at least one and at most d applications of F. Even allowing finitely many branches with bounded positive return times does not always work.

**Example.** There is a single F, a fixed X and a failed transfer for which, for every finite list of tests and every d, some periodic point agrees with X on the list but its orbit contains more than d consecutive failures of C. This rules out such an invariant since repeated bounded returns starting at that point could never cross this stretch. Any finite union can be tested by matching all tests in all branches.

Use the following closed terms and templates.

    E = λd s.d d s d           L(t) = E E t
    D = λd y.L(d d y)          T(t) = D D t
    g(s) = λb c.c s            v(a) = λb c.b a
    F Y = λs.L(Y(g(s)))        C(Y,a) = Y(v(a))

We have L(t) →* L(t) E and T(t) →* L(T(t)). In particular L(t) and T(t) lose a exactly when t does. Here is a direct check of reflection.

For L(t) with any extra operands and an a-free endpoint, factor the path into deterministic weak-head steps and a suffix reducing the head binder and each operand separately, by [weak head factorization](../formal/FrontierResearch/WeakHead.lean). At every possible stopping point t is a complete operand, so it loses a. For T(t), before the first two head steps finish, t is still an operand. Afterwards the computation is at L(T(t)) and later stops retain T(t) as a complete operand. A smallest a-free endpoint of T(t) cannot be obtained in this last way since it would have a strictly smaller a-free reduct of T(t) inside it. This proves reflection. In particular none of the arguments uses head normalization of t.

For a nonempty binary word of length p write bᵢ = λx.I at a zero and bᵢ = Ω at a one. Write

    Hᵢ(u) = λs.s bᵢ u
    R = λr.H₀(H₁(…Hₚ₋₁(r r)…))
    h₀ = R R,    hᵢ = Hᵢ(…Hₚ₋₁(h₀)…)   for 1 ≤ i < p.

Then hᵢ = Hᵢ(hᵢ₊₁) with cyclic indices. Set Xᵢ = λs.T(hᵢ s). Since hᵢ(g(s)) = hᵢ₊₁ s, we have F Xᵢ = Xᵢ₊₁. Also C(Xᵢ,a) = T(bᵢ a), so loss reads precisely a zero. In particular two different periodic binary sequences yield inequivalent points by testing their first differing phase. Take X from the single zero word. This is fixed. Yet

    C(Fⁿ z,a) = Lⁿ(z(gⁿ(v(a))))

needs a for every n by reflection and the rigid free head, since gⁿ(v(a)) has normal form containing a.

For any finite list of positive tests at X, take finite losses. Mark the supplied h₀ for the one-letter zero word in each copy of X. Its halves are normal. A contraction of a mark exposes one H layer and a new mark, while other steps copy or erase marks, possibly under binders. Thus all the losses replay with sufficiently many initial H layers having the zero choice and any closed remainder. Take a word beginning with that many zeros.

Conversely, loss of a at the initial phase of any word implies loss at X. Replace the designated Ω entries of the word by the zero choice. Their internal steps are self-loops and they cannot supply a binder. This preserves loss. The resulting all-zero period can be tracked exactly as above, now producing p identical H layers at a time. Replace by sufficiently many layers over the single-zero call, obtaining the same loss at X by conversion. Hence every negative test persists. Append a block of ones longer than d to finish the example. A positive run of k zeros followed by j ones, j positive, has just one cyclic transition from zero to one, so its period is exactly k+j. The test separates all its rotations, giving points of every sufficiently large exact period and success fractions k/(k+j) tending to zero at fixed k.

The example itself has infinitely many fixed classes. Indeed every λs.T(t) for closed t is fixed.

If T(t) and T(u) have a common reduct, factor both paths as above. Each head state is in one of four phases with the following head binder and number of operands.

    D                    2
    λy.L(D D y)          1
    E                    2+j
    λs.E E s E           1+j       (j ≥ 0)

In the last two phases j copies of E follow the T operand. Different operand counts cannot meet, since the suffix keeps the spine. Moreover the four heads are pairwise inequivalent. At a single fresh input the first and third yield binders, the second and fourth cannot. The first and third at fresh d,y give L(d d y) and d d y d, with different head behavior. For the last pair, first note that L is injective even on open inputs. In a join of L(t), L(u) only the last two phases occur with t,u as the main operands. Their heads are already distinguished by a single input. Matching phases and counts thus give a join of t,u. Now the second and fourth heads at fresh y give L(D D y) and L(y) E = L(y). Equality would force D D y = y, impossible by head factorization. Matching early phases gives t = u by the last operand. Matching late phases gives a smaller common reduct of T(t), T(u) by the operand at the same position. A minimal join therefore gives t = u, with no restriction on either term. This proves the full injection.

## 5. Status

The successful direction in §2 uses a bound on **what a given successful test can still consume after prior reductions**. The [comparison obstruction](replication-rate.md#4-comparison-costs) bounds the cost on the X side of a join for a hypothetical finite count above one. Neither supplies the literal unrollings required here. The control in §4 rules out a general induction using finitely many erasure tests even when one starts at an actual fixed point. It does not exhibit a finite count or rule out extra conditions from finite exhaustion.

Can finite exhaustion force a common representative of each fixed class with arbitrarily long *forward* application prefixes agreeing with a minimum point as in §2, even if one cannot exhibit powers of F there? This would force agreement on all erasures. It would leave the case of distinct classes that already agree.
