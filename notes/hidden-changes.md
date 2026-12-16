# How many answers can changing one fixedness proof give?

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759765038) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759849352) · [Transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759952586) · [Example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7759999789) · [Review](../reviews/hidden-changes.md)

Work in pure λβ, with arbitrary finite closed terms including divergent ones. Write S(F) for all closed fixed classes of F. A closed family in a set is the range of a closed map on **all** closed inputs. Use tuples of maps for tuples of values.

* For **each k ≥ 2**, changing the implementation of one call in a proof of fixedness can give exactly k classes, counting all permitted changes, even nonnormal ones. All k lie in a single closed injection of every closed β-class into S(F). In fact **any** operator keeping one of these k points periodic either has just one fixed class or fixes that whole injection.
* For systems of equations with normal targets, including the test on implementations, a computable finite record classifies solutions up to chains of closed families. One family covers each part. If the solution set is finite, every solution has a normal form.
* If a closed decoder sends just one periodic point to such a part, and a closed map takes that part into S(F), then the composite must be constant on an entire image im Fⁿ at finite depth whenever S(F) is finite. The integer n is finite. The image can be infinite.

These are ordinary proofs. The [original count](../research/problem.md) is open.

## 1. What a normal target can inspect

Fix a finite system

    Bᵢ(Z₁,…,Zₘ) = Nᵢ

with β-normal targets independent of the Z's. A common list of extra rigid variables can be abstracted on both sides. No restriction is made on the B's. Consider closed solution tuples modulo β coordinatewise. Let I = λx.x and Ω = (λx.x x)(λx.x x).

**Record.** In each left side compute the full normal form by taking head normal forms and recursively visiting the arguments of each variable head, in order. Use the separate Böhm trees of the Z's on demand. A query names a coordinate and a child address. Its answer gives the entire prefix of binders, head variable (with its binding) and number of arguments at that address. Record the union of all queries and answers. Empty trees of queries are allowed. End this finite record at any as yet unqueried child with a hole, including at an unqueried root.

Here is the evaluation rule in detail. When control enters a copy of a parameter or one of its retained child closures, first expose its isolated head form

    λb₁ … bₛ.v T₁ … Tᵣ

with the surrounding names of that subtree still rigid. Then use the actual bindings and pending arguments. Consume binders in order, opening any remaining binders with fresh names. Place the r children with their environments above any older arguments. Follow v if supplied and otherwise display the variable spine. When recurring at a displayed argument keep the environment and clear the stack. Use ordinary head evaluation outside the designated parameters. No answers are requested inside an unused child.

For justification use the [segment simulation](double-trace.md#3-general-fixedness-proofs-and-normal-targets). Until an isolated binder or variable dispatch, head steps agree with the actual computation since all intervening pops use internal frames. At a binder the actual pop, or fresh opening, gives the environment for continuing the simulation. An isolated variable dispatch completes the query, including each of its pending operands, even if the actual head then changes. No divergent isolated search can occur on the successful run. Infinitely many internal steps or infinitely many successive binders before a variable would prevent reaching the required variable head. The search on a solution is finite by head normalization and recursion on the finite targets. One can carry out the simulation with finite terms and ordinary substitution. Confluence makes the answer and child classes at each query invariant, so the whole deterministic record depends only on the β-classes.

**Exactness.** A tuple belongs to the same part precisely when it displays these finitely many labels. Indeed the run can be repeated verbatim on those answers. Conversely the queries are made only at displayed positions. In a closed family staying among solutions evaluate first at parameter Ω. In each query the isolated computation to a variable head cannot use an inserted Ω as operator or head. Such an entry would never reach a variable. Thus that same finite display, down to the retained children, persists for every other parameter. This works also under binders, using fresh names. Hence the record is constant along every finite chain of overlapping families.

To go back, display the finite trees as actual reducts by doing the finitely many head reductions under their binders. Put a separate variable at each hole, applied in order to all of its local names. Supply the variables by projections from one closed tuple parameter, using any closed values if there are no holes. Every filling works by the run above. Abstracting each original hole body over its local names recovers the solution by β alone. Thus one closed family suffices. Filling just one hole by an arbitrary closed term there, ignoring the local names, gives an injection by comparing a common reduct along the rigid spines. With no holes the tuple is already uniquely specified by normal forms.

In particular any partial computable β-invariant classifier total on the solutions factors computably through this record on its promise. Apply [precompleteness](marked-answers.md#2-what-a-classifier-can-see) to the one family, then evaluate the classifier on the normal representative with each hole body I. A change in the hypothesis about the right side would matter. With an arbitrary fixed nonnormal right side [A105](joint-images.md#2-one-exceptional-equivalence-class) can represent any c.e. β-saturated predicate.

**Unions.** For a computably enumerable union of such tests, use one vertex per realized record with its test index. Join two vertices if their finite displays are compatible, meaning all labels at common positions agree. Filling the union of the displays proves that compatibility gives an intersection. Every family lies inside one of the vertices, by using a test succeeding at Ω. Thus finite graph paths give exactly the components under chains of families. Here and below enumeration means on syntax with saturation under β.

This need not give a decision procedure. Given any c.e. equivalence R on natural numbers, use three coordinates and distinct normal numerals. Include a test fixing the first and second entries at n,n for each n. For each enumerated edge n R m choose a separate numeral e and include the two tests

    (–, n, e),        (m, –, e)

where a dash imposes no constraint. They overlap each other, the first meets just the original vertex n and the second just m among the original vertices, and different e's cannot overlap. The equivalence on the original vertices is exactly R.

## 2. A test on all late images

Assume finite S(F). Let X lie in D₂(F), meaning that for every j there is a j-step predecessor in D₁(F), the intersection of the images of all powers on closed terms. In particular any periodic point works. Suppose the closed tuple V sends X to the solutions of §1. Let H be a closed map sending the **one part containing V(X)** into S(F).

For sufficiently large n,

    V(Fⁿ t) belongs to that part,       H(V(Fⁿ t)) = H(V(X))

for every closed t. Indeed apply the [depth theorem](visible-recursion.md#1-two-tests-for-infinity) to the composite tests Bᵢ(V(–)) at X, asking for the full finite normal targets. Thus for some n the closed family t ↦ V(Fⁿ t) solves all the tests. It includes V(X), giving the first assertion. A closed family of fixed points must be constant, since the finite exhaustive list allows a classifier distinguishing every class by positive search. This proves the second assertion. The same reasoning works with any component of the union version, using only one test. The first assertion with precompleteness already excludes recovering two distinct fixed points by H V.

**One cannot put a free variable in the last equality.** Let F have no power constant on closed inputs. Write Q for its normal code with Q I = F and use the [marked calls](return-phases.md#2-arbitrary-labels-and-codes)

    L = λd q a v w b.q I,        Pₜ = λr.r L Q t (r r),        Uₜ = Pₜ Pₜ.

For every n, U with tag Fⁿ z needs z, meaning that every reduct contains z free. Indeed, if a reduction lost z, no marked packet could survive since its tag would have to lose z too. At each activation of a packet mark its single successor one generation later. Other internal steps affect only tags. Cut a packet of generation g to F^(p−g) x at fresh x, taking p above all generations on this finite path. This gives Fᵖ x equal to the same closed endpoint. At an activation the cut equality follows from Pₜ L Q t w = F w. No assumption about root activity of F occurs in this replay.

Take V(t) = ⟨I,t⟩ with Church pairing, test the first projection for I, and use H(w) = U with tag the second projection of w. All H outputs are fixed even openly. For a concrete singleton example take the [contractive injection](passive-recursion.md#1-a-classifier-that-contracts-in-every-theory). Then H V Fⁿ is constant on closed inputs but still needs the input openly for every n.

## 3. Varying one active call

In a [proof of fixedness](proof-components.md#1-what-can-be-changed) mark applications and binders of X. Reuse the same marks in F X. Give F and the outer application ground color. When copying keep the colors. Require each contracted application and its binder to match colors, and require the two ends of the join to agree in color. A nonground color permits the following changes. Translate recursively, replacing a binder of that color by E applied to the translated abstraction and a call m u of that color by D m′ u′ with translated children. The test is

    D(E f) a = f a                         at fresh f,a.                 (1)

Each choice gives an actual fixed point by substitution and replay of the two reductions. The test belongs to §1. Its record can distinguish more than just the arity of D z a. For example D = I works both with E = I and with E = λf a.f a. The root labels queried in E differ. Every choice can be connected within its part to normal implementations.

Fix an integer k ≥ 2. Use the list classifier J of [A123 §2](finite-without-return.md#2-normal-generators) on **closed** terms. Give it the equivalence classes

    ℬᵢ = {M | M →* λx.x A₁ … Aₙ,  n > 0,  n ≡ i (mod k)}

and singletons elsewhere. Here Aⱼ can depend on x. The classes are disjoint by confluence. Enumerate all pairs from the same indicated block by finite certificates, repeating each link arbitrarily late. Use a default pair of equal positive examples. The [kernel proof](finite-without-return.md#reading-a-finished-forest) therefore gives k distinct labels vᵢ = J M on those blocks. Let Q be a closed normal code with Q I →* J, e.g. by guarding all applications by an extra variable. Use literal syntax

    B = λp q.p q,      C = λa b.b,       T = λu a b c.u,
    U = λs.s B Q C I T,        M = λa b c.U,          F = λx.x U,
    h₀ = λx.x I,
    A = λd.(λh.h I* ((d d)(d C M (J h)))) h₀,          X = A A.

Only the application x I and the binder of I* (a separate I) are red. Give all other sites ground color for now. Contracting A A exposes the h call, then h₀ I*, then the red call. It returns the ordinary I, which passes on the recursive part. Also A C →* C C (C C M (J h₀)) →* M (J h₀) →* λb c.U. Thus

    X →* (A A) (A C M (J h₀)) →* X U ← F X.

In the translation write h′ = λx.D x I. Then h′ (E I) = I I. The translated A therefore equals the following half with v = J h′.

    Aᵥ = λd.d d (d C M v),                 Xᵥ = Aᵥ Aᵥ.

At fresh z,a, D z a must expose z with n arguments. Divergence at weak head, an abstraction or a head a would persist after substituting E f, contradicting (1). The case n = 0 would give E f = f a, impossible by freshness and normality on the right. Hence h′ is in the indicated block at n. Every n ≥ 1 is possible by D z a = z I … I a with n−1 inserted identities and E f = λu₁ … uₙ₋₁.f. This proves coverage, including all nonnormal choices. For any closed v the **same** unfolding holds at Xᵥ. Thus freeing v directly gives a closed family containing the entire reconstruction image.

**Exact components.** Even if one insists on using precisely the components forced by the proof, take (λg.A_g ⋆ A_g) U instead. Write p ⋆ q for ((g π₁) p) q with πᵢ the five-place projections. In A use ⋆ at every application except x I. Use g π₃ for C, g π₄ for the I in h₀, (g π₅) ⋆ g for M and (g π₂) ⋆ (g π₄) for J. Leave I* literal. The projection syntax uses ordinary application. On both sides first reduce these macros to the previous expression, including decoding Q I by the same path, then do the transit on the left and expose the final application on the right.

The emitted U is a whole copy of the original tuple and aligns with the ground U. Hence every site of the tuple is ground, including the application in B that supplies each ⋆. In particular the firing binders d,h,x are ground. The red application and I* binder contract together and otherwise align only with their corresponding copies. At the repeated pair the two halves from the second half on the left align with the two original halves on the right, linking their red sites. No other ungrounded sites survive the preliminary reductions. Even if their colors are changed, (1) replays those reductions. Thus the same range is exact. The red push and pop take three visits including the x lookup in the reduced code. The unreduced ⋆ introduces one additional argument alias. The copy in J h is erased before inspection at each transit.

## 4. Exhaustiveness fails for every operator

First, v ↦ Xᵥ is injective. Each Xᵥ is a zero, meaning it has no abstraction reduct. Its weak head path emits one permanent operand per step forever. There are cofinal reducts

    (A_w A_w) U … U                with w a reduct of v.

One full development contracts the pending pair of halves and develops the labels. Finish the new operand to U and continue. Each advance extends a full development, giving cofinality by the [parallel triangle](finite-without-return.md#cofinal-finite-forests). To compare two calls, advance a joint reduct to one such stage. By [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) the other call emits exactly as many operands. Each can be stripped since its operator is a zero. At the pending pair its operator is a binder, so that pair can only have reduced separately. The halves agree up to β, forcing the labels equal at the rigid d spine. This finishes the proof of the exact count k over (1).

**One label hit.** If a closed map c takes any closed zero Z to vᵢ, then c takes **every closed term** to vᵢ. Advance a join at Z to a finished forest for that label as in A123. All payloads are in the blocks of §3, since both the starting payload and every printed end are. Expose the specified head of each payload. Mark Z on the path from c Z. It cannot supply a binder. By the [location of closed zeros](finite-without-return.md#3-reading-changes-of-the-input) every surviving mark is inside a payload, hence strictly inside the arguments of its displayed head. Every other closed term gives this same forest up to changes there.

The resulting abstraction is still the label. In fact at any node Hₚ(N,T) expand once to Hₚ(E(p̄), Bₚ₊₁(N) T) in the notation of A123. The B at the next level gives the same result on the new N since every link is available arbitrarily late. This equality holds with the protecting letter free, by comparing the abstractions, or directly by the link expansions. Apply at all the finitely many nodes, starting with the descendants. This is the [one-expansion argument](contractive-tails.md#what-one-expansion-does). Only the indicated changes to an existing forest are used.

Now let P Z = Xᵥ with Z a closed zero and v one of the k labels. Advance to the displayed cofinal stage. When lifting the path to a free z, no surviving Z mark can be inside the normal U,C,M. It cannot cover a binder or a spine with free head d under its binder. Thus either

1. a mark covers the pending pair with some number of trailing operands, giving P z = z U … U openly, or
2. all marks lie inside the two labels, including the possibility of none. Then P z equals A_b A_c followed by copies of U for open b,c in z. As A_b A_c →* (A_c A_c) U, this equals X_c. Injectivity shows c[Z/z] = v. By the one label hit, P is constant on closed inputs.

If P keeps Xᵥ periodic, apply the result to a returning power. A constant power gives just one periodic point, necessarily fixed. If Pᵈ z = z U … U then P z must itself reach head z by weak head evaluation. Any first exposed arguments of P z persist as the initial list on iterating. Hence each is equal to U by comparing rigid spines. P therefore fixes every X_w, including for nonnormal w. Even changing F cannot make these k answers exhaustive.

This test uses labels with unbounded computation inside an unused field. In particular missing-term arguments need care. We may arrange that from every representative of vᵢ every closed term W occurs in some reduct. List actual payloads, including λr.r W with further arguments for the desired residue. Use a [forward decoder](../formal/FrontierResearch/Generator.lean#L70) on computed normal codes to print them literally. The index guard t I I reduces to I at a numeral and can be removed before running the program. From any representative advance to a finished forest. Root expansion produces a node one level higher, which we can expand in turn. Reach a sufficiently late link with that first end and print the payload before reducing W. It would be insufficient to know just the equality of labels.

## 5. When changes cannot be joined even by other families

The connection of all the reconstructed points by an unrestricted family in §3 is special. Here is the opposite behavior, still with bounded matching calls along the ordinary demanded paths. Use fresh notation, inlining L.

    E = λd s.d d s d,      L(v) = E E v,
    D = λd.L(d d),         X = D D.

Use the proof from X to L(X), with the two D binders, the two d d applications and the starting application in one nonground color. The initial call takes just the push and pop and then control stays at E, with the hidden state never inspected. For h ≥ 0 and arbitrary closed t₁,…,tₕ the implementation f ↦ λk.k f t₁ … tₕ with decoder z ↦ z Kₕ gives

    Kₕ = λf u₁ … uₕ.f,           Aₕ = λd.L(d Kₕ d),
    Qₕ = λk.k Aₕ t₁ … tₕ,       Xₕ = Qₕ Kₕ Qₕ.

All are L-fixed. We distinguish X and each different h under even finite chains of closed families in S(L).

**An intrinsic descent.** Use the [ranks and projection lemma](open-speed.md#2-transporting-a-supply-of-an-argument) on ordinary head steps. Start with zero labels unless labels are inherited. Event rank is the consumed binder's label. Its successor is included by maximum at the root of each substituted argument and the root of the result, together with the variable and old application labels respectively. Arity counts supplied arguments just before a step.

Every L-fixed state S reduces to a literal (E E R) with j trailing copies of E, for some R = S modulo β. Join to L(S) and advance to the [cofinal forms](hidden-orbits.md#1-an-exact-calculation-under-a-head-computation) of that side (identity update). Here L is injective by the same calculation. This trace has arities

    j+2, j+1, j+3, j+2, j+4, j+3, …

The first event in each pair copies E. The second takes the state as first operand. Ranks grow by one per pair after any initial label discrepancies, by the rule above. In particular both events of arity k for large k have rank k plus a bounded error. By projection all target events have source matches with the same inherited ranks and arities, in order, and skipped source ranks are bounded. Hence in S itself there are exactly two events of arity k and rank at least ⌊k/2⌋ for all large k. There can be additional low-rank events.

Define S[k] to be the first operand just before the **second such high event** pops it, with labels retained. For all sufficiently large k this is again in the fixed class of S, by projection on the argument. Let d₀(S) be the supremum of ranks at arity-one events, with default zero. Set

    dₙ₊₁(S) = limsup_{k→∞} dₙ(S[k]),         σ(S) = limsup_{n→∞} dₙ(S)/n.

Use extended nonnegative values and ignore any undefined initial choices of k.

**Invariance.** A simultaneous reduction of ranks below b preserves every event of rank ≥ b and projects each matched argument by a simultaneous reduction with this same bound. Thus the d₀'s on the two sides with inherited labels are each at most the maximum of b and the other. The same inequalities hold for every dₙ by induction. Indeed the two high events correspond for large k, and restricting the projection to the selected argument preserves the bound through the descent. No cost is added for the number of descents. Also a change of initial labels by at most c changes matching ranks by at most c through all steps, since maximum and successor preserve this estimate. The selected high events again agree for all sufficiently large k, as both are within a bounded distance of k and all extra events have bounded ranks. Thus each dₙ changes by at most c. This allows resetting labels after the initial finite reduction. It proves invariance of σ under β.

For a family S(z) in S(L) at all closed z, the head computation cannot reach z. Enough leading lambdas in the filling would expose a binder, whereas every fixed state is a zero. Lift the reduction at Ω to the cofinal form above. All Ω copies still present must be inside R, since E is normal, E E admits a binder, and the larger spine prefixes have operator E E or an extension of it, never λx.x x. Thus the open term reaches (E E R(z)) followed by j copies of E. By L cancellation and L(v) E = L(v), R(t) = S(t) on **all closed t**.

Use this one lifted reduction at every filling. It gives a uniform projection threshold when the labels of the template are fixed and fillings are bounded in rank. The path uses only exterior steps. The selected operand for every sufficiently large k is therefore itself a family of fixed states, since it projects to R(t). It carries the same exterior labels across fillings. Interior labels may have changed but are never consulted in an exterior run. More precisely compare any two fillings with a common bound on their initial labels. For each chosen descent the new family may use several copies of the original parameter with different root labels. They are the same at each corresponding position in the two runs, since the parameter is never reached. The argument lifts again at Ω after forgetting labels. Induction gives equality of dₙ at the two fillings, proving constancy of σ on families.

**Values.** At X the first head event has arity one. With binder rank r it gives both D roots in the next hidden state rank r+1. At Xₕ the initial Qₕ event, h+1 projection events and Aₕ event have ranks r through r+h+2. The Aₕ pop puts rank r+h+3 on both Qₕ roots in the next state. In both cases an arity-one event occurs at the last pop before the E run starts. The remaining arity-one event of that E run has fixed bounded rank. Storing the state repeatedly can raise the label on its application root, but this label stays at the outer application through root steps on a zero. It cannot reach a consumed binder. The chosen operand therefore has exactly the asserted new ranks on the two recursive binders, and the initial steps repeat. This gives σ(X) = 1 and σ(Xₕ) = h+3. Thus even arbitrary families of fixed terms cannot bridge these examples. This is a class invariant, with no computability claim on the whole promise.

The two examples leave a precise gap. With a finite exhaustive fixed set every family collapses. Can the occurrence of **two** unequal answers to a single colored reconstruction then force an unbounded number of distinct answers, possibly by changing the proof itself? The finite image in §3 rules out deducing this just from the number of arities. Section 5 uses the special permanently repeated state of L.
