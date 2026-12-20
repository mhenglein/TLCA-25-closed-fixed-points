# Finite fixed classes after collapse of the tagged family

20 December 2026 · [Issue 149 claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7877115124) · base `2bc131d9373a716dadbb27160c5318b5f3fa0674`

Exploratory draft. The target is [Q001](../research/problem.md). For any closed untyped λ-term F write S(F) for the classes of **all** closed terms X with F X =β X. Use full finite β conversion up to α throughout. No normal form, solvability, extensionality or bound on syntax is assumed.

**Q001 remains open.** The strongest test using the second solution is [§8](#8-no-exceptional-solution-in-the-return-test). A single comparison removes the exceptional row of the earlier range obstruction. It applies to every fixed answer under finite exhaustion. The control Ω shows exactly why failure of all these returns need not settle the count.

* [§§1–2](#1-a-finite-test-for-carrying-a-count-through-a-recursive-call) give an arithmetic contradiction condition and exhibit a specific failed premise for every proposed finite example on a presentation with the same fixed count.
* [§§3–4](#3-what-a-particular-proof-of-the-other-solution-can-discard) give finite tests on any actual fixedness proof, including changes preserving the original class at one parameter value.
* [§§5–7](#5-two-stronger-observations-of-a-second-solution) test hidden states, even in some divergent computations. Failure can imply a closed injection into the canonical fixed classes alone. Hence C022 has to pass these tests despite its extra fixed classes.

See the [author checks](../reviews/universal-dec20.md) for bounded experiments, two auxiliary Lean calculations and the scope of the arguments. The results on λ-terms are ordinary proofs for review.

## Route

Assume 1 < |S(F)| < ∞. For D = λd p.F (d d p), [tags under need](tag-need.md#4-finite-counts) gives one class A of D D P for all closed P, while every reduct of D D p keeps the free p. Every closed normal tag must occur in a reduct. Pick a fixed class B distinct from A. Test whether an actual finite conversion F B =β B can connect B to the constant family. The eventual [occurrence theorem](one-power.md) and the [directions forced using a second class](unreadable-cycles.md#if-all-the-y-values-agree) are prior work. A sufficient target by [A073](../research/approaches/A073.md) is to find, for each closed Z, a closed H taking Z to one solution and some input to another. Another sufficient target is a construction of infinitely many distinct solutions from two. If either route works, check that arbitrary β-equivalent spellings, arbitrary closed inputs and all choices of the finite table are covered.

Test each step against the injective singleton [C010](../research/claims/C010.md), the canonical collapse [C022](../research/claims/C022.md), and the limits of [stable recursion](stable-recursion.md). A claim using only need, the presence of tags, or a denotational equality must survive those controls. A failed bounded check is UNKNOWN.

## 1. A finite test for carrying a count through a recursive call

Use the [open collision equations](paired-inputs.md#1-keeping-the-input-free). With finite fixed count there is a fixed class a and a closed binary M with

    M(z,a) = Fʳ z = M(a,z)                     (r ≥ 1)

at a free z. Here a comes from that argument's own tagged family. We do not identify the classes chosen by unrelated programs. In particular a need not have been identified with A in the route above. Choose any other fixed class b. Conversely, for an argument based on a *particular* collision, we need only the two axis equations and these distinct fixed points.

Fix m ≥ 2. Nest M in a complete binary tree of height h with 2ʰ ≥ m+1. Leave m+1 leaves as arguments, filling the rest with a. The resulting P on each axis returns G z for G = Fᵈ, d = hr. Indeed at each level only the branch containing z is active. We can use any P with these axes instead. In particular the calculation below does not need term sizes or a computable list of solutions.

Write T(u,v,x) = P(u,v,…,v,x) with m−1 copies of v. Choose a **single closed** J and for each x a vₓ with

    J y = T(J y,y,a)    for every closed y,
    uₓ = J vₓ,           vₓ = T(uₓ,vₓ,x).                               (1)

Ordinary self-application gives J with y as a parameter, then gives vₓ even as a closed function V of x. The fixed points used in this construction solve the displayed auxiliary equations. They are not assumed to solve the original one. In particular uₐ = vₐ, but this common value need not be a.

For an integer-valued function c on closed β-classes, test the following identity at only the indicated cells. No computation of c on arbitrary inputs is required.

    c(T(u,v,t)) = c(G u) + (m−1)c(G v) + c(G t) − m c(a).               (2)

On a single P axis the corresponding sum over the m+1 inputs is automatic. The proposed extension adds the effects of the inputs at once.

**Obstruction.** Suppose (2) holds at (uₓ,vₓ,t) for x in {a,b}, t in {a,x}, with each of c, c ∘ G, c ∘ J and c ∘ J ∘ G in place of c. Then

    c(b) − c(a) = m [ c(G vᵦ) − c(G vₐ) − c(J(G vᵦ)) + c(J(G vₐ)) ].   (3)

The same argument works modulo m. Thus a bit separating a and b cannot pass the twelve tests at m = 2. Equivalently, a way of extending a separating bit through these few cells for **every** putative collision would exclude finite nontrivial count. Section 2 tests the proposal on a presentation available for any F.

**Proof.** Put f = c or c ∘ J. At the two cells with a given x, subtract the t = a equation from the t = x equation, first for f then for f ∘ G. Since G x = x and G a = a,

    f(vₓ) − f(uₓ) = f(x) − f(a) = f(G vₓ) − f(G uₓ).

Replace f(G uₓ) in the t = x equation. This gives

    f(vₓ) − f(a) = m [f(G vₓ) − f(a)].                                  (4)

Subtract (4) at a from (4) at b. Subtract the result for c ∘ J from the result for c. On the left use J vₓ = uₓ and vₐ = uₐ. This proves (3).

Only c and c ∘ G were needed to derive (4) for c. In particular these first tests can give c(vₓ) = c(a) and c(uₓ) = c(x) modulo m. The second class matters exactly here. Under the first tests for a separating bit, J must then **separate two values that have the same bit**. Moving a count through this one recursive call is a genuine extra condition.

## 2. The calculation fails after that call, even on a count-preserving presentation

Here is a control that applies to **every hypothetical finite counterexample**. It is conditional on the ordinary [forest argument of Cross readings §§1–3](cross-readings.md#1-the-presentation-and-its-count). Its presentation H has the same periodic action as F up to bijection, with no restriction to named inputs. In particular the fixed counts agree. The proof there defines an additive map D on the free abelian group on all closed β-classes, satisfying D[H y] = [y]. This is a mathematical reading of a term, not a λ-program.

Apply §1 upstairs at H. Thus a,b now name different H-fixed classes, G = Hᵈ and the P axes hold **openly**. Put L = Dᵈ and write e(y) = [y] − [a]. The result of [Cross readings (1)](cross-readings.md#3-a-theorem-about-open-equations), with one active input per group and all depths d, gives

    L e(G y) = e(y),
    L e(P(y₁,…,yₘ₊₁)) = ∑ᵢ e(yᵢ).                                         (5)

We use no assertion about arbitrary non-open axis laws. For r ≥ 1 take cᵣ(y) to be the coefficient of [b] in Lʳ e(y). Then cᵣ(a) = 0 and cᵣ(b) = 1. Equation (2) holds at **all** triples for cᵣ by applying (5) first, then Lʳ⁻¹. For r ≥ 2 it also holds for cᵣ ∘ G = cᵣ₋₁. At r = 1 this second test would read the unprocessed output.

**Exact failure.** For every choice of the recursor J satisfying (1), every solution v = vᵦ of (1), u = J v and every r ≥ 1, the left side of (2) minus the right side at (u,v,b) for cᵣ ∘ J is

    1 − m + m · 1{J a = b}.                                               (6)

Here 1{·} is 1 for a true equation and 0 otherwise. The discrepancy is 1 modulo m. The violation does not disappear at large depths. In particular the first six tests for cᵣ and cᵣ ∘ G can all succeed and one specified test for cᵣ ∘ J still fails. The letter J is the recursor of (1), unrelated to the list classifier in the source.

**Proof.** For every closed x, (5) gives

    L e(J x) = e(J x) + (m−1)e(x),
    L e(u) = e(u) + (m−1)e(v),
    L e(v) = e(u) + (m−1)e(v) + e(b).                                   (7)

Thus J x = b implies x = a, by the first equation and L e(b) = e(b). Both u,v avoid a and b. Indeed v = a contradicts the third equation since e(u) + e(b) has positive coefficient at [b]. If u = a or b, the second equation gives v = a. If v = b, (7) gives e(u) + (m−1)e(b) = 0, again impossible. Also G y = a or b implies y equals that same letter by (5).

Write

    W = e(v) − e(G u) − (m−1)e(G v) − e(b),
    W′ = e(J v) − e(J(G u)) − (m−1)e(J(G v)) − e(J b) + m e(J a).

By (7), L W = 0 and L W′ = W′ + (m−1) W. Consequently Lʳ W′ = W′ + (m−1) W for r ≥ 1. The coefficient of [b] in W is −1, and in W′ it is m · 1{J a = b}. This proves (6). All comparisons in the proof concern classes. No assumption was made that the terms have special literal spellings.

**Where the extra information sits.** For any x in (1), even without fixedness, subtracting the two readings gives L(e(vₓ) − e(uₓ)) = e(x). This proves V injective on all classes. Eliminating uₓ gives

    (L² − m L)e(vₓ) = (L − I)e(x),                                        (8)

where I denotes the identity on the group. For any H-fixed x, Lʳ e(vₓ) = mʳ⁻¹ L e(vₓ) for r ≥ 1. So **all** fixed classes yield identical zero readings modulo m on their V images after two steps. Yet Lʳ e(uₓ) = Lʳ e(vₓ) − e(x) for r ≥ 1. One and the same closed J recovers every distinction at the level of these residues. This gives no β-inverse on the V image. In particular neither new value at b is a third solution. By (7) and (8) both have unbounded integer scores, in contrast with every periodic H-input.

### A control without assuming a finite counterexample

If F already has the open binary axes at a fixed A with exponent k, the lifted H has open binary axes at the corresponding fixed a with the **same** exponent. This gives a nonempty test even when the count is infinite.

Write H y = ⟨F(π₁ y), C y⟩, where C is the list classifier in the lift. First make a binary N with N(z,a) = C z = N(a,z) openly. In the [list notation](finite-without-return.md#2-normal-generators) choose a level i printing the diagonal (a,a). Use a different name for the free receiver. At level i take

    Hᵢ(x, Bᵢ₊₁(y) Gᵢ).

At y = a this equals Bᵢ(x) by expanding the tail. At x = a it equals Bᵢ(y) by expanding the front of Bᵢ(y). Transport the two readings one level up at a time by putting the current expression in the child position of a front expansion. Close the receiver at level zero. The two reductions do not inspect z. Thus a binary operation for H is

    ⟨ M(π₁ x,π₁ y), N(Hᵏ⁻¹ x,Hᵏ⁻¹ y) ⟩.

Indeed Hᵏ z has precisely these coordinates on either axis. This calculation uses the pair displayed by H, without expanding z as a pair. For F take [C022](../research/claims/C022.md). Use the [two-entry operation](axes.md#a-direct-test-on-the-canonical-example) with the common class of the prints as centre. Both single-axis reductions work with a free operand, by front and tail expansion just as above. This gives the axes at k = 1 and another actual fixed point, with infinitely many fixed classes in this control. No claim is needed that an arbitrary choice containing code for a particular F is the specialization of a fixed point combinator. The singleton from [C010](../research/claims/C010.md) has need and the tagged collision but supplies no distinct b. Taking b = a makes the left side of (3) zero. Formula (6) explicitly required b ≠ a.

## 3. What a particular proof of the other solution can discard

This test uses a finite β-conversion of the second solution itself. It applies to any solution X, with no restriction on the form of F. Choose a finite join

    X →* R ←* F X.                                                       (9)

We will replace whole subterms of X by a single fresh name p, also at their corresponding sites in the right input X. We keep all of F. Replay each recorded step unless the redex is hidden at or below a replacement, in which case skip it. Demand the **same open endpoint** on both sides. The test refers to this literal replay. It does not decide whether a different conversion could work.

**Result.** There is a unique largest set of nodes one can remove in this replay. It can be computed with a finite set of implications, even for steps under binders and steps copying or erasing arguments. Write X[p] for the resulting template. Then

    F X[p] = X[p]                   with p free.                        (10)

If S(F) is finite, X[t] = X[s] for **every closed** s,t. A nonconstant family therefore gives infinitely many genuine fixed classes. The test also permits requiring some nodes to stay and forbidding certain roots of removed subtrees.

### Proof

Work with positions in each successive tree on each arm separately. Take bound names up to renaming, for instance via de Bruijn indices. Give each position a bit meaning that the node is retained. A retained node keeps its constructor or variable, with children given by the same rule. Replace a first omitted node by p and omit its entire subtree.

Use the following implications. A double arrow means both directions.

* Retaining a child implies retaining its parent. Retain the outer application of F X and every node of its F. Equate the bits of the two initial copies of X and those of the final copies of R, position by position.
* At a contraction (λx.M) N, retaining the application implies retaining its operator binder. Off the redex, equate corresponding bits before and after the step.
* In the result M[x:=N], equate the bit at any surviving body node to its original bit. In a copy of N substituted at a particular occurrence of x, the bit at **each** copied position is equivalent to the conjunction of the bit at that occurrence and the bit at the source position in N. Indices may shift without moving these positions. There is no output condition on an argument that gets erased.
* To forbid cutting at a particular initial position, retaining its parent implies retaining that position. For the root just retain it. This allows a forbidden position to disappear inside a larger cut.

Each clause has the form “all of these bits imply this bit” after splitting a conclusion that is a conjunction. Start with the required bits. Add each consequence while possible. There are only finitely many positions. Every added bit belongs to every solution by induction. The terminal set satisfies the implications, hence is the least retained set. One may maintain a count of unsatisfied premises per implication and process each premise once.

Check the step at the redex. If it is omitted, all its descendants are omitted, and so is the entire result by the body and copy rules. If it remains, its binder remains, so the same step contracts. An omitted x site becomes p regardless of the argument. A retained x site receives the partially retained argument. The conjunction is exactly this condition. No other site of the body changes except for capture avoidance. The reasoning is reversible for this replay, since p is fresh and cannot be captured or already present. At the endpoint two masks on the same original tree agree exactly when their pruned trees agree. This proves the maximality assertion and (10), including the empty paths. The closed family is fixed by substitution in (10), so [A073](../research/approaches/A073.md) makes it constant at finite count. If some filling is X up to β then so are all closed fillings.

### Failed recovery argument

I first tried to conclude X[t] = X just from constancy on closed inputs. Different subtrees were replaced by the same p. They need not all be closed or equal. The inference based only on the local proof and constancy fails.

For a control, take the identity as F and a classifier C identifying all diagonal Church pairs into a single class and leaving every other class separate. Such C is supplied by the same [partition theorem as C010](../research/claims/C010.md#construction) applied to the one nonempty set of closed terms β-equal to ⟨t,t⟩ for some closed t. This set is saturated and enumerable by finite joins. Take X = C ⟨I,K⟩ for I = λx.x and K = λx y.x. Use the empty left path and just the outer contraction on the right. Require retention of all sites except the two pair entries and their subtrees. Now the largest cut gives C ⟨p,p⟩. This is constant on closed fillings and never X, by both projections and I ≠ K. The identity has infinite count, so this control refutes only the local inference.

## 4. A replay which recovers the original class

Give the positions of X nonnegative integer weights w, using the same weights in the two initial copies. Put zero elsewhere. Write Xʷ(p) for the term formed by enclosing the translation of each subterm T at position i in wᵢ applications of a fresh variable p, as in p(p T′) for weight two. This time **every** recorded step must work, inside the surrounding applications of p.

This defines an explicit integer matrix A with one column per node of X. Propagate linear forms in the weights along each path, initially as above. At a step (λx.M) N use these rules.

* Record the label of the operator binder as a row required to vanish. The operator needs to be a literal binder.
* At every substituted occurrence of x, add its label to the **root** label of the incoming copy of N. Leave the internal labels of that copy alone. Discard erased arguments. Retain all other body labels.
* Add the label on the application being contracted to the new root of the result. Leave all labels outside the redex unchanged.

At R also include as rows the left minus right differences position by position. Then A w = 0 is necessary and sufficient for this literal replay with the same final term. Indeed p is fresh, the only obstruction to a prescribed contraction is a positive label on its operator, and the two additions describe exactly the surrounding applications after substitution. One can recover all labels of the endpoint by stripping the leading p applications at each node of the original endpoint. This works even if the result of the step is a variable or a binder. In particular a weight may occur at a contracted application.

**Consequence.** For every such nonnegative kernel vector w,

    F Xʷ(p) = Xʷ(p),       Xʷ(I) = X.                                    (11)

The second equation erases all wrappers, under binders as well. Thus at finite count **every closed** p yields the original class. In particular at p = λz.t for closed t, (11) permits replacing every outermost positive site by t, recovering X. Given a second known solution it would suffice to hit that solution at even one of these inputs. No classification of arbitrary closed inputs is implicit.

### Restrictions at a shortest representative

Count one for every variable, binder and application. For each solution class at finite count, take **any** closed X of smallest size in that class, any β-equivalent spelling of F and **any** finite join (9). The assertions apply to this join separately.

1. No nonzero solution of A w = 0 with w nonnegative can have all its positive sites at subterms of size at least three. Take t = I, of size two. Replacing the outermost such subterms strictly shortens X.
2. For the union of the supports of **all** nonnegative integer solutions let T₁,…,Tₖ denote the subtrees rooted at the outermost sites. Then

       ∑ᵢ (|Tᵢ| − 1) ≤ 4,              ∑ᵢ (|Tᵢ| − 2) ≤ 0.             (12)

   Sum a finite selection of solutions covering the union, possible because X is finite. Replace the indicated trees by a single fresh variable q to give R(q). The term (λq.R(q)) I, of size |X| − ∑ᵢ (|Tᵢ| − 1) + 4, is in the same class by (11) with p = λz.I. This proves the first bound. Direct substitution of I proves the second. Both also hold for the support of any individual solution. The empty sum is zero.
3. On columns indexed by subterms of size at least three there must be an integer linear combination of the rows strictly positive in **every** such column. No sign restriction applies to its other coordinates. This is a finite alternative, independent of whether minimality is decidable.

For the third assertion ignore the empty column set, where the zero combination suffices. If zero belongs to the convex hull of these columns, a smallest supporting convex combination uses affinely independent columns. Otherwise an affine dependence can be followed until a coefficient vanishes. Solving the resulting unique system gives rational coefficients, hence after clearing denominators a vector forbidden by part 1. So the point u in this compact hull closest to zero has positive squared length. On the segment to any column v, minimality gives u·v ≥ u·u > 0. Approximate u by a rational vector keeping these finitely many strict inequalities and clear denominators. The converse exclusion follows by taking the dot product with w. Neither the weights nor this dual certificate require an equality oracle.

These restrictions use finiteness and minimality. They do not require two solutions. To exploit the extra solution one would have to rule out simultaneous obstructions for different classes or force a recovery in another family. A proof of either implication would need more than one unhelpful choice of join.

### Do general unary changes evade the linear test?

In this particular form of **local** replay the answer is no. First keep words in the node names instead of their weights. At a substitution put the word at the variable outside the word at the root of the received term. Put the word of a contracted application outside the result. Compare each stopped binder word to the empty word. Compare the final words at corresponding positions on the two arms. Taking differences of letter counts is precisely A. This construction keeps repeated letters.

Here is a lemma for **any** finite collection of word equations. Use composition, with the leftmost letter outermost and the empty word the identity. Write Ω = δ δ, δ = λx.x x. Suppose a letter i stands for the expression Lᵢ(p,z) with at most p,z free. Require a single closed a such that for each i

    Lᵢ(a,Ω) = Ω,       Lᵢ(a,I) = I.                                      (13)

For every required pair of words require only equality of their two actions at **p = Ω on input I**. Then there are nonnegative integer weights solving all the letter-count equations, with

    wᵢ > 0    iff    Lᵢ(p,z) ≠β z   openly.                              (14)

Conversely any such weights are realized by Lᵢ(p,z) = pʷⁱ z, using a = I. They satisfy the word equations openly. Thus for the existence of a solution of a given support the single closed comparison already suffices. The [counting argument of Pointed tests §7](pointed-tests.md#counting-consultations) concerns agreement for every closed parameter. Here we use the rigidity of one probe and success of both runs at a.

**Proof.** First (13) gives Lᵢ(a,z) = z openly. Reduce at Ω to literal Ω by confluence. A surviving input mark must be the whole answer since Ω does not properly contain Ω. If none survives, the computation gives Ω also at I. Marks cannot supply a binder. Replacing the surviving input by a variable throughout the run therefore gives the claim.

To count uses of a parameter, work temporarily with a unary symbol τ and the sole extra contraction (τ U) V → τ(U V), alongside ordinary β. This system is confluent. Use parallel congruence and the two rules with subexpressions reduced in parallel. The full development contracts each original redex after developing the children. Every parallel successor reaches this development in one more parallel step. At a β-redex use substitution, and at a τ-redex either push the symbol or use congruence inside it. The two redex shapes are disjoint. This proves the parallel diamond. Erasing τ projects the steps to β or idling. Conversely a given β path on the erasure can be followed by pushing aside any intervening τ symbols at each operator binder, then contracting that redex.

Thus Lᵢ(τ a,z) reduces to τʷⁱ z for a unique integer wᵢ ≥ 0. If wᵢ = 0, replace each initial τ a by a fresh p. Track the whole τ regions, allowing any contents. A step inside one such region or moving its boundary out over an operand can be skipped. More precisely, relate a τ-rooted term to **any** term, and extend by structural congruence. Substitution preserves this relation. The exterior β steps match on the right and the two other kinds preserve relatedness by idling. Since the endpoint z has no region, this gives Lᵢ(p,z) →* z. Conversely that open reduction specializes with τ a, proving (14). On input I the leading count for a word is the sum by substitution.

Take the join of the two words at Ω on I. Every surviving parameter mark is a literal Ω, unchanged at internal steps. In the common term the marks of the two histories are disjoint or coincide because Ω has no proper copy of itself. Replace just the marks from the first path by τ a. The whole path still works, skipping internal steps in the marks. By confluence this term reduces to τᵏ I with the first sum k. Replace also the marks exclusive to the second path. This last reduction still works. These extra sites are closed copies of Ω, which can only stutter internally and cannot supply a binder or a τ operator. None survives in τᵏ I. Doing the replacements in the other order shows the *same* term reduces to τˡ I with the second sum l. Confluence gives k = l. This proves the lemma.

For example L(Ω,L(Ω,I)) = L(Ω,I) and (13) force L(p,z) = z openly. Using a divergent terminal in place of I can fail. For L(p,z) = p z take U = λu.Ω (u u) and terminal U U. Here the one-letter and empty words already agree. Also, a final comparison of the actual *terms* may use facts about particular payloads, erase positions or change the proof itself. It need not give the local word equations. This is the main limitation of (14).

## 5. Two stronger observations of a second solution

This part is independent of §§1–4. Use extra rules **only to test** the points. We count the original solutions under pure β. The argument extends the finite cut in [Paired inputs §1](paired-inputs.md#1-keeping-the-input-free) and the two projections in [Visible recursion §4](visible-recursion.md#4-moving-the-estimate-to-an-arbitrary-point). All arguments here are ordinary proofs.

Write D[M] for the literal expression λd t.d d M. The payload M may use these two binders and may be open in additional variables. Use α-renaming in matching and keep the indicated bindings. Write D = D[t] and E = D D. Choose **one** of the following tests. The rules act everywhere, including under binders.

* **State.** Add E → λt.T, where λt.T is any one fixed closed abstraction. In particular E → I reads the last operand of E v.
* **Body.** Instead add D[M] D[N] → λq d t.N with fresh q, keeping N under its own binders. This rule accepts all M,N without inspecting them. In particular a saturated call returns the update from its right half, including its possible dependence on d and t.

In either test one may also add Ω → O for any one fixed closed term O. Let →ᵣ include β and the chosen rules and =ᵣ be conversion. Neither consistency nor projection is presumed for a different set of rules. At E the state choice I and the body rule are incompatible.

A finite view asks for a binder, with possible further requests under that binder, or a rigid variable head with an exact number of operands, with possible further requests at these operands. Leave finitely many subtrees unspecified. A term shows the view if it has a reduct displaying all the requested constructors. Use fresh names to open binders. These displays persist under further reduction. A context is an arbitrary λ-expression with a distinguished input, which may be used repeatedly. Keep other free names rigid.

**Theorem.** Let F be closed. Use the particular tagged sequence Sᵢ of [Paired inputs §1](paired-inputs.md#1-keeping-the-input-free) with pairwise distinct closed normal tags. Suppose even one pair of these closed β-fixed points agrees by **pure β**. For either test the following hold.

1. For no h ≥ 1 does Fʰ z at fresh z have an r-reduct of shape λv₁…vₖ.z A₁ … Aₗ. Here k,l may be zero.
2. Let Z be any closed point admitting a positive period under F in =ᵣ. If H(Z) shows a finite view in the test, for all sufficiently large j the open H(Fʲ w) shows it in the same test, with w fresh. The threshold can depend on the witness. In particular any two periodic points, of any periods in the chosen test, agree on **all** these views in every common context.
3. If one such point has a normal form in the test, every such point is equal to it in =ᵣ. Their full common finite normal tree can be requested as a view.

Consequently **a single failure gives the whole pairwise inequivalent sequence Sᵢ in pure β**. New periodic points in the test may witness the failure. The proof does not count them as β-fixed. In particular to use part 2 at two genuine fixed points, there is no obligation to identify the collision centre with either one. Positive conflicting displays are finite witnesses. Failure to find a display with a search bound is UNKNOWN.

### 5.1 Confluence of the tests

Use parallel reduction with congruence, variables unchanged, and parallel β contraction after parallel moves in body and operand. For Ω allow the extra step to O if chosen. At a rule for a pair of halves add the corresponding parallel step. In the body test, allow the two payloads to advance in parallel before returning the right one. Also allow the resulting abstraction to consume **one** following operand in this same parallel step. Thus on E U in the state test this shortcut gives T[U′/t], where U advances to U′. On D[M] D[N] U in the body test it gives λd t.N′ with N advancing to N′. All extra parallel rules are finite ordinary paths. Parallel moves respect simultaneous substitution by induction. In particular a substitution from outside either pattern respects the local binders. No condition compares two variable payloads for equality.

Develop every original redex from inside out, giving priority to the shortcut, then to a pair rule or the Ω rule, then to β, otherwise using congruence. Use the given O and λt.T as written when they are introduced. Each parallel successor reaches this development in one more parallel move.

* At Ω itself the other contraction repeats Ω. At a pair D[M] D[N] the competing β step gives

      λt.D[N′] D[N′] M′[D[N′]/d].

  In the body case take the shortcut inside this binder, advancing the returned right payload to its development. This gives the specified abstraction up to α. In the state case the competing result is λt.E t. The shortcut there gives λt.T. Congruent moves retaining the original pattern use the pair rule, and a direct rule result uses congruence.
* At a pair with the extra operand, retaining the pair allows the shortcut. If the pair already returned an abstraction, use parallel β. If it took the competing β step, use parallel β with the preceding shortcut in the body. In each case advance the operand if needed. A previous shortcut result goes to the target by substitution or congruence.
* In all other cases use the ordinary parallel triangle, contracting a retained β-redex or applying the substitution property to its contractum. The head d d in a half and its two binders can only have changed inside the payload. The two special redex shapes are disjoint from each other.

This proves a parallel diamond, hence confluence for the finite paths. In particular the tests are independent of β-equal spellings. For the state test, allowing an arbitrary non-binder as right side without checking this peak would be wrong. For instance E → Ω without a rule on Ω has the unjoinable alternative λt.E t.

### 5.2 Projecting a successful computation back to a free variable

We need the following specific property. Suppose C(W,y) and C(x,W) show the same finite view not naming x or y. The letters x,y are distinct fresh variables, W closed. Then C(x,y) shows the view. Confluence alone would not suffice. For example, two extra patterns Ω I u → K and Ω u I → K permit success on both lines for Ω x y at W = I, yet this open application cannot show a binder.

Call an expression blocked at x if it has head x with any finite list of operands. In the **state** test also include the following expressions. This simultaneous grammar is inductive, using finite trees. All binders are fresh for x. Arbitrary terms A may have free variables.

    R = λd t.d d B                         with B blocked at x
    P = R R′    or    λv.P₀ A             with R,R′ as above, P₀ of type P
    P A₁ … Aₖ is blocked at x              for k ≥ 1.

In this display the two R expressions need not agree. The term P alone is not declared blocked. For instance (λd t.d d x)(λd t.d d x) I can keep unfolding without reaching a head x. Looking just for a literal x head would miss this obstruction to applying the state rule.

The following facts follow by the grammar.

* Blocked expressions stay blocked on appending arguments, on capture-free substitution for names other than x, and on reduction. In particular an R R′ step gives λt.(R′ R′) B[R′/d]. When a P binder consumes an operand there is again a P with at least one operand. Reducing P₀ A inside a binder preserves this form. A blocked payload always contains the free x, so neither half there can be the exact D. A P beginning with a binder has just one leading binder and body P₀ A with P₀ not a variable. Thus these spines never trigger the Ω or state rule across a boundary.
* A blocked term cannot display a binder or another variable head, and a single term cannot be blocked at both x and y for x ≠ y. To check the latter in the state grammar, peel the application spine. A variable gives the name. A half with two leading binders forces the R R′ parse, and a single leading binder forces the other P parse. Descend to a strictly smaller blocked payload.

Say that m masks n at x when one may replace disjoint blocked subterms of m by arbitrary terms to give n, also allowing no changes. Work under corresponding enclosing binders. This relation respects substitution of related arguments at names other than x. If m masks n and n takes one step, some reduct of m masks the result. A step under a masked position requires no move. For a β-step with visible binder use substitution. A masked operator hides the whole application since a block is closed under application. The following are the other cases at a rule root.

**At Ω.** Either both halves are exact or a block has altered the pattern. An altered δ is a block, a λu.B with blocked B, or λu.u B with blocked B. In any modified pair, ordinary β reaches a block. For example δ applied to an altered right half duplicates that half, and λu.u B on a literal δ gives δ applied to a block. This covers changes on both sides as well.

**At a pair rule.** A half with its control changed is of one of the forms

    B,      λd.B,      λd t.B,      λd t.d B A,

with B blocked. Otherwise the two binders and d d remain, and only the payload may have changed. If a control has changed the pair reduces by β to a block or to λt.B′ with blocked B′. Indeed for left half λd t.d B A the body after supplying the right half N is N B′ A′. It reaches a block because the first variable of N, if used at the head, now receives a block. With intact left control and faulty right control the body starts with N N A′. The same cases for N give a block. Such results mask any required rule output, respectively its entire body.

With both controls intact the body rule applies directly, returning the masked payload under its binders. For the state rule the two payloads can only be t or blocks. If the second is blocked, one β step produces a binder with a saturated R R′ call in its body, hence a block there. If just the first is blocked, one step gives λt.E B′. This reduces to λt.T[B′/t] with the inner substitutions understood under that binder. It masks λt.T, including when T copies or ignores its argument. Exact halves pose no issue. This proves the one-step property in all cases.

Begin with the open C(x,y), which masks C(W,y) at x and C(x,W) at y. Project the two finite paths back to two reducts of C(x,y) using the property just proved. At every requested position in a projected view we have the requested constructor or a block of the corresponding name. A masked prefix of a head spine blocks the whole spine. Advance the projected paths to a common reduct by §5.1. At the root of the view a block is impossible, since it persists and could not be either the required constructor or a block for the other name. Continue down the requested positions. This proves the property, including observations under binders.

### 5.3 Cutting a tagged fixed point in the extra rules

Recall the exact seed syntax, with normal J = λu v.u v, closed normal Q decoding F at J and L = λs q.q J s. Use distinct closed normal tags i, for example the Church numerals. Put

    Vᵢ = λv p f.f (v v i L Q),      Zᵢ = Vᵢ Vᵢ,       Sᵢ = Zᵢ i L Q.

Here Q is obtained by guarding each application in the syntax of F with a free j and abstracting j. Thus Q J →* F by β. Each Vᵢ is normal. We have Zᵢ → λp f.f Sᵢ and Sᵢ →* F Sᵢ. Suppose a pure collision at two different tags gives the common class S. By the [open axes argument](paired-inputs.md#1-keeping-the-input-free), for all sufficiently large d there is a binary M with M(z,S) =β Fᵈ z =β M(S,z) at a **free** z. One depth suffices since the inputs can first be iterated. Take S literally one of the tagged solutions.

If C(S) shows a finite view, C(Fⁿ w) shows the same view for all sufficiently large n with w fresh. Mark just the seed in the displayed S. Follow its copies in the finite path to the view. When a seed is contracted, pass the mark to the new seed inside Sᵢ, raising its generation by one from zero initially. In either test a marked seed cannot itself be a new rule redex. Its two identical halves have three leading binders. No new rule fires inside it. At the Ω or state pattern a whole seed cannot be a proper subterm because those patterns have normal halves. In a body pattern any interior seed must be inside one of the payloads, since the control has only a spine on a bound variable. Copy or discard these marks with the payloads. A new occurrence supplied independently by a rule result is left unmarked.

For n greater than every generation in this finite computation, read a seed of generation j as λp f.f (Fⁿ⁻ʲ⁻¹ w). Each step respects this change up to conversion. At a seed step use the calculation applying the successor replacement to i L Q. At a body step keep the marked payload under its original binders. The replacement at the start gives C(Fⁿ w). A seed cannot itself supply a requested binder or a displayed variable spine in the final literal view, so the changed endpoint still shows the view. Confluence suffices when an equality was used backwards.

### 5.4 Deducing the tests

If Fʰ z reaches the forbidden head, so does Fʲ z for every positive multiple j of h. Substitute another copy for the head z and contract the available leading binders. This preserves the final free head even when the two arities differ. Take d a large such multiple and M as above. The open M(u,S) and M(S,v) reach heads u and v under binders. Apply §5.3 in each, using a common sufficiently large multiple n of h. Thus M(u,Fⁿ y) and M(Fⁿ x,v) still reach heads u and v. Substitute Fⁿ x for u and Fⁿ y for v respectively. The *same* open M(Fⁿ x,Fⁿ y) reaches the incompatible free heads x and y, contrary to confluence. This step needs no projection lemma.

For a periodic Z and a successful H(Z), take any d with axes. Choose X on that same cycle such that Fᵈ X =ᵣ Z. Then H(M(X,S)) and H(M(S,X)) both show the view. Use §5.3 with all sufficiently large n. For each such n choose W on the cycle with Fⁿ W =ᵣ X. Apply §5.2 to

    C(x,y) = H(M(Fⁿ x,Fⁿ y)).

Substitute arbitrary w at x and S at y. The axes give the view at H(Fⁿ⁺ᵈ w). For another periodic point substitute its appropriate predecessor at w. Full finite normal forms are views, since a normal form is a tree of binders and variable spines. This proves all three assertions.

## 6. Returning to the same argument positions

There is a way to read more of a second solution even when no β-invariant choice of ordered fields is possible on its value alone. In this section all equalities and displays use pure β. We use [the one open test](depth-observations.md#1-one-open-test). Compare the single-state calculations in [Open invariants §1](open-invariants.md#1-two-exact-invariants) and [Hidden orbits §1](hidden-orbits.md#1-an-exact-calculation-under-a-head-computation), and the different implementation in [Cyclic quotients §1](cyclic-quotients.md#1-actual-fields-at-a-reduction-endpoint).

### 6.1 The information preserved by a join

Fix k,h ≥ 0. Use k state arguments and emit h extra operands on every turn. Put

    R   = λd t₁ … tₖ.d d M₁ … Mₖ N₁ … Nₕ
    L_R(a | b) = R R a₁ … aₖ b₁ … bᵣ                 (r ≥ 0).

Here a,b are lists. The templates M,N may use d and the t's. Allow arbitrary terms, redexes, shared variables and external parameters in all these data. In M,N substitute R for d and a for t simultaneously, obtaining P_R(a), Q_R(a) respectively. The transition on pairs of lists is

    f_R(a | b) = (P_R(a) | Q_R(a) ++ b)

where ++ denotes concatenation. One turn is k+1 β-steps. It never asks for a binder from a state argument.

**Join rule.** Two displayed terms agree iff k,h coincide, the halves agree by β and the two configurations meet under finitely many transitions. The two step counts may be different. Meeting means the lists have the same lengths and agree coordinate by coordinate by β. In particular, with initial extra lengths r,s and respective step counts i,j, we must have

    r + i h = s + j h.

Agreement of halves includes agreement of all M,N as **open** templates. No η-rule is used. Half equality makes either transition well defined on classes. Sufficiency now follows by unfolding.

For necessity consider this grammar of reducts, taking binders fresh. Parts denoted by capital lists below can be arbitrary. An expression A has one of the two forms

    R₁ R₂ U₁ … Uₖ V₁ … Vₗ
    (λv₁ … vₚ.A′) W₁ … Wₚ Z₁ … Zₛ           (1 ≤ p ≤ k).

In the first line R₁,R₂ have the displayed rigid syntax of R with independent reducts of its templates. The second line uses the same grammar inside its binder. No frame variable v occurs free in the halves at the bottom. There is at most one parse, even without specifying k,h. Strip the applications to the first binder. After its leading binders the first line has a variable head and the second an application spine starting with a binder. Thus we can count and remove the frame in the second case, then continue in A′. In the first case count the binders and arguments of the neutral body to recover k,h.

Read a configuration in the first line as (U | V). In the second read A′, substitute W for v, then append Z to its extra list. The grammar is closed under reduction. A step in data does not change the reading up to β. Consuming a frame binder performs a substitution already included in the reading. This leaves either a shorter frame or its body with the remaining operands appended. Contracting R₁ R₂ creates a frame of length k, or none for k = 0. Inside it are two copies of R₂, with the updates of R₁ supplied with R₂ for d. Thus the reading advances by f_R, also under any earlier frames by substitution. In particular the second half still has the required independent templates. At a common reduct these readings coincide. This proves necessity, including reductions below pending binders.

Every reduct can finish the frames and reach another literal display. Consume the frame arguments and join corresponding halves to a common one by reductions of their templates. Thus having a display up to β is the same as **reducing** to some display. The final extra length might have increased by a multiple of h.

### 6.2 One presentation with the input free

Use the seven-binder program U of [Depth observations §1](depth-observations.md#1-one-open-test), with H there taken to be F. Its values are closed β-fixed points at all closed inputs. Suppose **one** equality U(s) = U(t) holds at inequivalent closed tags. In particular this happens at finite fixed count. There is a p from this collision such that the following holds for every X in Fᵖ(⋂ⱼ im Fʲ), thus in particular on every periodic orbit.

If any context C(X) has a display in §6.1, then for all sufficiently large n there is a display

    C(Fⁿ z) = L_{R(z)}(a(z) | b(z))                                 (15)

with z free. The same k,h work. For h = 0 the extra length is unchanged. For h > 0 it stays in the same residue class modulo h. The **whole** display is uniform, with z allowed in M,N as well as the lists. We may make this choice for several contexts together. This theorem concerns the original argument of C. It does not provide an inverse taking a loop as input.

**Proof.** The predicate asks for some display at k,h and this extra length or residue. It is stable under substitution of external parameters and β-invariant by §6.1. We verify both remaining conditions of the cited open test.

* For the finite cut, mark the inserted mixed seeds of the seven-binder construction. Follow copies, changing the generation by one at the root of a marked seed. A mixed seed is an application of two abstractions whose bodies after the seven binders have head the **last** bound variable. It cannot be either a half, the pair of halves or a longer application spine of the display. Nor can it straddle any of the fixed variable spines. In a literal display every survivor is inside a template, state or extra operand. Replacing survivors by the corresponding finite unfoldings therefore leaves a display. For clarity, with the notation of the cited construction, read a marked seed of generation j as P(F^{m−j} w) at fresh w for m above all generations. The five dummy operands are discarded and the two decoder operands realize F at a free input. Thus the readings agree by β at each unfolding, even with arbitrary old tags. This gives condition (2) of the cited note.
* For perpendicularity, suppose T(u,y) and T(x,v) have displays with x,y fresh and u,v closed. Project each reduction to a literal display back to T(x,y), independently. On the first side we may have arbitrary spines headed by x instead of parts of the target. On the other side the corresponding name is y. This is the ordinary β case of §5.2. A step inside such a spine needs no move, a masked operator absorbs the next argument, and a visible β-step respects the projection by substitution.

Consider the x side. If a prefix of the outer application spine is masked, it has head x. In a half the possible changes to the control are a prefix of zero through k+1 binders ending with an x-spine, or all k+1 binders with body d B followed by k+h arguments, where B has head x. Masks in the templates alone do not change the control. A change to either control gives head x after ordinary contractions. Indeed a left half with body d B … calls the right half on B and enough operands to supply all its binders. Its head is then x. An intact left half calls the right half on itself, so the same argument applies to a fault on the right. A shorter binder prefix ending at x also has enough operands. With both controls intact, take one turn using the **right** half twice. The result is a display in the required length class. This includes k = 0 or h = 0.

The two open reducts cannot reach different variable heads or a variable head on one side and a display on the other. The latter always keeps the grammar of §6.1. Thus both give displays. This proves condition (1). The open test now gives (15) for some n, and substitution gives it at every later n.


### 6.3 What this forces at two or more points

Fix finitely many periodic points Xᵢ and a context C. Suppose presentations of C(Xᵢ) have been chosen,

    L_{Rᵢ}(aᵢ | bᵢ).                                                   (16)

If just one exists, the others exist by (15). Choose n in (15) a multiple of all their periods. By §6.1 all k,h agree and R(Xᵢ) = Rᵢ. For each i there exist mᵢ,jᵢ ≥ 0 with

    f_{Rᵢ}^{mᵢ}(aᵢ | bᵢ) = f_{R(Xᵢ)}^{jᵢ}(a(Xᵢ) | b(Xᵢ)).

Take J ≥ max jᵢ and advance both sides by J−jᵢ. We obtain the following necessary condition.

**One tuple of ordinary terms** in z returns at each Xᵢ the open templates of Rᵢ under their binders, and the whole configuration

    f_{Rᵢ}^{qᵢ}(aᵢ | bᵢ),           qᵢ = mᵢ + J − jᵢ ≥ 0.               (17)

Use (15) for the templates and the literal J-fold transition on its data. In particular the returned lists have common lengths. For h > 0 and equal starting lengths the qᵢ are **equal**. For h = 0 we may have to advance each configuration by different amounts. The same terms work for all the points. We may increase all qᵢ together by any further number. There is no computability assumption on the choice of witnesses.

Thus these rows, even together with the original Xᵢ, pass every common contextual finite view test in pure β. The reason is the same open test applied to the context made from the returning terms. Ordinary views satisfy perpendicularity by projection and the seed cut by their visible syntax. More generally every predicate satisfying the four conditions of that test applies, including another extraction by §6.2. In a finite collection of successive extractions, make the next context out of the terms just obtained. Earlier choices are then kept. No closed discriminator on a promised list has been assumed.

Failure at any stage proves that **U injects all closed β-classes into the fixed classes of F**. The collision was the only hypothesis. An infinite set of periodic points causes no compactness issue because a single finite obstruction suffices. If there are finitely many fixed classes we may use the entire table in (16). In particular the choice of mᵢ,jᵢ must work for *all* the tests at once, not just for one test chosen in advance.

### 6.4 A distinction missed by direct head observations

Take two states, use the transposition, and emit one copy of an arbitrary closed W at each turn.

    D = λd s t.d d t s W,
    A = D D I K,                 B = D D K I,             I = λu.u, K = λu v.u.

They differ by §6.1. Both runs just push W forever. State operands are passed on without entering them, so even descending into each permanent operand gives identical runs on the same W. Under any surrounding expression the same holds up to entry into one of the indicated calls, which can never give control back. Neither can reveal a binder or a variable head. The same absence of a difference holds in the tests of §5. In the grammar of §6.1 for these terms the pair has three binders and the pending frames have a nonneutral body. No extra rule fires on that control. The operands and the W's may change under the tests. Replacing a whole such running term in a context by an opaque constant preserves finite views. A term in this grammar cannot provide a binder, a visible variable head or any rigid part of an extra rule. It can be copied, consumed or discarded as a whole in a payload. One may thus project any path to a view by skipping internal steps and replay the exterior steps with the other call.

Still, every closed operator keeping A and B periodic has a closed injection into its fixed set. Use C the identity. The advances in (17) have to agree, so the two first state values are I,K in one order. They differ on a finite view under the first binder. This is a contradiction. For a control with actual fixed points use F = I. One may put in W the stream L₀ of [Delayed names §1](delayed-names.md#a-stream-surviving-changes-inside-its-old-entries) with its forward printer. Each further turn retains the ability to generate every closed term inside a fresh output. More precisely every reduct can finish its frames and emit a reduct of W, and every reduct of that stream can still print a requested closed term in a later slot. There is no recurrence of the whole call since the permanent list grows at each turn.

Deleting W from the body gives a negative control. With zero extra operands emitted the two written calls now agree by one turn. The constant operator returning one of them fixes both spellings and has a single fixed class. Requiring the same shift without a length constraint would be false.

This last pair also explains a limit on using perpendicularity for **equality of two expressions**. With that nonemitting swap write L(u,v) for the call. Using Church pairs, compare

    L(⟨x,y⟩,⟨a,b⟩)      and      L(⟨a,y⟩,⟨x,b⟩).

They agree when x = a or when y = b, even for prescribed closed zeros a,b. They disagree openly by §6.1 and projection from pairs. A requirement to recognize arbitrary coincidences of two payloads would invalidate the proof in §6.2.


## 7. The same tests can force infinitely many *canonical* solutions

A canonical solution means Y F with a closed Y satisfying Y f =β f(Y f) at a free f. Here is a limit on the preceding route to Q001. The [C022 operator](../research/claims/C022.md) has a single canonical class and infinitely many further genuine solutions. **All** its periodic points must pass the tests specified below, including the two tests with extra rules and the common returns of §6 for any finite list of contexts. The argument does not require these points to come from productive terms at a free operator. The speed of the recursive call matters.

### 7.1 A delayed choice, independent of the operator

Let L ≥ 2 be an integer. In these formulas I repeated j times means a list of j operands, empty for zero. Use fresh dummy binders u, and put

    Bⱼ(t) = λu₁ … uⱼ v f.f (v t I … I v f)          (L−2 copies of I),
    V(t)  = B_{L−1}(t),
    Y(t)  = V(t) I … I V(t)                            (L−1 copies of I).

L is fixed throughout a comparison. The family itself is closed after abstraction over t. Denote a pending call by

    Rⱼ(s,c,t) = Bⱼ(s) c₁ … cⱼ V(t),                    0 ≤ j < L.

The three data s,c,t can be arbitrary, including open terms. Consuming a dummy removes one of the c's. At zero remaining dummies the contraction is

    R₀(s,(),t) → λf.f (R_{L−1}(t,(s,I,…,I),t) f).

In particular Rⱼ(s,c,t) =β Y(t) by ignoring the dummy operands, and Y(t) f =β f(Y(t) f). The equation at a free operator holds for every t independent of that variable. Write

    Tₙ(w) = λf.fⁿ(w f),                               n ≥ 1.

Then Tₙ(Y(t)) =β Y(t), since the latter itself reduces to an abstraction. The last argument is needed to justify the equality without η.

**Result.** Suppose for this L there are **inequivalent closed** a,b with Y(a) F =β Y(b) F. Let X be a closed point, allowing the specified test rules of §5 as well as the choice of β alone. Suppose there are d ≥ 1 and q < Ld such that

    Fᵈ X  ⇒ᵠ  A  ←*  X                                                (18)

in the chosen system, with the q rounds parallel. There is no budget on the X arm. In pure β this is precisely a periodic point with [reverse rate](moving-phase.md#1-two-schedules) less than L. All that we use is the one finite diagram.

* If C(X) shows a finite view in this system, so does C(Fⁿ z) at free z for all sufficiently large n.
* With pure β, the display implication (15) holds, hence the simultaneous conclusions (16)–(17) for any finite list of periodic points. Only the initial success needs (18). To repeat the argument on arbitrary rows one can take L above all their reverse rates.
* Also with pure β, one can take t in the above family in a protected form (§7.4). Use a collision at two inequivalent protected tags for this assertion. If H X equals a closed W having **no** reduct containing a given closed M, then H(Fⁿ z) =β W openly for all sufficiently large n.
* Independently, if Fʰ z reaches a head z under some binders in the test system in r parallel rounds, with k binders in that display, a collision is impossible whenever Lh > r+k.

These statements are uniform in the following sense. Every specified periodic point has a finite witness (18) for all sufficiently large L, by confluence. Thus a discrepancy at periodic points in any of these tests gives a **closed injection of all closed β-classes into the canonical solutions** for each sufficiently large L. In the third test use the protected version. Nothing is counted modulo the added equations. Even one tagged collision is a pure β premise.

### 7.2 Cutting with a free operator

In a reduction starting with Y(a) F mark the call Y(a). Follow copies. At a last contraction of R₀ transfer the mark to the new call and increase its generation by one from zero initially. No occurrence of f in the displayed rule captures any incoming data. At a dummy contraction just decrease j. In the marked expression there are no other contractions except inside the data. In particular in a single ordinary parallel round at most **one** of these L successive steps can occur along a line of descent. At a pending spine only the first application is a β-redex. The next one is new. Last contractions create a new call not yet ready for a second turn. These facts also hold in the parallel systems of §5.1. Neither the pair nor a prefix can match their extra rules. Even B₀ has head its **second** bound variable. No rule overlaps a mark from outside except through a payload or ordinary operand. A mark can never provide a binder before being opened.

For m greater than all generations attained, read each surviving call of generation i as T_{m−i}(w), with w fresh. At a last contraction the two readings agree by β because

    λf.f (T_{m−i−1}(w) f) =β T_{m−i}(w).

At the start the reading gives Fᵐ(w F). The same argument works for any specified copies of Y in contexts. Internal data reductions are ignored. In a path of fewer than Lm rounds, m suffices.

We use three kinds of literal success targets. Each persists under reduction.

1. A displayed finite view.
2. The grammar of §6.1, with the prescribed k,h and length condition on its reading. This includes the pending frames. A pending marked call cannot be part of the defining syntax. In the two-half case the head after the binders would have to be the first bound variable, and in the frame case the body would have to have a binder at the start of its application spine. Thus marked calls can occur only in data. Changing them can disturb the agreement between two half templates. We address this just below.
3. In §7.4, any reduct of the specified W.

For type 2 use the following precise relaxation throughout the transport. Require the control, the numbers k,h, and the length condition, **without** any agreement or independence requirement on the two half templates at the bottom of the grammar. Count the extra operands through all the frames as in §6.1. This grammar is closed under reduction by the same frame calculation, possibly changing the templates on substitution. It still gives a literal display. Consume all frames, then take one turn, which uses the right half twice. Conversely every reduct of a display is already in the grammar. Thus the relaxation gives exactly the same eventual predicate. The finite cut is valid for this grammar even if a mark occurs in just one of two initially identical halves.

**Changing data.** In a fixed finite parallel computation one can change s,c,t in selected pending calls and reach a target of type 1 or 2 in at most the old number of rounds. Follow positions through the parallel proof. Skip steps inside the changed data. Dummy contractions still delete the corresponding entries. Last contractions restore the same control with new data. Other steps replay by substitution, copying or erasing whole calls, including at shortcuts of §5.1. The target ignores every surviving marked region. This applies also when the data contain a free external variable. It does not assert that the calls are β-equal for different right labels.

### 7.3 Why one must pay for the other solution

Take a pure β join of Y(a) F and Y(b) F. In each arm keep the above marks and choose p ≥ 1 greater than every generation used. Make a two-variable term D(x,y) at the joint endpoint. Replace just the **maximal** marks, by T_{p−i}(x) for the first history and T_{p−i}(y) for the second. Marks in either history alone are disjoint. In opposite histories coincident marks would equate the right labels by their reducts, impossible. For proper overlaps the smaller call lies in data of the larger one. A prefix of a pending spine cannot be a shorter marked call since its head binder count fixes j.

The next assertion is about the number of rounds to the targets, not open equality. If C(Fᵖ(w F)) reaches such a target in t rounds, then

    C(D(w,Y(b)))         and         C(D(Y(a),w))

each reach the target in at most t+B rounds, B fixed by the join independently of w. To see this on the first line, restore the outer b marks by the equality T_{p−i}(Y(b)) =β Y(b). The restored term differs from the **full** first cut only inside data of these marks. The full first cut is openly equal to Fᵖ(x F). Use the changing-data argument above between these two comparisons. Exchange the histories for the second line.

For clarity, any fixed open equality used here costs only a constant in the indicated direction. Use a finite join and lift it by substitution and congruence, with the same budget on the charged path. Push the other, unbounded path through the target computation by the parallel diamond. The new endpoint is a reduct of the old target, which suffices by persistence. This explains why we use the grammar with pending frames. We need no bound for normalizing the data.

A tempting shortcut would set w = λf.X and cut the opposite Y as deeply as needed. The other arm would then have to restore w as Tₘ(w′) for a large m, **at a free f**. A fixed equation for X at F does not give this.

Instead take m arbitrarily large with p+m a multiple of d. Use w = Tₘ(K X) where K X denotes λf.X. Then Fᵖ(w F) reduces to F^{p+m} X in at most two parallel rounds. Chaining (18) by parallel rectangles gives a comparison from F^{p+m} X to X of cost at most q(p+m)/d. Given a witness at C(X) of cost t, each of the two lines above now reaches its target within

    t + B + 2 + q(p+m)/d    <    Lm

for all sufficiently large such m. Only now cut the explicit Y on each opposite side by §7.2. Thus

    C(D(Tₘ(K X),Tₘ(y)))          and          C(D(Tₘ(x),Tₘ(K X)))

both pass, with the remaining variable free. Apply perpendicularity in §5.2 or §6.2. This gives success for C(D(Tₘ(x),Tₘ(y))). Put y = Y(b), so Tₘ(y) is restored by β, and x = λf.z. Return through the first axis to C(F^{p+m} z). The comparison on that axis works also in reverse, with a possibly different constant and no time bound needed. Substitute further iterates for z. This proves the first two conclusions.

For the separate head test concatenate a blocks of the h-step unfolding. One can expose the a copies by substitution in r rounds and compose the results in at most k(a−1) further head contractions, supplying at most k binders at each new occurrence. This leaves head z. Take p+m = ah. On the two lines use w = Tₘ(λf.u) and w = Tₘ(λf.v), respectively. The budget is below Lm for large a. Cut the opposite Y. Put x = λf.u and y = λf.v. The same term reaches heads u and v. This contradicts confluence, without using perpendicularity.

### 7.4 Exact answers with one missing subterm

Use tags t(x) = Ω L₀ x of [Delayed names §1](delayed-names.md#a-stream-surviving-changes-inside-its-old-entries), with x any closed term. The rigid head Ω makes this an injection by confluence and argument recovery. Each reduct of L₀ can expose any prescribed closed M literally in a later slot. This remains true after arbitrary changes to already exposed print fields. Recall the stream has a two-binder generator G, with body headed by Ω, normal index controls and a printer normal on a free index. Besides the pair G G and its old fields, its stages have a one-binder pending form and a spine headed by Ω. A whole Rⱼ cannot be part of this control. In particular B₀ has two binders but a variable head, whereas G does not. The normal index controls and the two halves of Ω cannot contain the pending application either. As in the cited grammar, every Rⱼ inside t(x) therefore lies in an old field or in x. This remains true under any reductions of the stream.

In the proof of §7.3 the right label of every marked call in the original histories is a reduct of the corresponding protected tag. After cutting an opposite mark strictly inside that label, it can still generate M. Only old fields and x have been changed. The next call keeps such a right label. No such call can survive at a reduct of W. Thus in transferring the calculation by changing data, on the side on which we **start** the replay there is no surviving region at all. The identical endpoint is obtained on the other side. This works both ways between a full cut and the restored axis. It works also in the final cut of the explicit Y, where no change at the target is necessary.

Finally, equality to W satisfies perpendicularity by [Depth observations §2](depth-observations.md#2-which-predicates-work). In brief, lift both reductions to closed answers at the two specializations back to the open term. Every remaining y on the x-lift is under an x-head. Every remaining x on the y-lift is under a y-head. At a common open reduct an outermost survivor is impossible. That reduct equals W by specialization. This proves the third assertion of §7.1.

### 7.5 Limits of this implication

The relevant control is **one and the same operator**. For C022 every Y above is an ordinary fixed point combinator at every closed parameter. All its values at that operator, for every L, are in one class. Yet C022 has infinitely many other closed fixed points. Hence §§5–6 as observation tests, even iterated at arbitrary finite lists of these points, cannot force a difference solely from the existence of a second solution. The protected test also passes. In particular any closed observer separating two periodic points of C022 must return terms every representative of which generates **every** closed term. This last assertion is for periodic points in pure β. The same reasoning applies to any operator with finitely many canonical classes, by taking infinitely many inequivalent tags at the chosen L.

This does not say that the particular coded family in §5.3 or §6.2 collapses at C022. Those programs carry a code for the operator, which need not be a choice at a free f. Nor does it give a finite nontrivial fixed set. To get a general contradiction by this method we would need an implication specific to finite exhaustion of **all** solutions, or a transformation exposing information not covered by the canonical calculation.

## 8. No exceptional solution in the return test

[First statement](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7879781885). This strengthens [Return obstruction §6](return-obstruction.md#6-applying-the-test-without-a-retraction). Its test (8) excluded success except possibly at **one** listed fixed class. We can exclude every listed input, even allowing a different listed result. The extra reading is already present in the proof of that note's §3. It uses **one history**.

### 8.1 The test for a fixed set

Let F act injectively on closed β-classes, with no closed left inverse on those classes. Let S be a finite set of at least two distinct fixed classes. There is a closed clean zero p and a computable sequence of pairwise inequivalent clean zeros w such that, for **every** w on that sequence, every m,k ≥ 1 and all closed Q,L,

    Q(L(Fᵐ p)) = Fᵏ p,        Q(w) ∈ im(Fᵏ)
          imply   Q(L(a)) ∉ S   for every a ∈ S.                       (19)

The choices of p and the sequence can depend nonuniformly on the table. Powers denote iteration. A zero has no abstraction reduct. A clean zero is one from every reduct of which a further reduct with no proper closed zero subterm is accessible.

If S exhausts the fixed classes, no output on **any fixed input** can be fixed. There is no demand that the input and output classes agree. There is also no requirement on Q or L away from the displayed tests. In particular a way of meeting the two tests and sending just one fixed input to a fixed output for **each pair of clean zeros** would force infinitely many fixed classes. The programs, powers and fixed inputs may vary with the pair.

The injectivity hypothesis is available for testing [Q001](../research/problem.md) by replacing the original operator by its [count-preserving injective presentation](congruence-feedback.md#5-leaving-one-component-free). A left inverse for the presentation would already give infinitely many fixed classes by [C012](../research/claims/C012.md). The conclusion (19) concerns the operator on which the test is run. A witness on the original system has not been transported to its presentation.

### 8.2 One comparison with two readings

The following is a single-history form of [Return obstruction §3](return-obstruction.md#3-comparing-several-possible-returns), including a diagonal equation we will use.

Let Q,P be unary closed programs. If Q(w) = P(r), where w is a clean zero and r is a zero, there are a finite list of closed unary Kₛ and a closed E with one argument per site s and one final argument, satisfying

    Kₛ(w) = r         at every site,
    E((Kₛ(z))ₛ,z) = Q(z),             E((y)ₛ,w) = P(y)                 (20)

at free z and y. The list can be empty. No injectivity or relation between w and r is assumed.

Take a join and follow the two input histories separately. A step in an input copy leaves a reduct of that zero. Exterior steps copy, move or discard whole occurrences, since these cannot supply binders. At the join advance surviving w marks to clean stages, still tracking both histories. No r mark can now be strictly inside a w mark, since an r mark is a closed zero. A w mark can lie strictly inside an r mark or **coincide** with it. Call those w marks internal. All others are exterior, disjoint from every r mark.

At the final term replace each r mark by a separate variable, and all exterior w marks by a single variable. Abstract these variables to make E. No surrounding binder captures a replacement. Fill every separate variable by y and restore exterior w by w. This is the P-side path with the r steps omitted, up to advancing the restored w copies to the written reducts. In particular **the same E** gives P(y) with y free. For the other reading, inside each r mark replace just its internal w marks by z and abstract z to make Kₛ. Each filling is closed before replacement. Restoring w gives Kₛ(w) = r, even when the whole filling was replaced. Replay the Q-side path omitting internal steps of its marked input, now with z at all its copies. This gives the first open equation. If there are no r marks then P(y) already loses y, and (20) still holds.

The equations in (20) are a positive certificate searchable by finite β proofs. We do not test that the histories have the zero properties when searching. They are used to prove **existence** of certificates on a permanent wait.

### 8.3 The general obstruction

Fix any finite list of triples (a,b,d) of closed classes with one of these two patterns.

* a = b and d ≠ a.
* d = a and b ≠ a.

Take any computably enumerable family of closed G, each without a closed left inverse, and any such family of closed P with the property that for **each clean zero** p,

    P(r) = P(p)   implies   r = p    for every closed r.                (21)

Only the programs must be enumerated. The semantic conditions are hypotheses, not tests in an enumeration. There are a single clean p and a sequence of w as in §8.1 for which **none** of the following simultaneous tests can succeed, for any of the given G,P, any listed triple and any closed Q,L.

    B = L ∘ G,
    Q(B(a)) = b,         P(d) = d,
    Q(B(p)) = P(p),      Q(w) ∈ im(P).                                  (22)

For (19) take G = F, allow any L after it (in particular L after Fᵐ⁻¹), and use all P = Fᵏ. For each a,b in S use the second pattern if they differ. Otherwise choose any different d in S. All these data fit in a finite list.

**First choose p.** Simultaneously forbid, for every listed triple, a binary closed C with

    C(a,p) = b,                   C(p,d) = d.                            (23)

For the second pattern the pin p = a already fails the test, since it would give two different values at (a,a). For the first pattern use the [two adjacent tests](diagonal-chains.md#1-the-two-adjacent-tests). To recall the argument, if the test were possible for every pin, it would be possible for the reversed pair by transposition. Let two self-referential waits t,s seek programs U,V giving

    U(a,t) = a,     U(t,d) = d,     V(d,s) = d,      V(s,a) = a.

On a hit use the original texts of the waits to put H = U t, J = V s,

    x = Y(λz.U(a,J z)),     y = Y(λz.H(V(d,z))),
    t = J x,                s = y

with the same fixed point combinator Y. The search must succeed under the assumption. Unfolding gives x = a and y = d, hence t = a and s = d. The two bodies supplied to Y now agree under the binder, giving a = d, impossible.

For each triple choose one failing pin, nonuniformly. Use the [clean waiting construction](binder-return.md#a-waiting-program-with-a-specified-failure-path) at p. Search for any (23) at its own literal text. On a hit return the chosen failing pin of that triple. A hit contradicts the two certified equations by congruence. Hence p is a permanent clean zero with the required simultaneous exclusions.

**Now choose w.** Use the same waiting construction with countably many indices and a common event search on their literal texts. If any pair of distinct indices is proved equal, tell them to return distinct normal numerals. This cannot be the first event. At any index with text w, search for (22), including an actual witness Q(w) = P(r), and either of the following extra certificates.

1. The raw r reaches an abstraction.
2. Programs and equations (20), including the open diagonal.

On such an event tell that index to return B(p), with arbitrary fixed replies elsewhere. All searches are positive. The numerical recursion theorem used by the cited construction permits referring to the original syntax of every wait, including in the replies. Only one event wins.

On a reply, P(r) = Q(w) = Q(B(p)) = P(p), so (21) gives r = p. The first event type is impossible. In the second type each Kₛ(B(p)) is p. Thus for fresh x,

    Kₛ(B(x)) = p  openly.

Indeed, by the [clean reading](return-obstruction.md#2-presentations-and-clean-inputs) a closed unary program taking p to p either is constant p openly or returns x openly. For this, join to a clean stage of p and follow the supplied copy. Its descendants can only be absent or fill the entire endpoint. The second alternative for Kₛ ∘ L ∘ G would give a closed left inverse of G. This argument is valid even if an unmarked copy of the syntax of p occurs in Kₛ or elsewhere.

Form the one binary program

    C(x,y) = E((y)ₛ,B(x)).

At y = p all the fillings can be read as Kₛ(B(x)). At x = p the last field is w. The equations give

    C(x,p) = Q(B(x)),               C(p,y) = P(y).                        (24)

Therefore C(a,p) = b and C(p,d) = d, excluded by (23). This argument on a reply uses only the certified equations and the permanently clean p. It does **not** assume w is clean on a reply.

All w's thus stay permanent, clean and pairwise inequivalent. Any remaining success would have a witness r. If it reaches a binder the first event is available. Otherwise (20) holds by §8.2 since w is now clean and r is a zero. This gives the second event, again impossible. This proves all quantifiers in (22).

### 8.4 Limits and a sharp control

For an injective F as in §8.1 we can also take p and all the w's outside im(F). Indeed in (19), w = F t would allow Q = L = I and m = k = 1. To see that we may choose p outside, the image is proper by [Return obstruction §2](return-obstruction.md#2-presentations-and-clean-inputs), since a surjection has the identity as a retraction onto the image. Include in the first wait a test for p ∈ im(F) replying with one missed term. This leaves all exclusions in force.

Thus the image depth of Fᵐ p is exactly m, where depth counts the largest number of successive predecessors. For any Q,L carrying a listed answer into the list, if Q L sends Fᵐ p to Fᵏ p with m,k positive, the image depth of Q(w) is **at most k−1**. This number cannot be lowered as a function of k alone, even at finite count if such examples exist. Take m = 1, L = I, Q = Fᵏ⁻¹. Then Q(w) has exactly k−1 predecessors by injectivity and the missing first predecessor of w. In contrast, Q = Fᵏ maps every w into im(Fᵏ) and sends F p to Fᵏ⁺¹ p, missing the required endpoint by one step.

The exclusion of a closed left inverse is necessary. For F = I take Q = L = I and any two distinct fixed classes. Without a second listed class the step choosing d at b = a is unavailable. No application to the injective singleton C010 has been inferred. A finite sublist in an infinite example does not make every fixed output a listed one. In particular (19) alone cannot force a further solution.

### 8.5 Failure of a proposed converse, even with infinitely many solutions

The tempting step “two distinct fixed points supply Q,L for each p,w” fails. For F = Ω = (λv.v v)(λv.v v) even the conclusion with **the whole infinite fixed set** in place of S holds at all clean p,w with w ≠ Ω. Here and below inequalities mean failure of β-conversion.

The operator is injective by cancellation at the zero Ω. There is no closed left inverse. If J(Ω p) = p at a clean p, track the supplied Ω p to a clean stage of p. It is a zero and every reduct has a proper closed zero Ω. It cannot survive. Thus J(Ω z) = p even with z free, which precludes an inverse. Similarly F p ≠ p at every clean p.

If Q w = Fᵏ r, join to the right side, which retains its k copies of Ω. Follow the supplied w on the Q side. It cannot survive at a prefix Fʲ U, j ≥ 1. Every further reduct of such a prefix has a proper closed zero. It cannot occur as the head Ω since w ≠ Ω, or inside Ω since its proper subterms have no redex. Thus Q z = Fᵏ R(z) openly for a template R, by replay at free z. From the other hypothesis of (19), R(L(Fᵐ p)) = p. The clean reading and the absence of a left inverse force R(L(Fᵐ x)) = p for all closed x. Therefore Q(L(a)) = Fᵏ p at **every** fixed a. That answer is not fixed, by cancellation and F p ≠ p.

The infinite count here also follows directly. The calls D D t with D = λd u.Ω(d d u) are fixed. Before the two initial head contractions the last operand remains a reduct of t, and the operator at this last application can reach a binder. After the two contractions the term has head Ω, with no binder reduct of the operator. Two joins with both sides past these contractions lose a common outer Ω and give a strictly smaller common reduct of the original calls. A smallest join thus identifies the original last operands. This injects all closed classes, including the unsolvable ones.

Two other controls locate the assumptions. Taking w in im(F) makes Q = L = I work at m = k = 1 whenever we keep a fixed input unchanged. Dropping the fiber condition in §8.3 also fails. Take G = P = λx.x I. This is onto via constant abstractions and lacks a left inverse, since G I = G(K I) and I ≠ K I for K = λu v.u. Two different closed fixed classes are available, for example D₀ D₀ t with D₀ = λd t.d d t I at t = I,K. These are fixed and different by §6.1 with one stationary field and one emitted argument. Take the first triple pattern with these two points and Q = L = I. Then (22) holds at every p,w.
