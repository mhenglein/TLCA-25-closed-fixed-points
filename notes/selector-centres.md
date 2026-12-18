# Which choice of fixed point can be a unit?

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828555219) · [First tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7828926544) · [Checks](../reviews/selector-centres.md)

Work with finite untyped terms and pure β-conversion. S(F) counts all closed solutions of F x = x modulo β, including divergent ones. Write N(F) for its cardinality. The [original problem](../research/problem.md) is **open**.

* Section 1 gives a counting test for an arbitrary two-class operator. To get a prescribed finite count one needs only finitely many further **row sizes**. Their solutions need no prescribed form.
* Sections 2–4 concern the [reversed rows](../research/claims/C028.md). One parameter setting preserving both letters and another erasing a free input can force every positive finite count. The proof compiles around the live argument, including occurrences under binders.
* Section 5 finds the first missing number for simultaneous controls confined to the two letters, conditional on a missing count. Section 6 removes the row hypotheses for a consequence of finite observable range.

The counting theorem in §1 has a [Lean stdin proof](../experiments/selector-centres/trace.py#L132). The erasure and choice arguments have separate checked parts. The full argument connecting them and the remaining sections are ordinary proofs.

## 1. A finite test for each target

Suppose S(F) = {A,B} with A ≠ B. Let T be a binary expression with

    T(B,A) = A,                    T(B,B) = B.

Only these two values are required. Choose a closed R with N(R B) = 1. Form the tree starting at A with children T(a,A) and T(a,B) at a. At depth zero there is just the root.

**Theorem.** If N(R a) = 2 at all nodes of depth strictly below n, every integer from 1 through 2ⁿ occurs as the full count of a closed operator. Different targets may use different T and R.

Call the same test starting at a good for n steps if it holds in that tree. The test has at most 2ⁿ−1 nodes. At n = 0 use the empty test. For k in the stated interval we build a closed H such that

    N(H B) = k,              N(H a) = 2ⁿ whenever a is good for n steps.

Use H constant with a constant operator as value for n = 0. For the induction from n to n+1 put m = 2ⁿ. A good a for n+1 steps is good for n steps and both its children are good for n steps. This holds in particular at A under the new test.

Use the [pair construction](../formal/FrontierResearch/Forests.lean#L25) with projections p,q. With old family H, row D and update L the new family is

    a ↦ λw.⟨D a (p w), H (L(a,p w)) (q w)⟩.

Every fixed w equals its output pair. Projecting forces x = p w in S(D a) and y = q w in S(H L(a,x)). Conversely each such pair is fixed. Projections separate all the pairs, even if the two tail sets coincide.

* For k ≤ m use the old family with count k at B. Take D = R, L(a,x) = a. There is a single head at B. At a good a there are two heads, both followed by m solutions. The heads can be any closed terms.
* For k > m use the old family with count k−m at B. Take D constantly F and L = T. At B the two tails use A and B, giving m+(k−m). At a good a both tails give m.

This proves the theorem. In particular no decision procedure for row sizes is assumed.

### A test independent of the tree

Let P be the set of classes L A for closed L with L B = A. It contains A. Suppose T also satisfies T(A,B) = A. Then a in P implies T(a,A) and T(a,B) belong to P. Given a = L A, use the maps

    v ↦ T(L v, v),                v ↦ T(L v, B).

So N(R B) = 1 and N(R a) = 2 throughout P imply all positive finite counts. The [collision theorem](../formal/FrontierResearch/Forests.lean#L220) supplies such a T for one of the two orientations of any two-class F. It gives a **unit** at B in that orientation, meaning T(B,x) = T(x,B) = x on the letters. No law at (A,A) is needed. The [checked result](../experiments/selector-centres/trace.py#L235) includes the case of a test R available in both orientations, allowing the choice of R to depend on the orientation.

## 2. What would have to fail for the reversed rows?

Now assume closed Q,A,B with

    A ≠ B,                 S(Q A) = {A,B},                 S(Q B) = {A}.       (1)

If some positive count is missing, [C027](../research/claims/C027.md) and [C028](../research/claims/C028.md) forbid a map swapping A,B and a binary term with unit A on the letters. Every unit is then at B. For each such T, if k is missing, take **any** n with k ≤ 2ⁿ. At some node a of §1 of depth < n,

    a ∈ P ∖ {A,B},          N(Q a) ≠ 2,          S(Q a) contains a nonletter.  (2)

Indeed use R = Q. The failed size excludes A. Membership of B in P would give a swap. If only letters occurred, the nonempty row with size different from two would have just one solution. Write a = L A and L B = A. If the one solution is A, then the family v ↦ Q(L v) has the [C027 orientation](../research/claims/C027.md) on the letters B,A. If it is B, apply a single fixed point combinator to Q t to get a selector h(t). Its value at B is A, hence h(A) = A by the swap prohibition. But h(a) = B, so v ↦ h(L v) swaps the letters. Both cases are impossible.

The same proof uses any R(v) = Q(J v) with J fixing both letters, with the three properties in (2) then holding at J a, since J a is still in P. Only a needs to be a node of the tree. This tests a different side of A from [C031](../research/claims/C031.md), which uses L A = A and changes the input to B. Neither test enlarges S(Q A).

## 3. Compiling around one erasure

**Theorem.** Under (1) every positive finite count occurs if some closed H and closed c,d satisfy

    H(z,A) = A   for every closed z,          H(c,B) = B,
    H(d,t) has a reduct without the free name t.                             (3)

The first condition is only on closed substitutions. If it held openly, [perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217) with the last condition would make H(c,B) = A. We do not have a witness for (3) under (1).

### One parameter removes everything removable

Put D = λr a.r r and e = D D, so e → λa.e. For any expression W(z,t), loss of free t at any closed d implies loss of t at e. Other names may remain free.

Lift the reduction after putting d for z to the open term, using [masks](../formal/FrontierResearch/BohmView.lean#L34). A subexpression with head z and any number of arguments can stand for an arbitrary tested subterm. Skip steps inside it. If it supplies the binder at a contraction, the whole application in the open reading still has head z and can stand for the result. Elsewhere reduce in the open term, copying masks by capture-avoiding substitution. Thus at some open reduct every t is inside one of these spines. Substituting e and removing all arguments proves the assertion. This one e is independent of the expression and variable. See the [stdin lemma](../experiments/selector-centres/trace.py#L61).

### Protecting the recursive call

Apply the lifting to H(z,t). Take disjoint maximal z-headed spines in the open reduct, including bare z. Abstract each over its enclosing local names and replace it by a fresh slot applied to those names. Call the abstractions Lᵢ(z,t). With closed z,t they are closed, and Lᵢ(e,t) = e, even with these extra binders. Indeed the body discards all operands and e = λa.e for fresh a. All remaining syntax, including the reapplications to local names, is independent of z,t.

Compile Q applied to this remaining expression. Guard every application recursively by a new variable j, translating u v to j u′ v′, and abstract j. The slots are free atomic leaves. Fill them with the literal Lᵢ(z,t) to obtain C(z,t). With J = λa b.a b and R = λs q.q J s we have openly in x

    R x C(z,t) = Q (H(z,t)) x.

At z = e use instead the β-equal code C₀ with e at each slot. No slot is the operator of an application in the template. Every reduct of C₀ is the same template with extra binder prefixes at individual e leaves. In particular the only redexes in these reducts have shape D D. Coding the entire closed operator independently at each z,t would lose uniformity in t at c.

Use the [two normal tags construction](paired-inputs.md#1-keeping-the-input-free), now with a code parameter C. For a closed normal tag i write

    Vᵢ = λv p f.f (v v i R C),     Zᵢ = Vᵢ Vᵢ,     Uᵢ(C) = Zᵢ i R C.

The seed Zᵢ unfolds to λp f.f (Uᵢ(C)), so Uᵢ(C(z,t)) is a fixed point of Q(H(z,t)). This holds with no normality of C. For each i the choices are given by one closed map of z,t.

### The collision

Suppose a positive count is missing. At z = c the map in t gives A at B by (1), hence A also at A, since a swap is impossible. At t = A the map in z has range inside {A,B} by (3). Every finite range of a closed unary term is a singleton. For instance use [one common argument](../formal/FrontierResearch/Flexible.lean#L145) at Q A. Hence at e both distinct normal tags give A. The [choice implication](../experiments/selector-centres/trace.py#L108) in Lean takes the next collision implication as a hypothesis.

Join the two answers using C₀. Track each seed through the reductions, copying or erasing by substitution. The surviving seeds may have evolved their two code copies independently. At a root step pass the mark to the new self-application of the right half. The left half supplies the arguments i,R and a reduct of C₀. Assign generation zero initially and increment it at each such step. Seeds of the two histories cannot coincide because their tags differ. Neither can be strictly inside the other, since the only inner redexes are D D and a seed half starts with three binders.

Use n strictly greater than all generations on either finite path. Read a marked seed of generation g as

    λp f.f ((Q A)ⁿ⁻ᵍ⁻¹ x).

The power here denotes iteration. The reading respects each step up to β, including when the two copies of C₀ were reduced differently. At an unfolding, applying the successor reading to the three arguments gives the indicated power in the preceding body since R u C₀ = Q A u. The initial answer reads as (Q A)ⁿ x. At x = A the reading restores every seed up to β by fixedness and the collision. Use independent variables for the two disjoint terminal groups at the join. Setting either to A gives (Q A)ⁿ of the other. This gives a binary unit at A on both letters, contradicting [C028](../research/claims/C028.md).

In particular the mere equality of H(d,t) at all **closed** t does not supply the open reduct used in this proof. Also, a closed selector specialized at a nonnormal code need not have disjoint seeds by this argument.

## 4. Where a parameter must stay live

Here are two checks on attempts to run §3 backwards.

**One edge.** Write F = Q A and G = Q B. The closed updates on a pair

    (F x, Q x y)              and             (Q y x, F y)

both have exactly the three pairs (A,A), (A,B), (B,A) as fixed points. This follows from (1) by reading the independent coordinate first. No family of simultaneous updates K(z,x,y) can contain both as open β-expressions in x,y and have exactly this fixed set at every closed z. Indeed, at e of §3 the first output must lose y and the second must lose x. The legal pairs then force the illegal pair (B,B) fixed as well. It suffices that e has this exact set.

More generally, at any illegal tuple s take a coordinate i where the update at e differs from sᵢ. Make an undirected graph on all tuples, joining p(u) and p(v) for every closed tuple-valued program p whenever some parameter makes the ith output on p(t) lose free t. Use arbitrary closed u,v. Every edge preserves the ith output at e. The component of s therefore contains no fixed tuple at e with ith entry sᵢ, even along paths using different parameters and passing through nonletters.

**Transient values.** Under (1) and a missing count, consider the first update K on Church pairs. It has a choice C with a binary operation U giving Kᵐ on both axes through C for some m ≥ 1 by [the open cut](paired-inputs.md#1-keeping-the-input-free). If the first coordinate of C were A, use the pair p(t) with first component t and second component that of C. The first projection of U(p(x),p(y)) would be a unit at A on the letters, since the first component evolves autonomously. Hence C = (B,A). This argument does not require the other component to stay within the letters en route.

For all n ≥ m and all closed programs p,J with p(A) = C and J(C) = A,

    J(Kⁿ p(B)) ≠ B.

Otherwise apply J to U on the two inputs Kⁿ⁻ᵐ p(x), Kⁿ⁻ᵐ p(y) to get the prohibited unit. Taking p(t) = (B,t) shows that no map preserving A can send Gⁿ B to B for n ≥ m. In particular B is not periodic for G, by taking multiples of a putative period. This last conclusion also follows directly from the cut at the unique fixed class of G.

## 5. A limit on simultaneous letter controls

Continue to assume (1) and a missing count. Consider a system

    xᵢ = Q(fᵢ(x₁,…,xᵣ)) xᵢ

with arbitrary closed programs fᵢ. Interpret fixed tuples as Church tuples of the outputs, so projection and repacking give both directions. Among tuples of letters identify a support with the positions carrying B. Suppose that

* every closed fixed tuple consists of letters, and
* all fᵢ take letter values on fixed supports, their immediate subsets and all minimal nonfixed supports.

Then the count is the number of independent sets of a finite undirected graph with at most one cycle per component. **71 is the first positive integer missing** from these graph numbers. This does not exclude 71 for general closed programs, nor does it prove the graph numbers attainable in β.

### Why even arbitrary controls reduce to one parent

A map taking letter values on two comparable supports cannot take B on the smaller and A on the larger. Vary the added entries by one variable to get a swap. Thus deleting one B from a fixed support gives a fixed support. Indeed each remaining B still has control A and each A is fixed under either control. Iteration gives a downset, a family closed under taking subsets. It is nonempty by the fixed point theorem and the first hypothesis.

Adjoin the minimal nonfixed supports. The result is still a downset. On it each control is constant or a projection. To see this, two B-valued supports must have B-valued intersection. Otherwise put B on the intersection, x,y on the respective differences and A elsewhere. The resulting binary expression has unit A on the letters. Therefore a nonconstant control has a least B-valued support S. If S has at least two elements, split it into two nonempty parts, using x and y there and A elsewhere. All four supports tested are subsets of S. This gives a unit at B taking (A,A) to A, excluded by [C028](../research/claims/C028.md). Hence S is a singleton, proving the assertion by monotonicity.

With these constants and projections, constant B or a self-parent forces the corresponding position to A. Discard it. Every other surviving parent link prohibits the two ends from both carrying B. All fixed supports obey the resulting constraints. Conversely any nonfixed support contains a minimal one, already violating a constraint since all controls there are represented correctly. Forget directions, duplicates and links touching forced positions. Each remaining vertex names at most one parent, giving at most one cycle per component. Without the test at minimal nonfixed supports the converse need not follow from this argument.

### Counting check

A prime count needs a single nonempty component since counts multiply and each nonempty component has at least two independent sets. For a connected n-vertex graph the count is at most 2ⁿ⁻¹+1. Take a spanning tree and distinguish absence or presence of a leaf. Absence uses the bound on n−1 vertices, presence gives at most 2ⁿ⁻² sets. Start at n = 1.

For n ≥ 1 a connected graph with at most one cycle has count at least Lₙ with L₁ = 1, L₂ = 3 and Lₙ = Lₙ₋₁ + Lₙ₋₂. These are the cycle counts from length three on, by counting binary words on a circle with no adjacent ones, or taking the trace of powers of the matrix with rows (1,1), (1,0). The matrix satisfies M² = M+I. For a leaf apply the same two cases, reconnecting components after deleting it and its neighbor by adding edges if needed. That cannot increase the count and adds no new cycle. The first two sizes follow directly.

Thus 71 would require n = 8, since n ≤ 7 gives at most 65 and L₉ = 76. The [enumeration](../experiments/selector-centres/trace.py#L266) starts with a single vertex or a cycle and attaches leaves in all parent orders. This covers all cases by reversing leaf deletion. For eight vertices the [direct subset counts](../results/selector-centres/trace.json) are

    47–70, 73–77, 80, 82, 83, 84, 97, 98, 129.

Closing the lists through eight vertices under multiplication up to 71 gives every positive integer below it. The enumeration is finite evidence for the graph calculation only.

With longer forbidden sets the combinatorial limitation disappears. Given a downset of m supports, appending a free bit gives 2m supports. To obtain 2m−1, choose a maximal support S and prohibit the new bit together with all of S. Exactly one old support contains S. This gives every size from the one empty support by induction. The [direct check](../experiments/selector-centres/trace.py#L295) constructs the actual sets through 256. A control forbidding a longer set need not be a term satisfying the two letter hypotheses.

## 6. Simultaneous choices without the row hypotheses

Drop (1). Take arbitrary closed programs K(z,x), P(z,x). Write K_z,P_z for the corresponding unary maps. Suppose the set

    { P_z(X) | z closed, X ∈ S(K_z) }

is finite. The sets S(K_z) themselves can be infinite. There is a common observable answer b and a choice Uᵢ(z) in S(K_z) at every closed normal tag i and each closed z, with P_z(Uᵢ(z)) = b. One may choose syntax representatives of z once.

For any finite nonempty list of parameters zᵢ at **distinct closed normal** tags i, there is one expression L in as many variables and one n ≥ 1 such that, with all other inputs set to their respective Uⱼ(zⱼ),

    L(…,xᵢ,…) = P_{zᵢ}(K_{zᵢ}ⁿ xᵢ)                         openly in xᵢ.

Parameters can repeat. Where the fixed set for one parameter is finite its chosen answer before observation is independent of the tag.

To prove this use the normal guarded code p of z itself with p J = z, using J from §3. Compile K(p J,−) with p an external leaf as in §3. With p normal the entire resulting code is normal. Use Uᵢ of that code. For arbitrary closed p,i this gives a fixed point at parameter p J. The observations form a closed family in p,i, hence have one value by finite range, varying one input at a time. The same argument with p fixed proves the tag assertion. In particular, if two values of the closed family differed, its range would be infinite. The range fact follows from [precompleteness](marked-answers.md#2-what-a-classifier-can-see), since finite exhaustive representatives would give a total computable invariant on all closed inputs by parallel proof search.

Reduce the finitely many equal observations to one common reduct by confluence. Keep the seed history on each path, starting inside its observer. Every surviving seed has just one redex, at its root. The distinct tags prevent coincidences. Cut the paths at one common n greater than all generations as in §3. Restoring every group except i restores its original syntax up to β, since its own fixed point is used. This proves the open identity. The common answer b can depend on the family and its presentation.

For example, if F has a finite fixed set, apply this test to any parameterized presentations whose entire observed fixed sets are contained in S(F). If each has finite fixed set and its observer is the identity, there must be a common fixed answer with a unit on each set, using two tags at the same parameter. This differs from taking a universal selector at a single live argument z. The normal code for z was chosen on syntax and need not be obtainable from z by a closed program.

### Two finite ends suffice to force an infinite family

Under (1) and a missing count, let K be **any** closed family giving the two edge updates of §4 at some two closed parameters. Here require just pointwise equality on **all** closed inputs with the projected and repacked operators. There is no family-wide finiteness assumption here.

In the preceding construction use identity observation. At either endpoint separately the fixed set is finite. With its chosen normal code, two tags thus give the same solution and a unit with power axes for that operator. This uses just the cut at that one code, without comparing answers at the two ends. The transient test now forces (B,A) at the first end and (A,B) at the second. Closed powers suffice in that test. Keep the tag fixed and vary the external leaf p over all closed inputs. The resulting closed family of solutions hits both different answers, hence has infinite range. No partial computable β-invariant classifier defined on the entire union of fixed sets can separate those two answers. Otherwise its composition with the family would be a nonconstant total computable invariant, impossible by precompleteness. The conclusion holds even for a classifier given the parameter p J as well, with invariance on pairs and the two indicated parameter values.

This is about the **union**. It does not require any individual row to be infinite. In particular it does not give a third solution at either finite end.

**Next test.** In (2), can one control the count at those lower parameters without requiring either solution to be a letter? Even a sequence of finite tests as in §1 with varying R would suffice for the conditional implication. For the unrestricted problem the separate issue is to find presentations covered by §6 with incompatible demands on b, or to construct a genuine first two-class operator with an exhaustive upper bound.
