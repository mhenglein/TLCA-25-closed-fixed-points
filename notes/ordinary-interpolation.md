# Which run could give an ordinary operator?

14 December 2026 · [A121](../research/approaches/A121.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7701869195) · [Lean](../formal/FrontierResearch/OrdinaryInterpolation/Main.lean) · [Review](../reviews/A121.md)

## 1. Answer for an arbitrary run

Keep the [A118 notation and hypotheses](finite-interpolation.md#1-result). Fix an exact C016 classifier C with n+1 symmetric data. Write D = range P for its data, L for slot reversal, and F(Q) x = L (Q x). A closed Q passes at w when Q w ∈ D and Q (P w) = P w. Equality means β unless indicated. A run Qᵢ must eventually pass at t Qᵢ and fix L (Qᵢ (t Qᵢ)) for every closed t. A representative for this run is a single closed H satisfying

    for every closed x,  H x = F(Qᵢ) x  for arbitrarily large i.               (1)

The indices can depend on x.

**Theorem.** Suppose every finite list passes under some one Q. There is a fixed computable sequence of distinct closed inputs wⱼ outside all two-slot terms, independent of C. For **any** sequence dⱼ of ordinary data there is a run with

    F(Qᵢ) wⱼ = dⱼ     for all sufficiently large i, for each j.               (2)

The run stabilizes the searchable predicates and gives exactly the n+1 constant fixed classes on expressions t Qᵢ modulo eventual β, as in A118. We can choose dⱼ on disjoint proper reversal cycles such that for **each** closed H

    H wⱼ ≠ dⱼ     for all sufficiently large j.                               (3)

Such a run has no representative. **If a closed retraction exists**, we can even take every Qᵢ to be an actual retraction. Then each F(Qᵢ) has exactly n+1 ordinary closed fixed classes. The constant run at one retraction has a representative.

Thus as soon as the finite tests pass there is a run for which extraction fails. The question about **some** representable run remains exactly the question about retractions. The proof supplies neither a classifier passing all finite tests nor a finite count above one.

## 2. Running arbitrary programs while fixing all slots

Write T(a,b) for the slot of [C016](../research/claims/C016.md). It reduces to λz.z T(b,a). Let I be the identity and K the first projection. Write ⟨x,y⟩ for Church pairing and π₂ for its second projection. Two successive applications of any slot to I recover that slot.

**Copy lemma.** There is one closed E such that for every closed program t there is a closed W with

    W T(a,b) = T(a,b)    for every a,b,       W (E x) = t x    for every x.    (4)

Here is a short ordinary proof. Set

    E x = λa b c.c x,             W y = y (λu.K) y t.

On a slot the first application returns K, which chooses y. On E x the result is t x. Even the choice of t can be left open in this proof.

The [checked version](../formal/FrontierResearch/OrdinaryInterpolation/Copy.lean) gives another E for which W always has the form λy.y k with k chosen from a simple recursive sequence. Its k supplies an odd number of identities. For an enumeration tᵢ covering the terms up to β, make a closed [stream](../formal/FrontierResearch/OrdinaryInterpolation/Stream.lean) with

    Vᵢ = ⟨K (K Vᵢ₊₁),tᵢ⟩,             Vᵢ I I = Vᵢ₊₁,         π₂ Vᵢ = tᵢ.

Use the interpreter and successor on the enumerator state under a fixed point. Let kᵢ y apply y to 2i+1 copies of I, and take E x = λu.(π₂ (u (K V₀))) x. Then kᵢ (K V₀) = Vᵢ, so Wᵢ(E x) = tᵢ x. On a slot, the first exchange before kᵢ receives its argument and the odd number after it give the identity. In either proof t = I shows injectivity, and varying t between two unequal constants proves that E x cannot equal any slot. No normalization of x is required.

Take gⱼ to project position j in a stream of nested Church pairs, starting at zero, and put wⱼ = E gⱼ. A finite stream with distinct entries at any two prescribed positions distinguishes those projections. Thus the wⱼ are distinct too.

## 3. Finite requests

Suppose a list of tests l and the first m values of (2) are required. Put bⱼ = L dⱼ. Choose a finite stream s containing raw names vⱼ with P vⱼ = bⱼ for j < m. In (4) take t x = P (x s). Then W wⱼ = bⱼ for these positions.

Use the finite-test hypothesis on l, all W x for x in l, and all vⱼ just chosen. Call a successful map h. The composite Q = h ∘ W passes l. The extra tests give h (W x) ∈ D, and W fixes every P x, so h (W (P x)) = P x. Also Q wⱼ = bⱼ, giving (2) at those positions. For any fixed prefix the equations Q wⱼ = bⱼ are searchable and invariant under changing Q by β. This is [Prefix.prescribe](../formal/FrontierResearch/OrdinaryInterpolation/Prefix.lean).

If h is already a retraction, the composite remains a retraction. More generally for any t, choosing W by (4) gives a retraction agreeing with t x on E x **wherever** t x lies in D. No test of membership is needed by the composite.

## 4. The sequence and the diagonal

At stage i keep the first i+1 equations and apply [A118's self-test](../formal/FrontierResearch/FiniteInterpolation/Trial.lean) to the first i+1 templates. This works by §3 applied to arbitrary further lists. Choose a successful program at each stage, then thin using the [stabilization theorem](../formal/FrontierResearch/FiniteInterpolation/Thin.lean). The retained indices tend to infinity. The [table proof](../formal/FrontierResearch/OrdinaryInterpolation/Table.lean) also treats the case with a retraction by using actual retractions from §3 and thinning. No effective choice between these cases is claimed.

Let τᵢ be the distinct normal witnesses of [SwapLabels](../formal/FrontierResearch/SwapLabels.lean). For a fixed j consider all the data

    Z(τ₂ⱼ₊₁,τ₂ₖ₊₂)     as k ranges over the natural numbers.

Neither coordinate is witness zero. The indices have opposite parities. Exactness and slot recovery give equality only at the same j,k, and never with the reversal of any entry. Choose k at row j so as to avoid the values tᵢ wⱼ for i ≤ j. Finitely many exclusions suffice. This gives (3) and the [proper cycles](../formal/FrontierResearch/OrdinaryInterpolation/Diagonal.lean). Equations (1) and (2) would force H wⱼ = dⱼ for every j, which proves the contradiction.

[Main.badRun](../formal/FrontierResearch/OrdinaryInterpolation/Main.lean) gives an equivalence, since the run on the right already implies all finite tests by using constant templates. [Main.bothRuns](../formal/FrontierResearch/OrdinaryInterpolation/Main.lean) has the explicit assumption of an actual retraction.

## 5. Effective readings and stronger runs

The rest of this note gives ordinary arguments.

**Exactly which tables can one program read?** A table on wⱼ can be read by one closed term if and only if it has a computable list of names up to β. Necessity follows by writing down its applications. For sufficiency make a stream whose jth head computes and decodes the required term from j, using the [same interpreter](../formal/FrontierResearch/Interpret.lean) and ordinary representation of partial computable functions. The tail is a fresh call at j+1, independent of the computation at j. Apply (4) to the program applying its input to this stream. This works even on the domain of a partial computation, leaving the other positions unconstrained. Hence (3) excludes any partial computable list of names agreeing with dⱼ infinitely often. This is a claim about correctness where defined. Divergent computations need no assigned value.

For data with computable names, if a retraction exists, apply §3 with the reversed values to obtain one actual retraction giving the specified table after reversal. Its constant run satisfies (1)–(2). Thus, for any fixed table of data, existence of a representable run with that table is equivalent to **both** an ordinary retraction and computable names for the table. Every choice of a computable binary sequence of the two fixed anchors at n = 1 is permitted whenever one retraction exists. Conversely, from a representative we can recover such bits by searching the two equalities at each input, since the two anchors are distinct.

**Stabilizing all c.e. questions.** The [larger algebra of A118 §4](finite-interpolation.md#4-a-larger-algebra-where-every-element-can-be-tested) is also available. Call a c.e. set of maps sufficient here if any finite list can pass along with any finite prefix of the given equations. Each prefix is a finite, positive test even if there is no computable infinite table. Use the decreasing sets from A118. On a negative decision for intersection with a c.e. set, retain the successes of one blocking list and prefix. This is sufficient by union of lists and maximum of prefix lengths. In the waiting-name argument for a self-query, include the prefix in the search. First settle the domain of a partial query. Explicitly schedule every finite prefix as well. If a retraction exists, one can start with its composites with the readers Wᵢ in §2, a sufficient c.e. family consisting only of retractions. This gives the stronger run and preserves (2).

**Computable approximation before thinning.** Without assuming a retraction, the diagonal in §4 has a computable approximation. At each j keep k in 0,…,j+1, searching for matches to the first j+1 values. Mark a k whenever a match is found and use the least unmarked k. At most j+1 can ever be marked. Each choice settles. At stage i use i steps of these approximations at j ≤ i, then search for the first successful map satisfying this finite prefix of equations and the strengthened tests for the first i+1 templates. Existence was proved in §§3–4. Under finite coverage this gives a computable run satisfying (2)–(3). Stabilization of all c.e. predicates still uses a possibly noncomputable thinning.

## 6. A separate failed approach to a counterexample

We also tested an auxiliary range, without the C016 kernel. The obstacle is worth recording because a positive cycle test can look like an invariant of an answer.

Use the [A115 literal list method](represented-actions.md#literal-list), with distinct tagged constructors A,B,Qₙ and distinct normal codes S(t,y) of pairs of **written** closed terms. Put d[x] = J(A(x)) and H t X = J(B(t,X)). Print the following links for all indicated terms.

    A(Qₙ(d[y]))   — A(y)          when the code of y is at most n,
    B(t,d[y])     — A(S(t,y))    for every t,y.

Use a distinct normal index tag to distinguish the Qₙ, and keep the tag of S disjoint from these. The normal codes in the last entry use the requested syntax at the enumeration stage. The decoder in d[y] need only give y up to β. By [C021](../research/claims/C021.md) the maps x ↦ d[Qₙ(x)] land in the image of d everywhere and fix the first n names there. Thus all finite local tests pass for this image. A retraction R would give the selector Θ (λx.H t (R x)) in that image since H t maps it into itself. We sought a computable invariant of solutions preventing such a selector.

On raw β-classes draw edges S(t,y) → y of weight one and Qₙ(d[y]) → y of weight zero for the allowed names. The [deterministic cycle calculation of A115](represented-actions.md#4-an-effective-family-with-no-uniform-choice) fails here. Fix any solution d[x] = H t d[x]. For arbitrarily large n choose a waiting name z instructed to compute n larger than its own code and the code of x, then return S(t,Qₙ(d[x])). Such self-reference uses the [usual waiting names](equivariant-numberings.md#1-setting). We have

    d[z] = H t d[Qₙ(d[x])] = H t d[x] = d[x].

The raw graph therefore has the cycle z → Qₙ(d[x]) → z. The second edge uses the small name z and d[z] = d[x]. The n tags and normal codes make the cycles disjoint as n increases. Solutions already exist for each t by taking a waiting name x returning S(t,x). Thus one solution can carry infinitely many different cycles of weight one. The extra identifications invalidate the proposed cycle identifiers. We obtained no proof that this auxiliary image lacks a retraction.

## 7. Remaining question

An arbitrary run can fail (1) even with stable, ordinary answers throughout the specified family of probes. Can requiring eventual agreement with some ordinary value at **every** closed input force representation? Existence of even one representable run at an exact C remains open. So does the [original count](../research/problem.md).
