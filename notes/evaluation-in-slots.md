# Evaluating and predicting on passive slots

14 December 2026 · [A141](../research/approaches/A141.md) · [Checkpoint](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7711883415) · [Lean](../formal/FrontierResearch/SlotEvaluation/Completion.lean) · [Review](../reviews/A141.md)

## 1. A sufficient test for one ordinary operator

[Q001](../research/questions/Q001.md) is open. All terms are finite. Inputs range over all closed terms including those with no normal form. Equality means β-conversion with capture-free substitution. Write

    I = λx.x,    K a = λz.a,    Ω = (λx.x x)(λx.x x),
    W = λu a b z.z(u u b a),    T(a,b) = W W a b,    L = λx z.z x.

A **slot** is any term equal to some T(a,b). We have T(a,b) = λz.z T(b,a) and L T(a,b) = T(b,a). Equality of slots reflects both coordinates by [slot recovery](../formal/FrontierResearch/Slots.lean). Recovery is a mathematical implication. There is no general closed projection.

Take an exact [C016](../research/claims/C016.md) classifier C at n transpositions. Write c(a,b) = C ⟨a,b⟩ with Church pairing. The data D consist of the classes

    Z(a,b) = T(c(a,b),c(b,a)),      P w = Z(π₁w,π₂w).

The kernel of c identifies all diagonals, separately identifies each designated transposition with its reverse and otherwise requires equal coordinates. L reverses data. Its fixed classes **in D** are exactly the n+1 anchors, one per symmetric block. For n = 1 they are Z(I,I) and Z(I,λx.x x), distinct by the kernel and slot recovery.

An [A118 run](finite-interpolation.md#1-result) is a sequence of closed maps Qᵢ. For each closed t, eventually at x = t Qᵢ the map sends x into D and fixes both P x and L(Qᵢ x). In particular it eventually maps each given input into D and eventually fixes each given datum. Existence of a run is equivalent to finite interpolation in §3.

Fix the [universal sequence](zero-return.md#3-one-sequence-chosen-before-the-maps) wᵢ from A083, independent of C and the run. It eventually avoids every searchable test missing an entire β-class. Use just one moving slot

    Xᵢ = T(π₁wᵢ,π₂wᵢ).

These are disjoint proper reversal cycles up to orientation. They are eventually outside D, since membership of such a slot in D is searchable and some slot is missing by §3. In any run choose s(i) ≥ i with Q_{s(i)} Xᵢ ∈ D eventually. Such a schedule exists by applying the given-input property separately at each i. Neither sequence nor schedule has a computability assumption.

**Theorem.** If a single closed H satisfies

    H Xᵢ = L(Q_{s(i)} Xᵢ)     for infinitely many i,                         (1)

there is a closed retraction R onto D and the ordinary operator F = L ∘ R agrees with H on **all slots**. Its fixed classes on all closed terms are exactly the n+1 anchors. No agreement at a prescribed input or on any genuine datum is assumed.

Conversely a retraction R gives a constant run with predictor L ∘ R. Thus existence for **some** run and schedule is equivalent to a retraction. In the absence of a retraction, at every such schedule each fixed finite list of predictors misses **simultaneously** from some index on. These are [Forecast](../formal/FrontierResearch/SlotEvaluation/Forecast.lean) and [Completion](../formal/FrontierResearch/SlotEvaluation/Completion.lean). A121 gives runs [without a representative](ordinary-interpolation.md#1-answer-for-an-arbitrary-run) using inputs outside the slots. The theorem here need not give a representative of the sampled run.

## 2. Why one agreement test suffices

Hold any Z in D fixed. At input w let X = T(π₁w,π₂w). Search for a closed Q satisfying

    Q X ∈ D,       Q Z = Z,       L(Q X) = H X.                              (2)

This is a positive search over finite terms, raw names and finite conversion witnesses. Success is invariant under β in w. By (1) it occurs infinitely often on wᵢ. Indeed Q_{s(i)} eventually fixes Z and passes the range test. Hence (2) succeeds for **every** w, else the universal sequence eventually avoids it. Taking w = ⟨a,b⟩ gives every slot. The Q may change with all these choices. This proof also works directly with infinitely many successes separately for each Z. There is no search for the run, a successful index or an eventual property.

It follows that H maps every slot into D. Taking X = Z gives H Z = L Z on D. Use §3 to write H on slots as B x = T(U x,V x). The first two cases there are impossible since a missing diagonal slot would be fixed. Set R = H ∘ B. On arbitrary inputs B yields a slot, hence R lands in D. On slots R x = H(H x) = L(H x). On D this equals x. Thus R retracts and F = L ∘ R agrees with H on slots. Every fixed point of F lies in D by its range, and there F is L. This proves the count including all nonnormal inputs.

**Why construct F separately?** Any H has another implementation on slots

    H⁺ x = x (H ∘ L).

Unfold once on T(a,b). The argument supplied to H ∘ L is T(b,a), so H⁺ agrees with H. Yet H⁺ fixes every X with K X = X, since X d = X for every d. There are infinitely many such classes by [Order.controls](../formal/FrontierResearch/Order.lean). Thus even under (1) the predictor itself need not have a finite count.

## 3. What one slot input forces

**Structure theorem.** Suppose G sends even one closed slot to a slot. At an open slot S = T(x,y) at least one of these equations holds, uniformly in x,y.

    G S = S,        G S = L S,        G S = T(U S,V S) for closed U,V.     (3)

Here is the argument of [Replace](../formal/FrontierResearch/SlotEvaluation/Replace.lean), [Hide](../formal/FrontierResearch/SlotEvaluation/Hide.lean) and [Split](../formal/FrontierResearch/SlotEvaluation/Split.lean). Mark the supplied input slot, keeping its whole current shape on the original side and the fresh slot S or its reversal on the changed side. Track a reduction to a common reduct with the known output slot. On the output side finish pending slot arguments, giving zero or more layers λz.z(–) above a raw slot.

* Under reductions strictly inside a mark, retain the mark. The four [slot shapes](../formal/FrontierResearch/Slots.lean) are closed under parallel reduction with changing fields. Otherwise follow the reduction using substitution, duplicating and erasing marks as required.
* At a crossing where a marked abstraction supplies the function of a redex, its shape must be a layer λz.z A. The original side gives the argument applied to A, which is a reversed slot shape. On the new side S d reduces to d T(y,x). Flip the orientation of the mark. The binder does not occur in A. The reversed case works with x and y exchanged.
* Read the finished original result from the outside. Encountering a whole mark gives the first or second option, allowing for reversals at the enclosing layers. Otherwise each enclosing layer is preserved. In this relation the changed tail also omits the local binder. Indeed substitutions agreeing on the original term and the two fresh fields agree on the changed term, by induction on the marking. At a raw slot neither W W nor W W a can be a marked shape, by the arities and literal head. Each W is normal and a marked shape contains a redex. The two fields are changed versions of closed terms. Replace the marks in each by one fresh variable or L of that variable, abstract it, and supply S. This gives the closed U,V. No separate access to x or y is needed.

For the first two options every T(a,a) is fixed, giving infinitely many distinct classes by recovery. In the last case the slot fixed points of G coincide exactly with **all** fixed points of λx.T(U x,V x). In particular G has a slot fixed point in every case. See [Action](../formal/FrontierResearch/SlotEvaluation/Action.lean).

**Two tests on pairs.** Ask of H at a raw pair (a,b) that

    H T(a,b) ∈ D,       H Z(a,b) = Z(a,b).                                  (4)

[Return](../formal/FrontierResearch/SlotEvaluation/Return.lean) gives both equivalences below.

1. One H passes (4) everywhere iff there is a retraction onto D.
2. Every finite list of pairs admits a common H in (4) iff every finite list of ordinary w admits a common Q with Q w ∈ D and Q(P w) = P w.

For the key exclusion choose a,b with c(a,b) ≠ c(b,a), available outside the finitely many symmetric blocks. Put d = c(a,b). Then T(d,d) is outside D. Otherwise c(s,t) = d = c(t,s) for some s,t, so simultaneous reversal of the kernel gives c(b,a) = d. Thus testing (4) at (d,d) forces the third case of (3). For a global H use Q = H ∘ (λx.T(U x,V x)). Its range is in D and both factors fix D.

For k > 0 ordinary inputs w request the k pairs (π₁w,π₂w) plus (d,d). The resulting readers give B x = T(U x,V x) fixing each P w. Make a **second** request for the k original pairs together with all k pairs (U w,V w). For this answer H use Q = H ∘ B. Both requests have size at most 2k. Conversely use the ordinary tests at T(a,b) and ⟨a,b⟩ for each pair. The empty list has no constraints. The global reverse direction uses the retraction itself.

## 4. Paths of observations

A path uses a finite sequence of closed unary operations and mathematical first or second projections of slots. Each projection is partial, defined only on a slot. [Route](../formal/FrontierResearch/SlotEvaluation/Route.lean) proves stability under conversion and uniqueness where defined.

If a set of slots has closed readers U,V returning their two fields, every path defined at even one member is implemented on **all** members by a single closed term. Proceed through the path. At each projection the preceding operation G has a closed implementation and sends the chosen member to a slot. In (3) the first two cases use the given readers in the appropriate order. The last supplies the new reader directly.

Consequently finite interpolation makes every path defined at one datum defined everywhere on D and closed-realizable on every prescribed finite sample. Include the original datum in the sample. Test a map at Ω and at raw names for this sample. A slot result at Ω gives two closed readers on the whole output by [Slots.uniform](../formal/FrontierResearch/Slots.lean), hence on the fixed sample. With a retraction there is one implementation on D. For a path distinguishing two data, each of the two answers therefore satisfies the [A137](finite-sections.md#1-what-would-a-closed-representative-require) persistence and independent filling tests. [Data.demands](../formal/FrontierResearch/SlotEvaluation/Data.lean) proves the finite-list version. The ordinary ten-position strengthening of A137 also applies, since reading the two inputs first costs only three positions in a separate list.

## 5. Hiding an evaluation inside a slot

Let b(z) have no other free variables. Put g(H) = λz.H(b(z)). For closed X the following are equivalent.

* Some closed t satisfies b(t) = X.
* For H = K Ω and H = Ω a single closed operator sends g(H) to T(H X,–). The other field is arbitrary and can differ at the two inputs.
* One path starting at g(H) returns H X at those same two probes.

Given t, use the closed evaluation at t, or repeat the answer in both fields. For the converse, start at K Ω since g(K Ω) = K Ω. Suppose D(K Ω) is a slot. In that input change the marked Ω to h z under the binder. This gives D(λz.h z). In the [edit relation](../formal/FrontierResearch/SlotEvaluation/Change.lean) any marked Ω can become h u, with u arbitrary, accounting for applications and duplication. The reduction on the original side can be followed on the changed side. Ω only reduces to itself and cannot supply a binder to a surrounding redex.

Join the known result with its slot, finish pending arguments and [read the fields](../formal/FrontierResearch/SlotEvaluation/Expose.lean). A mark cannot cover the outer W structure. Under λv.v(–) the changed tail **may** now contain v through an argument u. Apply I to strip the layer, reversing the coordinates whenever the changed result is a slot. This yields two closed readers of h, correct whenever D(λz.h z) gives a slot. For an abstraction h, λz.h z = h by β alone.

If the original first field equals Ω, reduce that field further to literal Ω by confluence and rigidity. The new side either stays Ω or has the form h(J h) for one closed J, uniformly where the slot result is defined. See [Choice](../formal/FrontierResearch/SlotEvaluation/Choice.lean). The argument applies through a whole path. Use the two readers successively wherever a projection occurs, then place the final answer in a slot with a constant second field. This is [Observe.applyOnce](../formal/FrontierResearch/SlotEvaluation/Observe.lean).

At h = g(Ω) the required answer Ω X differs from Ω. Hence it equals g(Ω)(J g(Ω)) = Ω(b(J g(Ω))). Cancellation of the inert head gives the desired closed t = J g(Ω). See [Pair](../formal/FrontierResearch/SlotEvaluation/Pair.lean) and [Detection](../formal/FrontierResearch/SlotEvaluation/Detection.lean).

Apply this to b(z) = Sₚ(z), the [A140](open-fixed-equations.md) solution at key p. At a representative of an A118 run, for **each** implementing key exactly one anchor admits even this two-probe evaluation by a path. At sufficiently late stages and n > 0 a fixed class missed by the direct key always exists. That class can depend on the stage. These conclusions concern evaluation on an auxiliary image. They do not imply that an ordinary retraction on D would perform the evaluation.

## 6. A control for injective encodings

This is an **ordinary argument** using [A076 §1](suffix-return.md#1-result) with one prior partial rule. At a key p = (A,B) let p X mean A X B. Encode the input as nested Church pairs and prescribe the raw output pair

    ⟨p,⟨X,gₚ(H)⟩⟩  ↦  (K(H X), Ω)     whenever p X = X.

Here gₚ(H) = λz.H(Sₚ(z)). Enumerate p,X,H with finite conversion proofs and saturate the graph in the input. Equal inputs give equal key components and equal X by projections. The construction of S is congruent in the components. At the common fixed X, equality of the g values implies equality of H X by [A140 transfer](../formal/FrontierResearch/OpenFixedEquations/Evaluate.lean). Thus the prescribed answers are coherent even before taking the block quotient.

A076 supplies one exact C at n = 1 with a closed row mapping these inputs to E(H X), where E(y) = Z(K y,Ω). The construction chooses C **after** the rule. Each such pair is nondiagonal and outside the designated transposition since Ω has no normal form and cannot equal an abstraction. Thus E is injective by exactness, slot recovery and application of K y to I. This works even at a missed solution, for example X = I for the direct identity key. Nevertheless the classifier has no return, by the mixed input obstruction in A076.

In fact no one path decodes even two different E(y) values correctly. Otherwise the A076 readers on D and §4 give a closed decoder J correct on those two points. The map E itself is that prescribed row after a closed precomposition. Use the direct identity key, X = I and the argument K y = gₚ(K y). Then E ∘ J would be the row after a closed operation and have at least two fixed classes. This contradicts the one-equation case of A076 §1(5). The row there uses the classifier's chosen total extension, agreeing with the prescription at all inputs used here.

**Open step.** Does finite coverage at n = 1 force a single predictor in (1) for some choice of run and schedule? Equivalently, can all finite lists in (4) pass while every H fails (2) at all sufficiently late probes for some datum depending on H? No such prediction has been constructed for an exact classifier at positive n. Failure on one run would leave other runs open. The simultaneous equations of [A099](../research/approaches/A099.md) and the target collapse in [A103](../research/approaches/A103.md) remain as before.
