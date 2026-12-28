# A lost value would have to retain every inert term

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8146737649) · [Feedback](feedback.md) · [Lean proof](Lasting.md)

## Result

An inert term d here is closed and has no β-reduct that is an abstraction. Say that **W retains d** when

    there exists U with W →* U such that
      for every U →* T there exists d →* d′
        with d′ a literal closed subterm of T, possibly under binders.

This is the Lasts predicate in Lean. Rich W requires this for **every** inert d. The threshold U may depend on d. Reductions are finite and may go under lambdas.

Take any closed C with C(h,x) = k for every fixed frame h x = x. Write C(h,x) for C applied to the Church pair. There is no assumption on any other values of C. For any closed R, if R(k) = W but R(C(h,x)) differs from W at even one frame, then W retains every inert d. More generally the conclusion holds for the common value W of any reading on fixed frames if that reading varies on pairs at all. C need not be the literal C021 list.

In [the feedback equation](feedback.md), suppose z is fixed by V k. If H does **not** fix ⟨z,k⟩, then z retains every inert d. This conclusion and its consequences below require **no finite-count assumption** for H or V k. Conversely a single failure of retention guarantees an actual lift. The conclusion concerns an individual old solution, regardless of how many other solutions survive.

## A pair that can be changed

For an arbitrary inert d put p = point d, so d p = p. Use the fixed frame

    (d, d p).

The form of the second input matters. Each distinguished occurrence to be changed starts with a literal d, either alone or at the head of an application. Neither expression can turn into an abstraction and consume an outside argument. The only required fact about p is its fixed equation. There is no requirement that p itself be normal, inert or syntactically unchanged by reduction.

Starting from R(C(d,d p)), mark those two inputs for simultaneous replacement by arbitrary h,x. Even if related terms occur elsewhere, only the displayed sites are initially marked. Replace whole sites independently. Through any finite β-reduction of the original term we can track a reduction of the edited term as follows.

* Within a site, every reduct still has a closed reduct of d at its head, possibly with further arguments. Skip that work on the edited side. The head can never be a lambda. A partial application of that head therefore cannot fire across the boundary.
* At an outer contraction perform the same substitution on both sides, copying or erasing whole sites as prescribed. Renaming and substitution preserve a closed head under any number of binders. Any changes inside its arguments are harmless. New redexes created only by the edits need not be contracted.

In Lean, Stem records the head and its spine. Edit allows arbitrary changes of whole such spines. Edit.push transports a parallel reduction. The root case uses Edit.subst after excluding an edited lambda in operator position. Edit.pushRed iterates this even if all the edits disappear. The result on the two sides either agrees literally or the original contains a closed reduct of d.

Join the original reading to W at U by Church–Rosser. Continue along any path U →* T. If T contained no closed reduct of d, changing both inputs to the frame at which the reading differs would lead to the identical T. This contradicts the differing value. Thus every such T has the required subterm. This proves the claimed order of quantifiers. In particular it is unnecessary to find subterms in every original spelling before taking the join.

## The lift

Apply the result to the reading w ↦ V w z. If z fails to retain some inert d, then V C(h,x) z = z for **all** h,x. Solve

    w = C(H,⟨z,w⟩)

by ordinary self-application. This w is an output of C, so V w z = z. Both components now agree before any use of H-fixedness. Hence H fixes ⟨z,w⟩ and the marker law gives w = k. In contrast, assuming w = k in order to verify the first equation would use the conclusion in the proof.

## Consequences and strength

1. Retention for every inert term passes to every β-equivalent spelling, by joining to the threshold U. For any finite family of inert terms one may take a common threshold by confluence. More concretely use d = Ω t₁ … tₙ with arbitrary closed tᵢ. Here Ω = (λx.x x)(λx.x x). Every reduct of d has that same spine with corresponding reducts of the tᵢ. Thus one may require all these entries simultaneously, in order, even allowing repeated entries. No single threshold for infinitely many requirements is asserted.
2. There is no recurrent representative. Choose d = Ω e where e is a closed normal tag larger than that representative. This d is rigid. Recurrence would bring the threshold back to a strictly smaller term that cannot contain d. In particular a reading into two different normal answers, constant on all fixed frames, is impossible. This also refutes the proposed proof-search branch in the [independent attacks](../../reviews/commands28/feedback.md) directly.
3. Every representative generates **every exact closed term** as a subterm of some reduct. Use d = Ω U₀ where U₀ is the [AllPoints generator](../../formal/FrontierResearch/AllPoints.lean). Every reduct of U₀ still generates every closed term. Once the spine is present, reduce inside its right child. This step upgrades a guarantee of some reduct of an input to generation of the desired literal term. It need not make that exact, possibly reducible, term permanent.
4. For an exact one-block C the marker k itself has this retention property. The reading can be the identity, since K I ≠ I and therefore C(K,I) ≠ k. More generally if an observation of z does not have the property then that observation agrees on z and all V C(h,x) z. Use the reading w ↦ R(V w z). The theorem only requires a varying image to force retention in the value under review.

[C006](../../research/claims/C006.md) gives universal generation for the solutions in a hypothetical finite counterexample. Here a loss in a specified construction forces retention without invoking that hypothesis. [The ordered-guard question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-8146691288) concerns certain iterates of an arbitrary finite operator and prescriptions along branches. This argument uses neither that assumption nor specific recursion labels. It does not derive that result for arbitrary iterations.

## What remains

A marker can meet the condition, so the condition alone gives no contradiction. The case where the lost value and every observation that detects a change retain every inert term remains open. In particular no cardinality beyond the previously known ones has been obtained.
