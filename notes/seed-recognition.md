# Recognizing infinitely many isolated orbits on the periodic promise

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814031343) · [Terminal choice](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814284167) · [Early openings](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7814466047) · [Review and checks](../reviews/seed-recognition.md)

**Yes to the [recognition question](return-components.md#5-can-this-distinguish-one-fixed-class).** Use the closed rate-schedule injection F. For every positive least period m choose a computable sequence of the isolated unlisted cycles constructed there, disjoint from one another. One partial computable procedure, total on **all periodic inputs**, gives the index and phase on these cycles and a single other answer off them. Its answer is invariant under pure β. Neither the term nor the proof of periodicity need have any special form. The other answer still includes a closed injection of all closed classes into fixed classes.

This also gives a test for any individual unlisted return of the indicated form, assuming its least period as specified. In particular it recognizes single fixed classes among arbitrary fixed points. No uniform procedure for proving that a requested return is unlisted is claimed. The end of §6 explains why installing the recognition test in the operator itself needs a further argument. [TLCA 25](../research/problem.md) remains open.

The proofs are ordinary arguments on finite untyped terms, including divergent ones. For the simpler layer B[x] = λs.s x and one-step seed (λd s.s (d d))(λd s.s (d d)), the [cell decision proof](splitting-heads.md#2-displays) already applies by dropping the unused letter and using width one. We use its two labellings for a different terminal with an additional argument and premature openings. The proof also uses the [stage comparison](closed-images.md#4-what-can-be-damaged-outside-a-packet) and [interval lemma](gate-intervals.md#1-noncrossing-without-a-normal-form). No separation theorem for the coupled two-list construction is assumed.

## 1. The promise and the finite list at one input

Use the [two schedules](moving-phase.md#1-two-schedules). The literal F[x] is a list label with original packet ⟨0,x⟩ under a wrapper a ⟨0,x⟩. It is an abstraction, with an unsolvable body at its local name a. F is injective. Its finite named set consists of p and the marked positions, on which F acts bijectively. All prints with tag 0 carry a named second field. Call the complement unlisted. The test for one cycle uses just these properties with the literal normal generators.

Fix m,h ≥ 1. Use [the controller](return-components.md#1-a-return-that-reads-every-part-of-its-code) with Q the tested normal code for λx.Fᵐ[x]. In its notation

    T = λd q.q J I I I (q J S K I (d I d q)),
    D = λb.b … b T                 (h copies of b, left associated),
    X = D I D Q →* P = T D Q →* Fᵐ[P].

The terminal will be P. It has just one redex, T D. After that first contraction the recursive subexpression D I D q is already present under the binder q. These steps explain why tracing only the eventual supply of Q can miss earlier work.

Assume X unlisted with least period m. The [rate schedule proof](return-components.md#4-actual-unlisted-cycles-at-every-period) supplies such examples for all sufficiently large h, computably in m. For each m choose successive delays above both the sufficient threshold and the recorded upper costs of earlier literal returns. This gives a computable disjoint family.

On input Y obtain s > 0 and a comparison Y = Fˢ[Y] with c parallel rounds on the Y side. Searching for it terminates on the promise. If Y is on this cycle then m divides s. Also

    s h ≤ m c,                   in particular h ≤ c.

Indeed for each positive n the directed price from X to F^{nms}[X] is at least ns h by the unlisted projection. The same comparison at Y costs at most nm c by iteration. Move Y to X by applying a suitable power of F, then use two fixed conversions at the ends of the comparison. This adds only a constant independent of n. The inequalities follow by letting n increase. Hence only finitely many chosen indices have to be tested, stopping the enumeration for each divisor when h exceeds c. For an individual cycle we can skip this pruning.


## 2. Following a return forward

A display from W at depth d goes through d finished list forests, each time choosing a wrapper with a tag-0 pair and continuing in its second field. At the end require reduction to **literal P**. All steps are forward. Keep enclosing names free. Prints may be decoded to pairs, and independently completed parts may be left in place. Equivalently reduce to a single nested expression showing all these choices. A wrapper edge below means the right edge from the application with head a to its packet.

Let W represent a closed periodic class, allowing extra free names in the spelling. By injectivity it has a unique periodic predecessor. Compare any finished form with a literal F layer at that predecessor. In a completed join every old wrapper is preserved, once, and new slots come from prints. Thus every chosen tag-0 second field represents either the predecessor or a named value. In the unlisted case **exactly one tag-0** slot in any finished form has an unlisted second field, up to decoding. Indeed the count of such slots is invariant under completed blocks and is one on the literal side. This argument uses the [finished forest calculation](moving-phase.md#aligning-one-layer-without-changing-the-endpoint) with arbitrary payloads. A named form need not contain a tag-0 slot at all.

Read a display backwards from the unlisted P. All chosen fields must be the unlisted predecessors and W = Fᵈ[X]. In particular two displays of the same term continued to a common finished version agree on all their common levels. Conversely W = Fʲ[X] gives a display. Join W to Fʲ[P] and use cofinal waves on the latter as in [the price proof](return-components.md#3-the-cost-of-reaching-that-expression). Here a wave at P can complete T D Q to Fᵐ[P], since T D was the only redex. Expand and develop the existing forests independently. Each wave extends full parallel development, so sufficiently many waves reach a reduct of the given join. The depths can be taken arbitrarily large.

Write d(U) for minimum display depth when it exists. For any b ≥ 0, **every** display of a reduct of Fᵇ[U] has depth at least b + d(U) if U represents a point of this orbit. Prepend the reduction and follow the b original packets. No layer can stop at P, an application, before these abstractions are passed. No printed packet can replace the unique unlisted old slot. The last old field is a reduct of U.

## 3. Finding an original edge within a bounded search

From the comparison at s obtain ordinary paths

    Y →* U,                   Y →* s finished levels ending at U.

Finish on the literal Fˢ[Y] side and follow the s original packets. Thus U is a closed reduct of Y. Take a multiple b of s strictly greater than m and find

    U →* Z ←* Fᵇ[U].

Use [ordered histories and the original operand lemma](splitting-heads.md#4-computing-the-depth-bound). Give nodes separate preorder numbers. On contracting application word a with binder word e, prefix the result by a R[e] and each substituted copy by v A[e] for the variable word v, doing insertion first. Count all symbols including inside brackets. Let H be at least one and at least the largest size of any contracted binder word in the supplied path U →* Z.

Suppose U is on the orbit. Project that path across a minimum display of depth d = d(U) by residual squares. Every binder word contracted in the projection occurs on the supplied path, since residuals keep their binder words. The old chain stays intact, with exterior completions available. **Two contractions are compulsory in the terminal.**

1. T D must fire. Otherwise Z has a display at depth d.
2. In the resulting body some D I of the recursive D I D must fire, possibly before the supply of Q. Otherwise replace that whole D I D at its creation by a fresh variable v. Replay the projection. No copy can supply a binder or change internally without the indicated contraction. Join openly with the direct computation to Fᵐ[v Q] inside the terminal. Its m original wrappers persist with v Q unchanged, independently of any other slots. Restore D I D and do its serial steps there to get P. This gives a display from Z of depth d+m, also impossible by §2.

Thus the two displayed binder words of T and D have size at most H. The second occurs inside the binder word at D I because the first d occurrence in the body of T received that copy of D, with its existing word retained.

For precision, the original operand argument now gives U →* V in **at most 2H individual steps** with a display of the same depth d from V, whose right edge into D at T D traces back intact to V. Only these two binder roots are used. At each renumbering take an innermost bracket in either word on a singleton different as a word from the first binder word, if possible. Contract that original redex and project across the display. This cannot fire T D, and the two binder words are retained before renumbering. The total bracket count drops on renumbering, since the removed binder number in those words can now come only via a substituted history with a bracket. If the step is impossible, the first binder word is a singleton c and the right binder is clean, with no innermost bracket on another number. The immediate operand argument of the cited proof applies to this surviving application, including beneath the extra application to Q. It gives a singleton right binder and its old incoming edge. No literal D in V is required.

## 4. Projecting the same operand on both arms

Use fresh **additive** labels from Y as in [noncrossing](gate-intervals.md#1-noncrossing-without-a-normal-form). Initial node weights are zero. Add the variable weight to a substituted root and the application and binder weights plus one to the result root. Append the same path through U and V and the same display from V on the two arms of §3. Join the displays of lengths d and d+s with identical final weights. Extend to a common finished display of depth d+km ≥ d+s using cofinal waves on the shorter display. This last extension is taken on the common term, retaining equality of weights. By §2 both old chains are still selected.

### Opening under a binder

We need to know **which** binder of each earlier terminal supplies the right binder of the final T D. Use temporary marks separately on each continuation from a displayed terminal. Mark the closed T D in P. At its contraction pass the mark to D I D immediately under λq. Advance it through the h+1 compulsory steps back to T D.

Formally the marks are constants for the closed applications on this finite circuit. They have rules

    [T D] → λq.q J I I I (q J S K I ([D I D] q)),
    [D I D] → … → [T D].

Every unmarked reduction from the displayed term lifts. A marked application has just one internal redex and cannot supply an exterior binder until the rule exposing λq. All exterior substitutions respect the closed constants. Marked parallel development still has the triangle property. At a constant take its indicated successor as the full development, so both staying and stepping lead there in at most one round. The other cases are the ordinary structural proof, since the rules have closed right sides and commute with substitution. The canonical waves of §2 with the marks also extend full development, taking the marked terminal around once per block.

At any later finished display continuing down the old chain to literal P, its T D must be marked. Indeed no other marked application fits anywhere in P, which has only the one redex and is itself none of the closed circuit applications. If the terminal were unmarked, continue in the marked system to sufficiently deep canonical waves from the starting display. These can be reached by the triangle applied to the finite lifted path. They carry the mark at their terminal. Yet by unlisted uniqueness their deeper selected route passes inside that unmarked closed P. Its enclosing old packet, if present, cannot import marks into it and reduction inside cannot create the first mark. This contradiction also covers a terminal at the root.

Consequently inverse path projection from the right binder of the final T D goes back to the right binder of the earlier T D. At a marked opening the selected D comes from the **second** d. The intervening serial steps are in its operator. Outside steps move or copy a whole closed marked application, so inversion follows the selected copy. This works even through several openings before Q is installed.

### Reading the bound

Choose the path to this final D binder. Assign interval width one to the first d+s selected wrapper edges and zero elsewhere. Project backwards by the noncrossing lemma. On the longer arm all units are already on the old wrapper edges at its display. On the shorter arm d such units are on old edges and the remaining s are inside P. On its path to the D binder there is just one right edge, the one into D. Thus that edge carries s on the shorter arm and zero on the longer.

By §3 this last edge survives back to V, keeping its width. Above it the same path with the same widths summing to d is obtained in V on both arms, since the display from V is identical. On the longer arm there are s more units outside V. Each interval above that edge therefore occurs also translated by s. Width greater than s would cross its translate. If r(W) is the maximum number of right application edges in a syntax path, this proves

    d ≤ s r(V) ≤ s max { r(W) | U →≤2H W } = M.

The maximum is finite and computable by individual reductions. Merely recognizing P at both ends without tracing the D edge would allow the extra widths to be absorbed in the last interval.

## 5. Deciding a bounded display

At each input W we know only that it represents a periodic class. This includes open spellings with names kept free in the conversion. First decide whether W →* P.

**Root test.** Run to the first abstraction, which exists by periodicity. At every weak head stop with **exactly two** arguments (λd.C) N A before the next contraction, test whether the three pieces λd.C, N, A reduce respectively to T, D, Q. This suffices by [exact weak head factorization](../research/claims/C019.md). Any reduction to P factors at such a stop with the remaining work inside the three pieces.

For these finite normal targets inspect weak heads recursively. At an abstraction continue under it with its name free. At a variable compare head and arity and inspect the arguments in parallel. Any finite mismatch rejects this stop. Full agreement gives the reductions. If neither occurred, the finite targets would leave a nonempty set of disjoint stalled subcomputations, with every ancestor already checked. Thus the stop reduces to P with those sites filled by terms having no weak head form. Such a term still has none after substitution, since its head run never consults an external variable. By [four activations](return-components.md#1-a-return-that-reads-every-part-of-its-code) and [cancellation](return-components.md#2-exact-depth-at-the-starting-expression) this is impossible. The active T and data D of P are exactly the stop after the serial prefix of X. Each stalled term blocks when demanded, just as a zero mask does. Close any ambient names first. At most three successful blocks would put W outside the image of F^{3m+1}, whereas every periodic class lies in every iterated image. Hence each test terminates.

**Descent on failure.** For a positive remaining budget obtain a finished level with a specified tag-0 slot representing the predecessor. Find the reductions and conversions by enumeration using the literal comparison to F at the predecessor, itself obtainable by iterating a given return. Select an *early* spelling of that second field as follows. We give details of the adaptation of [§30](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#30-deciding-the-height-test-at-a-specified-depth) and [forward transfer](labelled-cut.md#2-direction-of-the-cut-comparison) since an arbitrary late spelling could miss the terminal.

* Expose the list binder. At a stage factor to a weak head stop K N Y′ with K reducing to the prescribed stage prefix through its index, N to the front wrapper and Y′ to the tail. For the front use the first head a Z of N. In Z expose the pair binder and rigid pair head with two operands, returning the second operand. These steps leave it convertible to the specified field, with the rest independently completable including the tag.
* For a selection in the tail continue on Y′. At a nonempty tail factor to A B with A reducing to its first stage and B to the remaining tail. Continue on the indicated side. The operator cannot reach a binder. These descents are finite in the supplied template.

When W is on the target orbit, every competing positive display continues at a **reduct** of this early field. To see this, move the prescribed weak head steps first on the competing reduction. Delayed steps are internal and replay by substitution. For a surviving head step in a finished stage or tail complete its block, retaining all old wrappers. At the binder and rigid heads use exact factorization. At a tail stop the permanent application splits the reductions and the side is forced by the unique unlisted packet.

At a stage stop mark the entire selected operand N or Y′ before evaluating K. Neither can supply a binder. Project the direct and competing completions to a common finished stage retaining this mark. On the direct side the old unlisted wrapper is enclosed by the mark. It is the same wrapper as on the competing side. In the competing finished stage this wrapper must already have been so enclosed. Indeed a marked N outside payloads can only be a wrapper, since it has head a with one argument and cannot have normal form. A selected marked Y′ reaches a nonempty tail, hence can only be a tail outside payloads. A stage cannot equal a nonempty tail, since a completed stage has an operator reaching a binder and the tail does not. Neither operand can occur in the normal generators or indices. A copy in a payload stays inside, a different wrapper travels separately and a marked tail cannot acquire an old wrapper from outside. This proves the enclosure even for K duplicating its operands. Restrict to that whole copy, then factor at the next tail stop or at a Z and the pair heads. The second field in the competing display is therefore reached forward from the early operand. Prepending independent completions gives the converse.

Now recurse from the early spelling with budget decreased by one. At budget zero use only the root test. On the target orbit this decides the bounded display by the transfer just proved. On every other periodic class success would still give a genuine display, excluded by §2. No decision of namedness is used. Apply this test to U with budget M. By §§2–4 success is equivalent to membership of the original input Y in the orbit. A successful depth gives the phase modulo m. Together with §1 this proves the asserted single procedure.

## 6. What a negative answer can release

For the fixed rate schedule, the syntax of periodic points outside our chosen family is computably enumerable. For example apply the test to every written return proof. This even works with the delay chosen **after** the operator has been built. The [isolation bound](return-components.md#2-exact-depth-at-the-starting-expression) concerns closed programs whose values themselves always have arbitrarily deep preimages.

Suppose we want just two fixed classes. Protect one m = 1 terminal and release every fixed input with a negative test to p. For this changed list, **if** the terminal stays unlisted, the individual test would suffice for exhaustiveness. Indeed every fixed spelling outside the selected orbit supplies a negative computation, and a link F[Y] = p gives Y = p by fixedness. One can use a computably enumerable instruction requiring all the finite data for the negative computation. The difficulty is separation. If P = p then another printed slot could itself carry P, so the two displayed chains need not agree in §4. Uniqueness of an unlisted slot cannot be used in justifying that instruction.

In [the earlier bounded release argument](gate-intervals.md#6-an-instruction-usable-before-separation) a margin below the least depth of a printed display pays for aligning the two routes along each block when price does not exceed length. [First disagreement](first-disagreement.md) and [long history cycles](history-cycles.md) show why bounding just the opening count from source size or shortest depth is hazardous. Those examples use different printers. They do not decide the question for this controller.

The next test is whether **the conversions of the auxiliary slots to p** prevent a shortest terminal from entering a different slot after an arbitrarily long sequence of premature openings. Such conversions are available as finite proof data for the negative instruction. They are missing in the strongest noncomputability control in the history examples. An effective bound may depend on the conversions but must be available before choosing the padding of that very release.
