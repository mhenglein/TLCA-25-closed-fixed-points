# Finite tests for the general return problem

13 December 2026 · [Issue 86](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/86) · base `d726166ec9ef48ca8252fef555a16a527b99747e`

## Route

Take the exact [C016 laws](../research/claims/C016.md) at n = 1 in [closed untyped λβ](../research/problem.md). The [three-input obstruction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc75d7410bdf6a0aad331234d4da49ebea5ec6ab/notes/paired-return.md) uses the implementation of its first classifier. Test whether a kernel-only argument can use a fixed finite sample for the range law, even with the full return law on the data.

Vary the [recursive return](two-classes.md) in two places. Give each candidate its own normal tag. Prove that a term can belong to the whole auxiliary range for at most one tag, even before fixing the classifier. Extend the list in the other field to include the tests. Use disjointness to recover strict descent just on actual recursive calls. Check the induced label kernel, reversal, the two laws on their stated domains, and every fixed class of the extended operation. Test whether this method can be made uniform over the inputs.

## Result and scope

**Finite tests.** Fix any finite list S of closed inputs, including terms without a head normal form. Fix any ordered pair r of closed terms. There are closed C,U,V such that

1. c(p) has the exact kernel E of C016 at n = 1.
2. On **every** encoded datum Z(p), the two responses are c(p),c(p⁎).
3. On **every** X in S, the two responses are c(r),c(r⁎).
4. R X = T(U X,V X) retracts onto a larger exchange-invariant set. F = L ∘ R has F³ X = F X for every closed X. Exactly two fixed classes are in the data. The total is countably infinite.

The terms can depend on the test list. In particular S can include T(I,I), Ω and any other inputs chosen before C. Take r = (I,e₂). The response to T(I,I) then belongs to a proper two-cycle even though L fixes T(I,I). Thus a proof using only the full data equations, the exact kernel and the range law on a fixed finite list cannot rule out all classifiers.

**Adaptive test.** For the explicit implementations below, after the lists are given one can construct a single B outside the data at which *any* closed map returning the first slot on two specified data fails to give even one label. This excludes every retraction onto these data, including ones unrelated to the displayed return. It allows new entries on the lists and uses a test chosen from the lists.

Neither conclusion settles the general all-input law. The argument for the adaptive test uses properties of reductions in the two explicit classifiers. The independent fixed-point problem [Q001](../research/questions/Q001.md) also stays open.

## 1. A tag visible after any first return

All equalities mean β-conversion. Applications associate left. Use ⟨x,y⟩ = λs.s x y, the Church projections, and eᵢ = λx.x(x(…x)) with i+1 occurrences. I = e₀. For p = (u,v) write p⁎ = (v,u). E collapses the entire diagonal, joins (I,e₁) to its reverse and makes no other identifications beyond equality of the two coordinates. Write c(u,v) = C ⟨u,v⟩.

Use the [slot constructor](../formal/FrontierResearch/Slots.lean) and the [recursive terms](two-classes.md#2-returning-a-pair-of-states)

    L x = λz.z x              W = λu a b z.z (u u b a)       T(a,b) = W W a b
    t† = ⟨π₂ t,π₁ t⟩         V₀(g,t) = T(g t,g t†)
    N(h,g,t) = ⟨h V₀(g,t), h T(g t†,g t)⟩
    Dₕ = λr t.r r (N(h,r r,t))          dₕ = Dₕ Dₕ
    qₕ(t) = N(h,dₕ,t)                    Yₕ(a,b) = V₀(dₕ,⟨a,b⟩).

Here V₀(g,t) is a template, separate from the closed second map V below. The terms are finite. In particular no occurrence of Dₕ is used in its own definition. For t = ⟨a,b⟩ the [head steps and projections](../formal/FrontierResearch/TwoClasses/Return.lean) give

    dₕ t →* dₕ(qₕ(t))           L Yₕ(a,b) = Yₕ(b,a)
    qₕ(t) = ⟨h Yₕ(a,b),h Yₕ(b,a)⟩          qₕ(qₕ(t)) = qₕ(t).

The projections used to turn t twice are justified only on pairs.

**Recovery across different programs.** If dₕ ⟨a,b⟩ = d_g ⟨c,d⟩ then qₕ(⟨a,b⟩) = q_g(⟨c,d⟩). Advance both terms once before taking a common reduct. A reduct of dₕ t is always an application whose final argument reduces from t or from a returned state equal to qₕ(t). This is [Return.last](../formal/FrontierResearch/TwoClasses/Return.lean) by weak head factorization, including a stop at a pending binder. On the advanced term either possibility gives the class qₕ(t) by idempotence. Read the last argument of the common reduct on each side. No injectivity of h or g is required. For the same h, equality of returned states conversely gives equality of the calls by the two head steps. See [Isolation.cross and crossIff](../formal/FrontierResearch/GeneralReturn/Isolation.lean).

Say X **shows i** if there are closed h,a,b,v,w with

    X = Yₕ(a,b),         h Yₕ(a,b) = ⟨v,⟨eᵢ,w⟩⟩.

A term shows at most one i, even when h is allowed to vary. Indeed two descriptions of X give equal first slots by slot recovery, equal returned states by the preceding argument, and equal normal forms eᵢ by projection. The test is computably enumerable, abbreviated c.e., by search over syntax and finite conversion proofs.

Choose i shown by none of the terms X and L X for X in S. All sufficiently large i work. This is a mathematical choice. It makes no assumption that failure to show an index can be recognized. The proof works also for an enumerable S supplied with such an i. For example one may add every T(I,b) to S if neither orientation shows i. In fact neither orientation can show any index. Each recursive slot is unable to reach an abstraction, whereas one of these slots would have to equal I.

## 2. The two lists

Use four tags

    D(p)    = ⟨e₀,⟨u,v⟩⟩       A₀(X)  = ⟨⟨X,I⟩,e₂⟩
    A(h,X)  = ⟨⟨h,X⟩,e₂⟩       B(h,X) = ⟨⟨h,X⟩,e₃⟩.

A₀ belongs to the first list and A,B to the second. No disjointness between A₀ and A is needed. Within each list D is separate from the other tags since a Church pair cannot equal e₀. The distinct final normal forms separate A from B. All indicated arguments can be recovered by projections.

Use the literal [Statman–Barendregt classifier](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=6) with the [kernel proof C021](../research/claims/C021.md) for each list. The first classifier J has just one block

    {D(p) for all p} ∪ {A₀(X), A₀(L X) for X in S}.

Use β-closures throughout. Thus all data have the same first field. For the second classifier J′ take the following blocks.

* Use D on the two exceptional blocks of E. Also use D on the E-classes of r and r⁎. Merge duplicates. Attach A(h,X) to the block of D(r) and B(h,X) to the block of D(r⁎) for all h and X in S.
* For all h,a,b with both h Yₕ(a,b) and h Yₕ(b,a) of the form ⟨v,⟨eᵢ,w⟩⟩ up to conversion, use the two-element block

      {B(h,Yₕ(a,b)), A(h,Yₕ(b,a))}.

The last blocks cannot meet the attachments since an input of either tag shows i. If two such blocks share a tag they share h and the associated Y-value. Application of L recovers the other value, proving that the blocks coincide. The definition uses arbitrary supplied h before constructing the actual recursive program. All requests are c.e. Use a list including only these blocks. In particular the D-tags outside them do not occur as endpoints.

For clarity, the [published enumeration](../sources/README.md#an-involution-on-a-range) uses one chain of successive doublings of a positive index to enumerate a whole block up to conversion. A total array of such enumerations is available here. Use fixed chains for nonempty prescribed blocks and bounded proof codes for the extra blocks, filling unused chains by the diagonal block of the second list. To enumerate attachments one can repeat the starting data tag on an unsuccessful bounded test. Use ordinary λ-representation of a total computation followed by the [closed-tree decoder](../research/approaches/A028.md#2-a-single-pair-of-closed-programs) to enumerate the selected syntax up to conversion. In the Lean parameters take Church one as the initial term, Church successor for s, and λx y z.x y (x y z) for doubling. The literal inputs linked at each step correspond to k and 2k, starting at k = 1. [C021](../research/claims/C021.md) identifies exactly the equivalence generated by these links and β. This proves the stated kernels and the exclusions from both lists. No new enumeration of all remaining singleton inputs is made.

Put K = λm.⟨eᵢ,J′ m⟩. Use the [literal gate and companion](../formal/FrontierResearch/TwoClasses/Gate.lean)

    S₀ = λs x.⟨J A₀(x), K A(s s,x)⟩         H = S₀ S₀
    G  = λx.⟨J A₀(L x), K B(H,x)⟩
    k(p) = ⟨J D(p), K D(p)⟩                 m(p) = ⟨k(p), k(p⁎)⟩.

For clarity H X = ⟨J A₀(X), K A(H,X)⟩. Every H response has the tag i in its second field. We obtain the following four facts.

1. k has exactly the kernel E, by the second list.
2. Every Y_H(a,b) shows i. A₀(Y_H(a,b)) avoids the first list, and H Y_H(a,b) cannot equal any k(p).
3. On Y_H(a,b), G gives H Y_H(b,a) by the guarded second-list link and exchange by L.
4. On every X in S, H X = k(r) and G X = k(r⁎).

## 3. The data count and the extra solutions

Suppress H on d,q,Y. Define closed maps by abstraction

    c(p) = d m(p)                         Z(p) = T(c(p),c(p⁎)) = Y(k(p),k(p⁎))
    U X = d ⟨H X,G X⟩                    V X = d ⟨G X,H X⟩
    R X = T(U X,V X) = Y(H X,G X)         F X = L(R X).

For C on an arbitrary input replace the two components of p by the Church projections. The argument for its kernel concerns its application to a pair. The laws and the fixed-point count concern all closed X, with no restriction to pairs.

**Local descent.** For any two pairs t,s,

    d t = d s    iff    t = s  or  t = q(s)  or  q(t) = s.              (1)

The [earlier proof](two-classes.md#3-the-exact-kernel) requires a comparison property on all T-values. We now need it only on the actual recursive calls. Take a common reduct and compare its last arguments. If either comes from the original state, the last-argument alternatives in §1 give (1). Otherwise the two last arguments reduce from q(t′), q(s′), where d t and d s reach d t′ and d s′ respectively. Here t′ is convertible to a pair. Indeed apply the same last-argument description to the endpoint d t′ of the first path. Thus V₀(d,t′) is a Y-value. Its A₀ tag avoids the first list by §2.

Project the common reduct of the states to a smaller common reduct of the two H calls. At pending applications the final arguments still occur. At exposed pairs project their first fields. The [unlisted-input lemma](../formal/FrontierResearch/TwoClasses/Gate.lean) for J gives a smaller common reduct of the A₀ tags. Project twice and use the [smaller first slot](../formal/FrontierResearch/TwoClasses/Return.lean) of the two T-values. This gives a strictly smaller common reduct of d t′ and d s′, hence of the original calls. Induct on the number of nodes. No cost for joining intermediate conversions has been assumed. The converse is by the head steps. See [Local.lean](../formal/FrontierResearch/GeneralReturn/Local.lean).

For m(p),m(p′) the last two alternatives of (1) are impossible by fact 2. Equality of the two labels is therefore equivalent to p E p′ using fact 1 and reversal invariance. The full data equation follows from fact 3 and the head steps, in both orientations. Fact 4 proves the two responses at each test.

R fixes the entire Y-range by fact 3 and returning once on both slots. That range is closed under L, so F² = R and F³ = F pointwise. Every solution X = F X belongs to the Y-range. For Y(a,b) to be fixed is exactly to have Y(a,b) = Y(b,a). Then the two fields of q(⟨a,b⟩) agree, so (1) and projection force a = b in each case. The converse follows by exchange. Thus **all** solutions are Y(a,a). No unsolvable is omitted, since each solution reaches a wrapper λz.z t by confluence. There is no restriction on a, or on any argument inside a label.

On the data the symmetric classes are exactly the two E-blocks. Outside the data take a = λu v.M for arbitrary closed M. A term with two leading binders cannot be a Church pair, so this a is neither a key nor a first field of a returned state. In (1) with t = ⟨a,a⟩ and s = m(p), equality t = s would identify a with a key and t = q(s) would identify a with a gate response. The possibility q(t) = s contradicts fact 2. With two such outside states the two q alternatives would again make a two-binder term a gate response. Equality of the states reflects equality of M by applying a to I twice. Countability of syntax supplies the upper bound. [Probes.lean](../formal/FrontierResearch/GeneralReturn/Probes.lean) and [Tests.lean](../formal/FrontierResearch/GeneralReturn/Tests.lean) check these implications with explicit list hypotheses.

## 4. An adaptive test for both explicit lists

Here is a separate **ordinary proof**, using [the matched-reduct proof for the earlier list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc75d7410bdf6a0aad331234d4da49ebea5ec6ab/notes/paired-return.md#2-following-a-hidden-input). This part is outside the new Lean checks. The new issue is that a prescribed test may itself occur on the list. Ordinary exclusion from a list need not imply exclusion after matching.

Take any two ordered pairs p₁ = (I,eⱼ), p₂ = (I,eₖ) with j,k > 1 distinct and with D(p₁),D(p₂) absent up to β from the second list. They exist since the extra D entries there concern only r,r⁎. For r = (I,e₂), take j = 3 and k = 4. Write Pₗ = Z(pₗ) for l = 1,2. We use B without arguments for a closed test term, separate from B(h,X). We will obtain a closed B such that, for **every** closed M,

    M B = c(s,t)  and  M Pₗ = c(pₗ)   imply   (s,t) = pₗ coordinatewise.

The test depends on H and the data construction. It does not consult M. In particular no closed M can satisfy the range requirement at B and both prescribed values. A closed retraction of any form would supply such an M by [C016 necessity](../formal/FrontierResearch/Projection.lean).

### Choosing the two hidden arguments

For an as yet unspecified closed program W₀ put

    b = W₀ (λx y.x)            b′ = W₀ (λx y.y)          B = T(b,b′).

For each l use its own relation ≈ₗ. A match on open terms is built by identical variables, corresponding applications and corresponding binders, or by marking two whole [slot shapes](../formal/FrontierResearch/Slots.lean). Write Pₗ = T(f,g). At a mark the original ordered positions of the two shapes must be one of the following rows up to componentwise β, or that same row with the columns exchanged.

    left       right
    (b,b′)     (f,g)
    (b′,b)     (g,f)

Use the original positions even under pending binders. Every position must be literally closed in the local context. A reversal of just one column is forbidden. Define X ≈ₗ Y by existence of matched reducts. This is c.e. even with an arbitrary program in W₀.

Every marked shape is closed. Internal reductions preserve the ordered positions up to β. If a surrounding redex consumes a marked operator, it is a wrapper λz.z t. Expose a wrapper on the other side by finishing the pending binders and unrolling if necessary. The argument is then applied to the inner term on each side. Simultaneous reversal preserves the mark. Matched substitution handles the other contractions, including duplication and erasure. This proves replay in both directions by induction on parallel steps. Confluence followed by replay proves stability under separate β-conversions. Transitivity is not needed. If B = Pₗ, slot recovery gives b = f and b′ = g. Thus in each of the two rows both columns agree componentwise. Finishing the shapes and applying congruence gives X = Y whenever X ≈ₗ Y.

Choose W₀ by the [closed-term totalizer](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=3) and the [program recursion theorem](../sources/README.md#simultaneous-labels-and-retraction). Search fairly for either of the following events.

* For some l and closed a,b₀, A₀(Y_H(a,b₀)) ≈ₗ E₀ for an endpoint E₀ of the first list. Return the code of the Church pair of the two slots of Pₗ.
* W₀ reaches an abstraction. Return the code of Ω.

For precision, totalize the partial computable map taking a program index e to its output on input e, with outputs read as codes of closed terms. Write w(e) for the resulting closed syntax. The search for a given e uses w(e) as W₀. Choose e by Kleene's theorem for the compiler that returns an index ignoring its input and doing that search, with a fixed rule for ties. If the search returns a term, W₀ = w(e) converts to that term. Nothing is assumed about divergence.

The first event cannot win. Its return makes B = Pₗ. The matched inputs then convert, contradicting ordinary exclusion of A₀(Y_H(a,b₀)) from the first list. The second cannot win by confluence with Ω. Consequently neither occurs. In particular W₀ has no abstraction reduct. This step upgrades the ordinary exclusion to exclusion under both chosen matches. The same choice works with any uniform list of such forbidden matched comparisons if the response for each would make its two marked values equal.

Neither b nor b′ converts to a recursive slot d t for t a pair. A first contraction consuming the selector would require W₀ to have reached a binder. Thus every reduction is internal to the two children and retains the original normal selector as the last argument. The last argument in any reduct of d t converts to a Church pair by §1. Neither selector can equal a Church pair, by its two leading binders. In particular B and L B are outside the entire Y-range.

### Reading a matched comparison

Fix l. We spell out the changes to the earlier argument, since the previous formal proof used T(I,I).

* A normal term matches only itself. No whole shape is normal. Two matched reducts of Church pairs give matched component reducts, since under the binder the variable has two arguments. A wrapper would have one. Removing the shared shift preserves the marks, which are closed.
* For two matched slot shapes the positions match in order unless an entire shape is marked, possibly after removing outer wrappers. The [four-row reading](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc75d7410bdf6a0aad331234d4da49ebea5ec6ab/notes/paired-return.md#2-following-a-hidden-input) applies. Proper operator prefixes of the raw and pending rows are not shapes. In the one-pending row the inner shape has a bare variable as a position, so it cannot be a closed mark. A wrapper exchanges both orders. In a comparison of two actual Y-values no whole mark can intervene since one would have to equal B or L B. This also applies to actual reducts of V₀(d,t) with t convertible to a pair.
* For the literal classifier J or J′, matched reducts of the two applications yield matched reducts of the inputs, strictly smaller on the left, provided the left input does not match any listed endpoint up to reduction. Use [the stage and tail induction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/cc75d7410bdf6a0aad331234d4da49ebea5ec6ab/notes/paired-return.md#3-what-the-explicit-classifier-reveals). A head stage never reaches an abstraction, excluding a whole mark. A visible operator ends in an argument headed by the free variable a, which excludes a closed mark. The opened body of a pending operator is a stage, incompatible with the variable head of a wrapper. At a nonempty tail the item cannot reach a binder, unlike the last generator's pending operator. Replay preserves this distinction. These are all the exclusions used to project the selected input through the stage and tail comparisons. At the outer classifier a pending application retains its last argument and an exposed binder encloses a stage, incompatible with a marked wrapper.
* Hence for matched reducts of H X and H Y with X,Y actual slot inputs of recursive calls, read a smaller comparison of X,Y. At an unexposed gate the final argument persists. At the exposed pair use its first field, the classifier comparison for J with the exclusion just proved, and two projections of A₀. Here and below the left input may be any term convertible to a Y-value. In a comparison of an exposed H X with k(p), the same first-field argument would match A₀(X) to D(p). This is impossible by the first components, a Church pair and I.

Suppose d m(pₗ) ≈ₗ d m(s,t). Compare the last arguments at matched reducts. The whole calls cannot be marked because they cannot reach an abstraction. If both states are original, this gives m(pₗ) ≈ₗ m(s,t). A mixed comparison is impossible by the last bullet and symmetry. If both are returned states, project the first fields and apply the gate comparison and slot reading. As in §3, the arguments of the preceding calls are convertible to pairs. We obtain matched reducts of those calls, still reachable from the original ones, with strictly smaller left size. Induction proves the original-state conclusion in every case.

Project the two rows to their keys and then to K on D. Expose the pair containing eᵢ and J′ and project to J′. The left input D(pₗ) is normal and unlisted, hence cannot match any listed endpoint. Apply the classifier comparison to J′. Since D(pₗ) is normal, D(s,t) converts to it. Projection yields precisely (s,t) = pₗ.

Finally M Pₗ ≈ₗ M B by marking the input once. Convert the outputs using the two proposed equations to get the preceding comparison. The two choices of l would force distinct normal forms for the same t. This proves the adaptive test.

## 5. Why the tag choice cannot be replaced by a computable schedule

There is a separate restriction on **any** effectively enumerated family of candidates with known failures. For each triple C,U,V write Good(X) for the first law at X alone. This is uniformly c.e. and invariant under β. Suppose a program lists triples, each accompanied by a closed X at which its own Good fails. Then there is a single closed input on which **all** listed triples fail.

Indeed use the same totalizer and recursion theorem to choose a term A. Its program searches the enumeration and the positive certificates until some listed triple passes at A. It then returns the failure input attached to that triple. A successful search contradicts β-invariance of Good, since A then converts to that same failure input. Thus no search succeeds. If desired, add the competing search for an abstraction reduct of A with return Ω. Then A cannot reach an abstraction either. This construction gives a single zero term even for an infinite effective list.

For the candidates in §3 a failure input is computable from the construction, namely Y(λu v.I,λu v.I). Thus no algorithm always choosing a successful instance of this construction for one supplied closed input can exist. Otherwise enumerate its choices on all raw closed terms, with these failure inputs. The family would cover every closed term. This explains why a finite forbidden set of indices in §1 suffices for existence but does not supply an effective choice. It also rules out replacing that choice by any effective sequence of valid instances eventually successful on each input.

## 6. A necessary condition for arbitrary classifiers

The waiting argument gives a weaker statement without either explicit list. Take **any** C realizing E. Supply a uniform sequence of c.e. predicates Qᵢ on raw pairs together with computable pairs pᵢ such that

    Qᵢ(q) implies q is not E-related to pᵢ.

No saturation assumption is needed. There is a single B = T(b,b′) **outside** the data, both slots without abstraction reducts, with this property for every closed M returning the first label on all data.

    If M B = c(q), then no Qᵢ(q) holds.

Use the program for W₀ in §4 with the same b,b′ and the competing abstraction test. Replace the other search by two searches.

* If B = Z(p) for some p, return the Church pair of c(I,I) and c(I,e₁).
* If some i,M,q satisfy Qᵢ(q), M Z(pᵢ) = c(pᵢ) and M B = c(q), return the pair of slots of Z(pᵢ).

The first return would give B a pair of slots that cannot occur in the data. Equality of the first label to c(I,I) forces the diagonal, hence the same label in the second slot. The two chosen labels differ by E. The second return makes B = Z(pᵢ), contradicting the supplied exclusion. The abstraction test cannot win either, so the three searches never succeed. The result follows, including the stated quantifier over all M.

For example take the predicates that either specified coordinate reaches a binder, that the two coordinates convert, and that the pair belongs to the selected transposition. Use (Ω,I), (I,Ω) for the corresponding binder tests and (I,e₂) for the other two. These witnesses all have singleton E-classes. Thus any simultaneous return must send this particular input to a proper two-cycle represented by **two inequivalent terms without abstraction reducts**. This conclusion concerns the raw pair indexing the answers. It makes no assertion that the two labels themselves lack head normal forms.

The test also allows further c.e. exclusions with supplied witnesses. It cannot simply exclude every possible pair. Given such a proposed cover, a self-referential Church pair can search for a Qᵢ containing its two projections and then return the Church pair of pᵢ, a contradiction. This explains the difference between the general necessary condition and the actual impossibility in §4.

## 7. Verification and gap

The notation has the following correspondence with the checked terms. `Slots.enc` is T and `BohmSeed.tag` on closed terms is definitionally `witness`, namely eᵢ. [Return](../formal/FrontierResearch/TwoClasses/Return.lean) supplies `call`, `step` and `showPair` for d, q and Y. [Gate](../formal/FrontierResearch/TwoClasses/Gate.lean) supplies `gate` and `companion` for H and G, and `candidate` for F. [Probes](../formal/FrontierResearch/GeneralReturn/Probes.lean) defines `code`, `leftMap` and `rightMap` for C,U,V. Its `applyCode`, `outCode` and `combine` connect the labels, Z and the assembled R to those recursive terms. `Tests.localOff` derives the local list exclusion from the tag and first-list hypotheses.

[Five scoped Lean modules](../formal/FrontierResearch/GeneralReturn/) at [ea95a96](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/ea95a9684e89c4eb4deff6b859b5382c8b9e309a) passed a clean one-worker build and individual kernel replay with Lean 4.33.1. Of 50 checked theorem statements, two use no axioms, 36 use `propext` and `Quot.sound`, and 12 also use `Classical.choice`. The scoped declarations are outside the base revision's shared audit.

* `Isolation.cross` and `Tests.findTag` need no partition premises.
* `Tests.combined` and `Tests.noncommuting` use `Safe`, `First` and `Second`. These state the forbidden observations and the list behavior in §§1–2. The enumeration establishing those list hypotheses is ordinary mathematics. The statement for an arbitrary enumerable S with a suitable i is also outside Lean.
* `Probes.fullCount` gives the all-input characterization and infinitude under the local exclusion and exchange links. [C001](../research/claims/C001.md) supplies countability.
* [Anchors](../formal/FrontierResearch/GeneralReturn/Anchors.lean) checks retention of both selectors, including the concrete example W₀ = Ω, the simultaneous reversal when W₀ converts to a pair, and the incompatible pair in §6. Sections 4–6 remain ordinary arguments. In particular, the new matching relation, its classifier comparison and the program construction are outside Lean. No bounded search supplies a mathematical conclusion.

To repeat the scoped checks from `formal/` use

```sh
set -e
export LEAN_NUM_THREADS=1
lake env lean --version
lake build +FrontierResearch.GeneralReturn.Anchors
for unit in Isolation Local Probes Tests Anchors
do
  mod="FrontierResearch.GeneralReturn.$unit"
  lake env leanchecker "$mod"
  {
    printf 'import %s\n' "$mod"
    awk -v m="$mod" '/^theorem / {print "#check " m "." $2; print "#print axioms " m "." $2}' "FrontierResearch/GeneralReturn/$unit.lean"
  } | lake env lean --stdin
done
```

The [issue record](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/86) gives the checked revision and repository checks. The remaining question is whether a different realization of E admits both laws. Specifically, can the same two hidden slots force incompatible preimages without the stage comparison available for the lists in §4?
