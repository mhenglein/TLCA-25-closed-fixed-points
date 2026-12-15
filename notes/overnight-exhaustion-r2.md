# Finite exhaustion and simultaneous equations

15 December 2026 · [#152](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7721727221) · draft on base `0bce7ac0a34582fe79228dca6294636984e4a061`

**Continuation on the classifier.** [Section 9](#9-the-full-promise-continued) characterizes the bit by computable updates under two-class exhaustion. [Section 14](#14-a-collision-after-observation-including-on-unpromised-inputs) treats even raw outputs of closed label maps. [Section 15](#15-two-positive-searches-can-force-an-entire-missing-family) gives an explicit failure of separation and a weaker sufficient test for infinitely many actual solutions. The control has infinite count. The two-class question is open.

## Route

Use [closed untyped λβ](../research/problem.md) throughout. Write S(F) for the set of closed fixed classes. Let A,B be different members and first suppose they exhaust S(F). Under that hypothesis call Θ F the answer A, with Θ = (λu f.f (u u f))(λu f.f (u u f)). Target a third genuine class, including when all observation and timing tests agree.

1. Try to change the answer at one independently assignable argument, using [the column test, §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/70be610401cdec2f1e486e0b12462e61ed624e7e/notes/overnight-transport.md#4-one-closed-operator-and-a-weaker-local-test). Check actual fixedness on mixed inputs.
2. Use exhaustion on the whole family of solutions to simultaneous equations. Vary an auxiliary equation while holding the equation of interest fixed. Try to connect two outputs through a chain of such variations. Check the argument when recursive calls can occur below operators exposing binders, outside the test of [paired feedback](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/paired-feedback.md).
3. Test the first missing implication on an infinite control. Distinguish an equation on all closed arguments from equality of closed terms. Only the latter permits arbitrary substitution as a parameter.

## Result and failure of the first attempt

A cycle of least period greater than two on tuples of the two answers forces infinitely many actual solutions if the round works on independently supplied equations and one answer is a choice. Two local comparisons suffice (§§2–4). The A108 operator prevents such cycles on every pair containing the choice value, even though it passes the viewing, timing, generation and observer tests (§§5–7). It has infinitely many other answers. I cannot force the needed comparisons from exhaustion, so [Q001](../research/questions/Q001.md) and the two-class case stay open.

The [two axes](../research/claims/C012.md) from a collision restore either fixed answer when a single group is changed. Their proof gives no fixedness certificate for two simultaneous changes. There is a barrier to justifying that inference from a finite count. The [fixed input test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/fixed-input-tests.md) gives a lift preserving fixed classes bijectively. On the indicated phase clocks, sufficiently deep replacements changing two selected groups from their common answer to the same different fixed answer miss even a finite image of the lift. Its injectivity prevents later settling. This is a conditional obstruction if applied to a hypothetical finite example.

I therefore test simultaneous equations at the level of **actual fixed tuples**. This does not require locating a surviving call, comparing timings, or distinguishing any finite views. In particular the argument covers the case where all such tests agree. It does require the variations of the equations specified below.

## 1. An update on independently supplied equations

Let n ≥ 1. A closed rule P for output i (1 ≤ i ≤ n) must satisfy

    P(g₁,…,gₙ,x₁,…,xₙ) ∈ S(gᵢ)     whenever gⱼ xⱼ = xⱼ for every j.    (1)

All inputs are closed and may diverge. Equality is β-conversion. Use arbitrary closed representatives throughout. In particular P can use xᵢ and gᵢ together. It can ignore the other entries or inspect the whole tuple. A round uses one such rule per coordinate. At the diagonal g₁ = … = gₙ = F it acts on S(F)ⁿ.

For example use ordinary Church tuples with projections πⱼ. Put

    G z = ⟨g₁(π₁ z), …, gₙ(πₙ z)⟩.

The fixed classes of G are exactly the tuples of solutions. Every fixed z is the displayed tuple up to β since z = G z. Any closed L with L(g,x) fixed by g whenever g x = x gives a round by applying L to G and the input tuple, then projecting. This includes D D G z for D = λd h y.h (d d h (h y)). Unfolding gives G (D D G (G z)). Here one bound operator supplies both calls. No separation of those occurrences inside D is required. Compare [the single equation in the stream draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/stream-labels.md#4-when-the-same-binder-supplies-both-operators).

Call Y a choice if Y g ∈ S(g) for every closed g. No equation at an open variable is required. Write U for all values Y F. Start with any one known choice A, for example Θ F. The other named solutions need not be choices. With a finite exhaustive list, a search in parallel for β-conversions classifies any promised solution. Without a promise it may diverge. This is an external calculation on syntax. It gives no closed term reading a class label.

## 2. A conflict gives infinitely many solutions

Use any finite table of diagonal evaluations of rules (1), with any arities. Vertices are the fixed classes appearing, together with A. For every evaluation draw one arrow

    input at its own coordinate i  →  output.

Call a vertex reached if accessible by directed arrows from A. More known choice values can be marked initially. No action is needed at an unseen vertex.

**Test.** Find two evaluations of the *same* rule for i, with the same input at i and different answers a,b. At each other position where the inputs differ, require both entries reached. Then S(F) is countably infinite. This conclusion needs no finite hypothesis. It includes the case of an unreached common input at i.

**Passing along arrows.** A reached vertex comes with a choice. Given one for the input at i, vary only gᵢ = g and supply Y g there. Freeze all other pairs at the given (F,xⱼ). By (1) the output as a function of g is a choice with the required value at F. Proceed along a finite path.

**Changing several sources at once.** Keep i and all unaltered positions fixed. At each differing position j let Yⱼ and Zⱼ be the two choices obtained above. There is a chain of just three closed families hₛ(t) of actual F-solutions joining a to b.

1. Supply (t,Yⱼ t) in the differing positions, from t = F to t = I, where I = λu.u.
2. Supply (I,πⱼ t) there, using a tuple indexed by the differing positions. Take t from the tuple of the Yⱼ I to that of the Zⱼ I.
3. Supply (t,Zⱼ t) there, from t = I to t = F.

Use the identity projection for a single position. Each family works for *every* closed t by (1), even when t in step 2 is not a tuple. Adjacent endpoints agree by β. No test decides if an input is F or I. This uses the variation through I of [the stream draft, §1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/stream-labels.md#1-a-test-using-all-the-promised-inputs). The arrow calculation allows the output to depend on its own promised solution, absent from the independent-target hypothesis there.

At least one family varies. In particular a finite list cannot exhaust S(F). Section 3 obtains independent witnesses without needing to identify the varying segment in advance. In this proof one can weaken (1) to just the slices used for arrow propagation and these three paths, with a proof for every closed parameter in each slice.

## 3. Returning through independent columns

Here is the precise separation needed. Let a ≠ b be the conflict outputs. Before choosing any families, use [the waiting construction, §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/70be610401cdec2f1e486e0b12462e61ed624e7e/notes/overnight-transport.md#4-one-closed-operator-and-a-weaker-local-test) for just a,b. Obtain a closed w without an abstraction reduct such that, for each closed t, adding w = t to β in the least closed applicative congruence never identifies a,b. Briefly, by [A019](../research/approaches/A019.md#a-general-waiting-argument) wait on w's own syntax for such a finite derivation for any t and return t, or for an abstraction reduct and return Ω. Either event contradicts the corresponding search by β-conversion or confluence. One deterministic schedule suffices.

Take distinct selectors eₛᵢ for positive integer pairs (s,i) by numbering slots in a nested Church tuple. Write zₛᵢ = w eₛᵢ. Any **finite** selection of these cells can be assigned arbitrary closed values simultaneously by w = λe.e T, with T the appropriate finite tuple, padded with I. Use these equations only for separation.

**Chain lemma.** Take any finite chain of closed families h₁,…,hᵣ into S(F), with left and right parameters uₛ,vₛ. Suppose

    h₁(u₁) = a,    hₛ(vₛ) = hₛ₊₁(uₛ₊₁) for s < r,    hᵣ(vᵣ) = b.

Then for at least one s the sequence hₛ(zₛᵢ), i ≥ 1, consists of pairwise different F-fixed classes. Otherwise choose one collision at distinct indices iₛ,jₛ for each s. In a single assignment put uₛ at zₛᵢₛ and vₛ at zₛⱼₛ for all s. The collisions identify the two ends of every segment, hence a,b. This is forbidden. All fixedness proofs were already in β. Finite syntax gives the upper bound on the count.

Thus the first k+1 columns of the table of r families already contain more than k answers. At k = 2 the first nine outputs for the three paths contain a third class. One segment supplies a computable infinite sequence existentially. We need no test deciding which segment, or which of the nine solutions is new. The proof changes the earlier test of two implications at a *single* cell with premises z = a and z = b. Here the parameters may differ from the answers, and only the simultaneous assignment across the chain is used. I do not infer those individual implications.

## 4. Consequences of actual exhaustion

**Exactly two.** Name A by a choice and B as the other class. Consider all rules at once. Either

* every occurrence of A at the rule's own input forces output A, even with arbitrary other fixed inputs, or
* every rule depends only on its own input on the entire diagonal table.

Indeed if any rule has an arrow A → B then B is reached. Any failure of the second alternative gives the conflict of §2. One may combine the arrow and the conflict from different rules and arities. Conversely if there is no such arrow, exhaustion is what forces output A. With a third class this last inference would fail.

For any fixed n-coordinate round T, the first alternative lets a B change to A only once per coordinate, so Tⁿ⁺¹ = Tⁿ. In the second, each unary map on two elements is constant, identity or the interchange, so T³ = T. In particular Tⁿ⁺² = Tⁿ in either case. The same restrictions hold for a repeated finite schedule by composition. A product rule may depend on all the inputs in its syntax.

**A positive test without exhaustion.** Even with unknown count, a cycle of least length greater than two entirely inside {A,B}ⁿ gives infinitely many F-solutions. A changing coordinate has an A → B edge somewhere on the cycle. If no coordinate ever gave distinct next values at equal local inputs, the cycle would be generated by unary maps on two symbols and have period at most two. Thus the finite trace itself supplies both tests in §2. Only A needs to be a known choice. A and B need not be distinguished by a closed observation.

**Any finite count.** At finite S(F) the whole U is preserved at each coordinate whose local input belongs to U, by the arrow proof. For each prescribed pattern of positions outside U and fixed values there, every rule ignores all *other* positions in U except its own. Otherwise §2 applies, using the finitely many relevant choices as seeds. In particular a cyclic trace in which each changing coordinate visits U must consist of independent unary cycles there. An entry can never leave U along the trace. The unchanged positions can be frozen. The period divides the least common multiple of 1 through |U|. More locally the length at each changing coordinate is exactly the number of different values it visits, and the tuple period is the least common multiple of those lengths. A violation forces the same infinite conclusion with no knowledge of |U| if each changing coordinate visits a known choice. An unchanged coordinate outside U need never visit a choice.

**If changing the auxiliary solution matters.** In the two-class case, suppose any diagonal rule actually depends on another coordinate. By changing these other coordinates one by one, choose one such change. Freeze everything except that pair (g,x). The resulting closed D(g,x) is F-fixed whenever g x = x. The unary action D(F,−) is nonconstant on {A,B}, so it is a permutation. Put

    E(g,x) = D(F,D(g,x)).

Then E(g,x) ∈ S(F) whenever g x = x, and E(F,x) = x on S(F). For every choice Y and every g, E(g,Y g) = A. Indeed this is a total family into the finite set, hence constant by the chain lemma applied to any two unequal outputs. At I the outputs for all choices agree by applying the same argument to E(I,t) for arbitrary t. Use the choice for A at F to identify the answer.

Consequently such dependence requires a **closed return on the full promise of operator and solution pairs**, missing B on every choice at every operator. In particular U = {A}. External classification by conversion to the two representatives after E would now separate (F,B) from *every* such choice pair. Exhaustion alone only gave a classification for F itself. This implication does not construct the return from that original classification.

## 5. Attempts to force the test and controls

**Changing the wiring.** Rotating a triple is legal whenever the three equations are all F. For (B,A,A) this gives the desired three-cycle. It fails (1). For example set the target to the constant I map and the source to I with solution K = λx y.x. The proposed output K is not fixed by the constant I map. Even with target F held fixed, for any finite S(F) select u outside it and use the source (I,u). The proposed output u is not fixed. This fails exactly on the middle path in §2. A round using its own input unchanged passes (1) but creates no conflict.

**A genuine positive control.** Let Ω = (λx.x x)(λx.x x), a zero (no abstraction reduct). Define

    C_g = λc x.g (c c x)       T_g(x) = C_g C_g x
    D_g = λd p.T_g(d d p)      R_g(p) = D_g D_g p.

The formulas T_g and R_g denote the indicated applications with the parameters substituted. T_g(x) unfolds to g(T_g(x)), for all x. R_g(p) unfolds to T_g(R_g(p)), so g ↦ R_g(p) is a choice for each p. Use the round that at each i applies T_{gᵢ} to the next input, wrapping the last index to the first. This satisfies (1). At F = Ω take A = R_Ω(I) and B = R_Ω(K). The triple really rotates since T_Ω fixes both.

Here is a direct separation proof. In any join of T_Ω(u) with T_Ω(v) there is a strictly smaller join of u,v, measuring the number of syntax nodes at the endpoint. A pending call has its last operand still present and its operator able to expose a binder. Otherwise the endpoint is Ω applied to a reduct of the same T call, by [exact weak head factorization](../research/claims/C019.md#evidence-for-the-reduction-order). The cases cannot meet. Peel matching Ω heads until both are pending and take the operands. Descent terminates since the endpoint shrinks.

For R_Ω at any two tags with an abstraction reduct, pending calls still have binder-reaching operands and binder-reaching operators. After consuming the tag the call gives T_Ω on a zero, namely the R_Ω call itself, whose weak head reduction loops under Ω. A reduct there has either a zero operand at a pending T or the zero operator Ω. Thus pending R cannot meet a tag-consumed R. Two pending stops equate the tags. Two consumed stops give a smaller join of the original R calls by the preceding paragraph. A smallest join for unequal tags is impossible. In particular I,K are separated by their distinct normal forms. The entire S(Ω) is infinite already by the injection T_Ω.

**A genuine obstruction to forcing movement from a choice.** Take C of [A108 §§1–3](closed-choices.md#1-which-programs-agree), which tests pointwise choices on closed arguments. Its U is a singleton {A} and there are infinitely many other solutions. For **every** B ≠ A in S(C), every arity and all rules (1), a local input A gives A by the arrow proof, independently of all other solutions. This conclusion is simultaneous over arbitrary rules, including rules depending on C and B. It continues through finite compositions. No cycle inside {A,B}ⁿ can move at all. Even a table confined to this pair that never produces a third value is automatically missing an A → B arrow. This example satisfies the two fixed equations and has the full choice collapse. It violates exhaustion, so it cannot rule out using exhaustion to force a different construction.

## 6. The obstruction survives observations, timings and literal generation

Here are further ordinary consequences at **that same C of A108**, without a finiteness premise. They concern the entire closed image, hence all fixed and periodic inputs. This is why the failure in §5 persists even in the hard observation case.

**Timing.** Take the literal [outer form](../formal/FrontierResearch/Canonical.lean#L107). For each x the term C x contracts in one step to

    W(L(x)) = λs.s (λa.M(a,x)).

Here W(u) = λs.s u, L(x) is the output of the inner list classifier and M is the initial [stage](../formal/FrontierResearch/Stages.lean#L153). A complete weak head block on the stage feeds the next item into the tail and starts another block at the same level. In [the notation of A139 §2](fixed-traces.md#2-two-positions-inside-one-output) it takes

    S₀(x,R) →* S₀(P₀,J₁(x) R).

No part of the block tests a,x or R. Hence the deterministic weak head reduction is infinite even after arbitrary substitution. No reduct of an instance can expose a binder or a variable head, by weak head factorization and confluence.

It follows that for any observer H and [finite head view](../research/claims/C004.md) the minimum parallel times at H(W(L(x))) are **identical for all x**, including nonexistence. Mark M as a hole, allowing substitution for a. Project any parallel reduction showing the view by ignoring steps inside marks. An external redex never uses a binder from a mark. Substitution duplicates, erases or updates the marked instances, and the projected steps replay in the same rounds on replacing x. Formally, let an untouched mark with parameter a read as the original M at the current substitution for a. A mark reduced internally on the first side reads there as a reduct of that instance. At substitution the witnesses remain reductions by substitution stability. On the replay side one may keep the corresponding mark unreduced internally. A non-hole node of the final view cannot be supplied by a marked root. Reverse the roles for equality.

At arbitrary representatives in the image the times therefore differ by at most an additive constant independent of H and the view, using [the parallel diamond comparison](fastest-point.md#1-a-necessary-condition-on-the-whole-list) on fixed conversion witnesses. More strongly, for fixed X in the image, if H X takes p rounds, H(Cᵏ u) takes at most p+b for every k ≥ 1 and every u, with b depending only on X and C. Use one outside C contraction. Thus both the depth and the ratio tests of [A106](visible-recursion.md#1-two-tests-for-infinity) pass, as does the time bound on the right of [paired feedback §5](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2ad3d9f5d14d13d4a22868fbeca4788227e726ee/notes/paired-feedback.md). Increase b to at least one if the bound also permits k = 0.

**Literal subterms.** Every representative of a class in the image passes [C006](../research/claims/C006.md) and is nonrecurrent. Here is a proof that avoids guessing which list entries remain literally present after a reduction.

Take the single first-entry expansion of L(x) in [A139 §2](fixed-traces.md#2-two-positions-inside-one-output), writing it as K(x,P₀) with the outer λa retained. This K is a two-hole expression, unrelated to the constant combinator above. P₀ is in A by the A108 list construction. Use the [A140 generic call](open-fixed-equations.md#1-a-family-of-fixed-points) S(z) = Y C z with z fresh. For each closed t the program g ↦ Y g t is a choice, so S(t) = A. But S(z) has no closed reduct. Equality to a closed value would, by A140 at the free z, force every C-solution equal to that value.

Every reduct of K(x,S(z)) still contains free z. Otherwise let r be a closed reduct. Substitute I for z. Since S(I) = P₀, confluence gives a common reduct of r and L(x). This is also a reduct of the original open K(x,S(z)). By [the two-position comparison](../formal/FrontierResearch/FixedTraces/Positions.lean#L26) at level zero, with the second input marked, S(z) then joins x or a literal list end. Both are closed, impossible. The same need for z persists under W by its variable head. The letter S with an argument z here denotes the generic term, separate from the fixed set notation S(C).

Now put z = Ω U₀ with U₀ the [C007 generator](../research/claims/C007.md). The result W(K(x,S(Ω U₀))) belongs to the class C x. Every reduct has a surviving copy of the zero argument up to reduction. Otherwise ignoring the steps inside the marked zero would give a reduction erasing z. Each copy has the form Ω U′ with U′ a reduct of U₀. From any representative and any reduct thereof, confluence reaches such a reduct. C007 now supplies any requested closed term *literally* in a further reduct of U′. This proves universal generation.

For nonrecurrence, fix the node count of the given representative. After the common reduction, lengthen the persistent last-argument chain in **each** surviving U′ beyond that count, as in C007. All later reducts still contain a surviving mark, necessarily descended from one of these copies. Its chain cannot shorten. Thus the representative cannot be recovered.

## 7. Even the observer test passes

**Claim.** For this C, if a closed observer H of any finite arity varies on tuples of C-fixed inputs, every representative of **every** output on such tuples is a nonrecurrent universal generator. Thus the full [C008](../research/claims/C008.md) conclusion alone does not force movement from a choice, even in conjunction with §6. This time the inputs to H must be actual solutions.

It suffices to treat one input. At any tuple, if the output has a representative failing the conclusion, the unary result permits changing one coordinate to any fixed value without changing the output class. Keep the same representative and repeat. At arity zero there is no variation.

### A payload cannot be dropped from a surviving stage

In the [literal stage](../formal/FrontierResearch/Stages.lean#L153) replace a by an arbitrary term u. Write Bₖ(w,R) for this stage with **whole** payload w in place of a x, and Jₖ(w) for it at the default tail Gₖ. In this subsection suppress u. The head block becomes

    Bₖ(w,R) →* Bₖ(u Pₖ,Jₖ₊₁(w) R).                                    (2)

Every reduct of Bₖ(w,R) contains a reduct of w, with the ambient free names allowed. To check this, follow the selected payload at the head or inside a stored item in the tail. Use [the whole-payload argument](fixed-traces.md#7-recursion-through-the-argument-of-a-continuation) with these details. A complete block moves the head payload into the new item and preserves all previous items. Substitution for a does not change any head step since no step uses that parameter as operator on the head spine. A tail with first item Jₖ₊₁(v) R reduces in its two parts separately since the item cannot expose a binder.

Factor to the exact endpoint by weak head steps followed by reductions inside the head and arguments. In a partial block before consuming the payload it remains a spine argument. After consuming it but before consuming the tail, the pending binder body is the next stage with the old payload in the new item and a fresh variable as final tail. If following that payload, descend in the smaller body. If already stored in the old tail, descend in the right operand instead. These descents and those into an item or the rest of a tail strictly shrink the endpoint. A new bound name cannot occur in the original payload. This proves the assertion by induction, including internal reductions under binders.

### An open change inside an arbitrary observer

Fix X,Y in S(C) and use the generic S(z) from §6. Write a formal unary symbol m whose two readings at a parameter u are

    m_X(u) = B₀(u S(z), J₁(u X) G₀),
    m_Y(u) = B₀(u S(z), J₁(u Y) G₀),                                  (3)

with a replaced everywhere by u. These are exactly the bodies of K(X,S(z)) and K(Y,S(z)) after that substitution. Neither reading at any u has a weak head form. Use z fresh for binders. Allow ordinary variables including free z in the marked syntax and allow nested m symbols. Read recursively, with the corresponding reading of u at each occurrence.

**Change lemma.** If the X reading of an expression reduces to an r without free z, the Y reading is β-equal to r, still at free z.

Use a given reduction to r, written as a fixed number of parallel rounds. Use the [indexed parallel costs](../formal/FrontierResearch/WeakHead.lean#L89). A variable costs zero, a binder costs its body cost and an uncontracted application adds the two costs. A contracted root costs one plus the body cost plus the argument cost times the number of copies substituted in the reduced body. Induct lexicographically on

1. the vector of costs read **last round first**,
2. the syntax size of r,
3. the nesting depth of m in the starting expression.

All recursive uses keep the same number of rounds. Idle rounds are allowed.

* For an ordinary binder, or an application with no contraction at its root throughout the given path, use the induction on its children. Their costs are componentwise no greater and their endpoints strictly smaller. A variable is immediate.
* Suppose an ordinary application does fire at its root. Consider the first round contracting on the weak head spine, possibly in the operator before the root fires. [Cost.split](../formal/FrontierResearch/WeakHead.lean#L237) moves one head step to the start of that round and lowers its remaining cost by one. Use the split following the given contraction derivation. If there was a previous round, it was entirely inside the head and its arguments. [Inside.merge](../formal/FrontierResearch/WeakHead.lean#L266) absorbs the head step into that previous round, at any finite cost. This strictly lowers the reversed vector for the same start and endpoint. If this is the first round, take the head step on the marked syntax and use the smaller vector on the result. The step is exterior since an m on the operator spine could never expose the binder needed for the eventual root contraction. Both readings therefore take the same step. Substitution commutes with both readings by freshness of z.
* At a root m(u), first write its **X** formula (3) as ordinary syntax around the still marked argument u. There may be many copies of u, but the maximum nesting depth has fallen. Its X reading is unchanged. Induction gives m_X(v) = r where v is the Y reading of u. In this step only the nested symbols have changed.

For the last case, confluence gives a reduct of m_X(v) without free z. By (2) and the payload argument, v S(z) has a reduct without free z. Change the free z in this particular S(z) to a fresh t, leaving v alone. The same path reaches the same reduct. Indeed splitting free variable occurrences into fresh names replays every contraction and no descendant of a split occurrence survives. Thus v S(t) equals a term independent of t. [A140 §2](open-fixed-equations.md#2-one-free-tag-for-several-operators) permits extra free parameters in the contexts, so v X = v Y. In (3) this identifies m_X(v) with m_Y(v), as required. Using the same t inside v as inside S(t) without this splitting step would not justify the conclusion.

### Applying the lemma

Start the change lemma at H(W(λa.m(a))). If its X reading had a reduct without free z, the two readings would agree. Substitute I for z. Since S(I) = P₀, the two results are H(C X) and H(C Y) up to β, hence H X and H Y. Therefore if H X ≠ H Y, each reduct of the X reading retains z. For every X a suitable Y exists if H varies. Substituting Ω U₀ for z and using the surviving-copy argument of §6 gives both assertions at H X. This argument allows the observer to substitute a binder or even another marked computation for a.

## 8. Checks and next test

Ordinary proofs, with dependencies linked above. The two earlier branch drafts provide motivation and the stated first-attempt obstruction. The arguments for the new test and the A108 control use the indicated results on the base. I read the statements and reductions. I did not run Lean, obtain independent review or replay the repository.

Run `python3.12 -B experiments/overnight-exhaustion-r2/check.py` at the root. Python 3.12.5, one process, deterministic. With [E001's contractors](../experiments/fixed-descent/control.py) the [script](../experiments/overnight-exhaustion-r2/check.py) replayed 459 contractions using de Bruijn and named substitution. It checks the positive rotation, the invalid plain rotation, nine assignments, six stage expansions with different parameters including open payloads, a split-variable erasure and the cost increase when a later contraction is moved earlier. Each requested weak head path has a 64-step bound. A miss is UNKNOWN. The stage check supplies an arbitrary closed auxiliary g since the block never inspects it.

Separately all 256 tables on two bits gave counts 4, 12, 12, 228 for the respective (A → B present, local input has conflicting outputs) flags 00, 01, 10, 11 with A = 0. Each of 546 distinct-state cycles of lengths 3 and 4 in dimensions 2 and 3 passed both tests. The 512 binary 3-by-3 tables all allowed the six simultaneous distinct addresses for the collision argument. The tables do not test λ-definability. The checks do not decide general equality, exhaustion, or the waiting and observer arguments.

SHA-256 for the script is `91eda6b0ccc27a2c5d1d14f8599eddde7e9d56be314b1b0702905d2f69df46e5`. For E001 it is `1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f`.

**Decisive gap.** When the only choice value is A, no arrow out of A can ever reach B. In the other case the rules might still all be coordinatewise. A single closed update that projects to the next coordinate on the two-answer triple and satisfies (1) would suffice. Even two separate rules giving an A → B edge and the conflict of §2 suffice. Neither the original fixed equations nor the ability to search their β-proofs provides those rules here.

**Next falsifiable test.** In the singleton-choice case, test whether a closed E as in §4 can exist. It would give a partial computable β-invariant bit **total whenever g x = x**, separating (F,B) from every (g,Y g) for every choice Y. Race the two proofs E(g,x) = A and E(g,x) = B. A one-sided test would be trivial here, since one could simply wait for (g,x) = (F,B). For every closed g and t, E(g,Y₀ g t) = A for the generic family Y₀ of §6. Yet E(F,Y₀ F z) must retain the free z in every reduct by A140, since E(F,−) fixes both answers. Proving that such a test cannot separate (F,B) would rule out dependence on another coordinate in this remaining case. It would still leave the coordinatewise case. The control in sections 6–7 shows why testing only for a surviving free argument or a missing subterm is insufficient.

## 9. The full promise, continued

[New scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7728893869) · [previous revision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/6e4f8d4d5c490e7d6138659dfd0b1977b6c770e7) · 15 December 2026.

The question is about a **partial computable** bit on syntax. It must halt on each closed pair (g,x) in

    P = { (g,x) | g x =β x }

and be invariant under conversion of both entries there. It need have no behavior elsewhere. It may first check the promise by searching for a proof. Requiring a total function on *all syntax* that is invariant only on P would be different. Requiring a total invariant on the entire closed quotient would force constancy immediately. With no effectiveness at all, the singleton class of (F,B) works exactly when B is outside U.

First test the difference between an isolated pair and an effective bit. Then test the converse to the implication in §4 from dependence to a bit, allowing computations on syntax throughout. Try to use actual exhaustion on the resulting actions. Seek a countertest on pairs outside even all ordinary choices. In particular check the limitations of the [strict examples](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/69424d6bc28186806f472e26335e147331d0ce01/notes/pointed-tests.md#7-can-one-join-the-examples-by-varying-both-terms) and the [varying-operator test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/69424d6bc28186806f472e26335e147331d0ce01/notes/pointed-decision.md#5-fixed-and-varying-operators). Neither a proof that individual choice families miss B nor a single positive search for (F,B) answers the question.

### Three different domains for a test

Use the [waiting-name construction](../research/approaches/A019.md#a-general-waiting-argument). A program may refer to the syntax of a closed term w which converts to its returned term if it returns. It makes no assertion about w if it runs forever.

* A computable bit halting on **all syntax**, invariant even just on P, is constant on P. Given differently labelled pairs, apply the bit to the two projections of w and command w to equal the Church pair for the other label. The computation terminates even before we know its input is in P. Its command then puts that very input in P with the opposite label. This argument fails if termination requires the promise.
* For the requested test, on **P**, any computable assignment of a valid pair to every closed parameter, respecting β in that parameter, has constant label. Compose the bit with this assignment and use the same argument on the parameter. This includes (g,Y g) for each choice Y, even if Y is only pointwise a choice. They all meet the family (I,t). Thus all choice pairs have one label, called 0. The conclusion holds also for choices computed on syntax respecting β.
* On **one row** S(F) of known finite size, a distinct label for every class is available by the proof search of §1. This is partial on syntax. At two different classes it cannot have a computable extension halting on all syntax, even with invariance required only there. Use a single w, with the two possible responses A,B. The question about P lies strictly between the two *requirements*. This argument does not decide extendibility to P.

### Exact consequence for computable updates at two classes

For this subsection allow (1) to be a partial computable function on syntax. It must halt on Pⁿ, respect conversion of all inputs there and give a name of a genuine solution to the target equation. No uniform proof at free variables is required. In particular every closed rule of §1 qualifies.

Suppose S(F) = {A,B}, A = Θ F ≠ B. Write A as 0 and B as 1 in tables only. The following conditions are equivalent.

1. A bit on P separates (F,B) from every choice pair.
2. Some computable rule depends on a different coordinate when all operators are F.
3. Every finite Boolean table with designated input i satisfying
   `output = 1 implies input i = 1`
   occurs on that diagonal, and **no** other tables occur.

**Proof.** For 2 ⇒ 1 change one other pair at a time between the two tuples witnessing dependence. Freeze all but one changing pair. On the variable pair the rule now gives a computable D from P into S(F), with D(F,A) and D(F,B) different. Race the two conversion proofs at the output and orient the answer to send D(F,A) to 0. This bit is invariant and total on P by actual exhaustion. Its value on all choice pairs is 0 by the parameter argument above.

Given 1, use the bit on each input. If the table requests 1, return the supplied solution xᵢ. Otherwise return Θ gᵢ. These are valid at arbitrary operators. On the diagonal the two distinct answers have their indicated bits and the table condition ensures correctness. Conversely any rule returning B at a local A would yield a computable choice taking value B at F by varying (g,Θ g) there and freezing everything else. This contradicts 1. This proves 3. The binary conjunction table for i = 1 proves 3 ⇒ 2.

Thus unless a separator exists, **all** such rules are coordinatewise on the diagonal. In the separating case even a closed rule cannot produce an A → B arrow. The construction implementing the tables uses computation on names. It gives no closed rule switching on the bit.

There is a test that does not require knowing the count. Exhibit a computable arrow A → B and any conflict at an equal local input with differing other entries drawn from {A,B}, as in §2. Then S(F) is infinite. The same holds with any finite list of computably reached entries. Indeed use the three paths and suppose the answer set finite. The proof search on that finite row would be constant on each path by the parameter argument, contradicting the conflict. To keep also the finite-column conclusion of §3 for computable paths, use a new waiting name w. Search for a collision in **each** path on its cells w eₛᵢ, restricting to the first k+1 if desired. All cells and outputs have computable names because the paths are total. On finding all collisions, return the single joint assignment of §3. Conversion invariance now applies in actual β and equates the two different ends. So some row has no collision on those columns. Searching all columns gives an injective row. Ordinary computable maps need not respect the augmented congruence used for closed terms in §3.

### More than two classes

At finite S(F) partition the row by agreement of **all** bits on P. The choice class in this partition contains U, possibly more. For each pair of distinct blocks fix one separating bit. Only finitely many are needed. This is an existence statement without a procedure to recognize the partition.

In any computable rule, replacing a nonlocal input by another of its block leaves the **answer** unchanged. Otherwise freezing all but this input and classifying the output on the finite row would separate the two. Replacing the local input in its block preserves the **block** of the answer, by composing each bit with the pair consisting of the variable target operator and the output. The local choice block always maps into itself. To see this first use Θ at the local input and then use block preservation.

More precisely, to describe all computable tables, take any tuple of blocks for the other inputs. On this tuple the permitted unary actions are exactly the restrictions of computable one-input rules on P with that same target operator as the input. Necessity follows by freezing representatives. For sufficiency choose such a rule separately for each block tuple, compute the finite bit signatures of the other inputs, and call the selected rule on the local pair. Fall back to the identity for signatures missing on the row. This works on all Pⁿ. This description does not classify those unary actions in general.

## 10. One exceptional input and many substitutions

The parameter argument can leave almost all inputs untested. Suppose ℓ is a bit on P. There exists a closed zero w (no abstraction reduct) such that for **every** closed u, the least closed applicative congruence adding w = u to β does not identify two members of P with different labels. Here identifying pairs means identifying both entries. Use the waiting construction of §3 and search over u, the finite derivations, both β proofs of fixedness and the two different halting answers on the original syntax. On a hit return u, turning those derivations into β-conversions. This contradicts invariance. A simultaneous test for an abstraction reduct returning Ω ensures the zero property.

In particular, form any finite chain of two-component closed expressions hⱼ(t), allowed to depend on w. Require only

* hⱼ(w) ∈ P and hⱼ(uⱼ), hⱼ(vⱼ) ∈ P for two chosen parameters per link,
* the right end of each link equals the next left end in β.

Then ℓ agrees at the two extreme ends. For each link compare hⱼ(w) to its left end using w = uⱼ and to its right end using w = vⱼ. These are **separate** uses of protection. There is no claim about hⱼ(t) at any other t. More generally one can use arbitrary finite equational derivations per comparison as above. A chain for each closed zero w from (F,B) to some choice pair therefore refutes a separator. The chain and the destination choice may depend on w. The protection claim is simultaneous over all proposed chains, including choices of different lengths.

One can choose the probes **before** any bit. For a fixed bit the existence of a violating identification after adding w = u for some u is c.e. in w, with the two original fixedness certificates. It is β-invariant by the definition of the augmented congruence. The preceding argument shows it misses a closed w. Hence it misses every sufficiently late member of [the A083 sequence](zero-return.md#3-one-sequence-chosen-before-the-maps). The cutoff may depend on the bit. Chains for unboundedly many indices of this one sequence would therefore suffice. The retained sequence is not supplied as a computable list of known zeros.

For example h(t) = (K w,t) passes at w and fails for every t not equal to w. A less trivial link uses

    h(t) = (K (t w), t t).

It passes at w and at t = K c for every c, with answer c at the latter. It fails at t = I since w cannot expose a binder. Thus the test on an individual link really can omit bad inputs. These examples connect only constant operators, which already lie in the choice block. They do not prove that the new chain test reaches more pairs.

This avoids the need to vary over a whole family at each step. It does **not** suffice to expose a literal w using [C006](../research/claims/C006.md). Changing it need not land in P. If one keeps the operator F throughout, then under finite exhaustion the proof search on that row alone supplies a protected w by exactly the same argument. Thus in a proposed finite counterexample a chain working for every w must sometimes leave the row.

## 11. Tests of the obstruction

### The hard observation control in §§5–7

For any h set

    Cₕ = λx.W(h x)              Dₕ = λd r.h (W(d d r))
    bₕ(r) = W(Dₕ Dₕ r).

For any r the call Dₕ Dₕ r unfolds to h (bₕ(r)). Hence (Cₕ,bₕ(r)) lies in P even at divergent h. Taking h to be the inner classifier L of §6 gives exactly the [A108 escape family](closed-choices.md#3-agreement-and-the-missed-components) up to β. In particular a contraction under the binders of Dₕ recovers the literal L output there. Taking h = K c gives the constant operator returning W(c). The parameter argument therefore puts **every** b_L(r) in the choice block. This includes infinitely many distinct solutions outside even the orbit components of productive specializations. No bit on P can distinguish any of them from (C,Θ C). We need no assertion that the displayed solutions exhaust S(C).

In fact take any λ-expression M(h) with Cₕ(M(h)) = M(h) on all closed h. Then M(L) has the same obstruction. The same argument works for any family of pointed pairs reaching a row with a unique solution. This instance complements the [strict-operator test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/69424d6bc28186806f472e26335e147331d0ce01/notes/pointed-decision.md#5-fixed-and-varying-operators) by retaining the common observation, timing, generation and observer properties of §§6–7.

### A restriction with the solution held fixed

In the two-class case suppose ℓ separates (F,B). F cannot be a zero since zero operators have infinite count by [A108 §2](closed-choices.md#2-why-the-tests-can-be-repeated) and its cited zero-operator result. Thus λu.F u = F by reducing F to a binder. On the promise R B = B one obtains a bit

    R ↦ ℓ(λu.F (R u),B)

which separates I from K B. The second operator in the test at K B is constant at B since F B = B.

This restriction can be very easy even on the hard control. For any B with a binder reduct, run R y at fresh y to weak head form. Divergence would persist at B. A bare y decides R = I. Indeed exposure at a free argument requires a binder of R and reconstructs the identity under it. Conversely confluence forces that bare variable at the identity. Output 1 there and 0 otherwise. This separates I,K B uniformly on those promises, including the b_L(r) just considered, where the full bit is impossible. Every attainable fixed count can even be presented entirely by solutions with binder reducts, by Q below. Thus this local classifier does not suffice for the proposed attack.

### Losing the finite count

Here is a way to put **arbitrary** solutions in the choice block after recoding. It isolates the missing implication back to the original pair. Put

    e(x) = λp.p x                   h_t(x) = λp.t (p x)
    H y = λp.y (λx.p(F x))          Q y = e(F(y I)).

For all t,x the open equality H(h_t(x)) = h_t(F x) holds. Thus when F x = x, the family (H,h_t(x)) connects (H,e(x)) to (H,K c) at t = K c. Keep K c and vary the operator λy p.y (s p) from s = λp x.p(F x) to s = I. The final operator R = λy p.y p fixes every abstraction. The family (R,λp.t p) covers all abstractions up to β. It includes K c and Θ R, since the latter equals its image, an abstraction. This reaches a choice without using η.

The map e is injective by application to I. The solutions of H in its image are exactly e(S(F)), by the calculation above. But H fixes K c for **all** c. These classes are pairwise distinct as c varies modulo β and are outside the image of e by the free head p in p x. There are infinitely many, even if F is constant. A classifier on P cannot recover two separate original answers via this embedding. Indeed even a computable map defined only on S(H) into a finite S(F), respecting β there and recovering two answers, is impossible. Each family h_t(x) would have constant output and the families meet at K c.

The comparison Q has precisely e(S(F)) as its **entire** fixed set. Every Q-solution is in the image and Q(e(x)) = e(F x). But Q(h_t(x)) = e(F(t x)) need not equal h_t(x) even when F x = x. Take t = K I and use that K I is outside the image. Equality of H and Q on all the encoded data therefore does not license changing H to Q in the previous argument.

## 12. Extending a bit to all raw pairs

Can one turn the test on P into a return defined everywhere? This section isolates the extra difficulty of implementing such a return in λβ. Keep **exactly** two fixed classes A,B with A = Θ F. Consider the following two laws, with all g,x closed.

    T(F,x) = x       for every x, including nonsolutions,                 (4)
    T(g,x) ∈ S(F)    iff    g x = x.                                      (5)

**Equivalence on syntax.** A separating bit exists if and only if a **total computable map on names**, respecting β in both arguments everywhere, satisfies (4) and (5). In the forward direction one can even arrange that outside the union of P and the entire F row the answers are zeros and pairwise distinct for distinct input pairs in that complement. We do not assert disjointness from the answers on the entire row, which already uses every class.

**Proof.** Given T, test the promise and race the proofs to A,B. The parameter argument and (4) give the requested labels. In the other direction prescribe x on the F row. On P prescribe A or B according to the bit. These prescriptions agree on the intersection **by exhaustion**. Their graph is computably enumerable (c.e.) on names and respects conversion wherever prescribed. Use a proof of g = F for the row and a fixedness proof before calling the bit. It remains to extend the partial map.

Here are details of the extension so that the totality and the avoidance in (5) can both be checked. Use [the waiting programs of A113](equivariant-numberings.md#1-setting), with a separate permanent output name for every literal input pair. Enrol all inputs successively. Maintain groups of inputs with known equalities. A group is either assigned a prescribed value or has one unused waiting name as root, to which all other names in it have already been directed by a finite chain. Process fairly the following positive evidence.

* On finding a prescribed value, direct the unused root to that value and mark the group assigned. Further prescriptions agree in β.
* On finding two equal inputs, merge their groups. For two unused roots direct one to the other. If just one is unused direct it to the assigned value. Two assigned values agree by the graph condition.
* If an unused root ever has evidence of equality to A or B, command it to be the other. If it has an abstraction reduct, command it to be Ω. If two different unused roots have evidence of equality, command one to be I and the other to be K. In each case stop after issuing the indicated commands.

The last events are impossible. Each would refute its own positive evidence. The programs need only run the common schedule up to their own command. Names and searches use syntax and never wait for another command to execute. This is [the simultaneous recursion argument](equivariant-numberings.md#why-the-schedule-works). For a fixed input outside the prescribed domain use the least code as the surviving root at every merger. Its root can decrease only finitely often and the final root can never be assigned. Distinct unprescribed classes have different final roots. The last tests give all the stated exclusions. For prescribed inputs the first two events enforce the prescribed class and all input equalities. The procedure producing the **name** is total even for an unused root. Thus T is β-compatible everywhere. On a raw F input outside P, x itself is not a solution. This proves (5) on that part as well.

The bit still need not halt outside P. Even recognizing that T gives one of A,B is a positive search. A total program producing a term is different from a total program deciding its label.

## 13. A closed map fails already on two raw tests

For any closed D(g,x) with finite image on P, **all raw outputs**, promised or otherwise, have the same finite head views in every common closed context. In fact in the corresponding open computation no visit to either input as head can occur along any finite path.

To prove this, leave g,x as fresh free variables in the context around D. At the current node of a view path we have an expression whose substitutions from P give a finite set of β-classes, possibly with extra rigid free variables from earlier binders. This holds initially by hypothesis. Run weak head reduction.

* A g head with k arguments is impossible. Take g = Ω applied to n copies of I and x = Θ g, for arbitrary n. We would obtain spines with k+n arguments at Ω. They are distinct by confluence, since Ω has only itself as a reduct and never exposes a binder.
* An x head is impossible by the same argument with g = I and these spines supplied for x.
* A binder permits descent, naming its variable freshly. A rigid variable permits descent into any of its arguments. The subexpressions still have finite image on P by confluence under the binder or at the rigid head. Infinite open head reduction stays infinite on substitution.

Induction down any finite path proves the claim, using [the views of C004](../research/claims/C004.md). The reduction up to each display simply replays at **arbitrary** substitutions. This is a restriction on all raw output terms of the same program. It says nothing about the time required by arbitrary β-equivalent presentations.

In particular no closed T sending P into a finite set can have

    T(F,I) = I,          T(F,Ω) = Ω.                                      (6)

Even **equality** of its answers on the two pairs (Ω,Θ Ω), (Ω Ω,Θ (Ω Ω)) and on the two pairs (I,Ω), (I,Ω Ω) suffices in place of the finite image assumption. Run just the initial head argument. The two head possibilities give different arities within the corresponding pair of tests. A binder contradicts the Ω answer and divergence contradicts the I answer. Under finite image the equalities also follow by the parameter argument of §9. Either one raw test by itself with just the finite image requirement passes by a constant term.

Consequently the exact total extension in §12 cannot be closed. This obstruction persists if the answers are recoded and a common closed observer can tell the two raw tests apart by any finite view. In particular a closed decoder at just those two tests would suffice. The weaker closed E of §4 returns only on S(F), where (6) is **not** required. In a two-class example I cannot be fixed by [C004](../research/claims/C004.md). The two genuine answers already agree in every finite view. Thus this argument cannot replace (6) by their two return equations.

## 14. A collision after observation, including on unpromised inputs

A finite row already has the persistence property of [A137 §§1–3](finite-sections.md). It implies the no-exception version of the normal-pattern condition in the [#151 draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d82255cc79358b0732e05419000640712eaab3d2/notes/route-c.md#what-any-finite-counterexample-must-contain). Here the obstacle is different. The fixed set in the test below is **infinite**. The calls need only agree **after** applying the observer. The conclusion concerns entire literal recursive calls in every observed output, including at proper cycles.

**Result for the question.** Suppose D is closed, varies on raw closed pairs, and D(g,Θ g) has just one value as g varies. Let V be any closed observer such that V(D(g,x)) still varies on raw pairs. Then every representative of **every** V(D(g,x)), even with g x ≠ x, is a nonrecurrent universal generator. More precisely, apart from at most one tag for this observer, each of the calls below for the swap operator is eventually present literally in every further reduct. The same exceptional tag works for all inputs. No finite-count hypothesis on F, restriction to normal inputs, or promise at (g,x) occurs in this conclusion.

This applies to the closed E of §4. It also applies to a closed coding of **any** proposed separating bit of §9. Indeed the two β-saturated blocks of valid Church pairs with labels 0 and 1 are disjoint and c.e. by checking the promise first. [Statman and Barendregt, Theorem 1.5(i)](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2), also [used in C010](../research/claims/C010.md#construction), gives a closed label map equal exactly within a block or on equal inputs. Apply it to the Church pair of g,x. Its two values on P need not be readable by any closed Boolean test. Conversely given such a two-valued map on P, with different specified values at (F,A),(F,B), a bit on P follows by proof search. The conclusion concerns the **terms** realizing the labels, not the numerical answers of the bit algorithm.

### An observer lemma

Let J,L be closed. Take any nonempty set C of closed classes represented by Z with J² Z = Z. Suppose L separates two members of C. Use [the one-redex calls of #151](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/d82255cc79358b0732e05419000640712eaab3d2/notes/route-c.md#a-necessary-condition-for-any-finite-count). In J replace each application P Q recursively by i Pⁱ Qⁱ for fresh i. For each **closed normal** tag N put

    Q = λq n v w r.v w         V₀ = λi n v w.Jⁱ
    U_N = λa.a Q N V₀ I (a a)            P_N = U_N U_N.

A root step gives U_N Q N V₀ I P_N. Its operator reduces to J by the displayed substitutions. P_N has no other redex and J P_N = P_N. Say a tag is missing if, at **some** Z in C, every reduct of L Z can still reduce to a term without literal P_N, looking under binders too. This property respects β by confluence.

**Claim.** On missing tags the map N ↦ [L P_N] is injective, with tags up to α. In particular if all L P_N agree, at most one tag is missing across the whole C. This argument also works for a common period m ≥ 1 by taking multiples of m below.

Suppose different missing tags i,j give a common reduct R of L Pᵢ and L Pⱼ. Track the whole call in each path separately. Copy and erase a mark by ordinary substitution. On contracting its root keep the new mark on the reproduced final operand and increase its level from h to h+1, starting at zero. No other internal step is possible. Since a marked call is an application with no proper redex, two marks from different paths cannot nest in R. Nor can they agree at a site, by the tags.

For an even d sufficiently large replace each level-h mark in R by J^(d−h) x or J^(d−h) y according to the path. Denote this two-variable expression by M_d(x,y). Include levels later erased when choosing the bound. Along either single path this replacement respects each step up to β, openly. A copied or erased occurrence is handled by substitution. At the special step the new expression reduces to the old one by one J layer. Keeping the other marks at their original values therefore gives

    M_d(x,Pⱼ) = L(Jᵈ x),       M_d(Pᵢ,y) = L(Jᵈ y).                       (7)

No equality of Pᵢ,Pⱼ has been used. We started the paths **inside L**, with a collision of the observed results.

Choose X in C witnessing that j is missing and Y in C witnessing that i is missing. At R fill just the i marks by J^(d−h) X, leaving the j marks literally intact. Call this R₁. By (7) it equals L X since d is even. Join it to L X, then reduce further to a term without Pⱼ. Along this second path keep tracking the j marks from their original levels. They must all disappear. Similarly form R₂ by filling just the j marks at Y, and take a path eliminating every i mark.

**Depth check.** The second paths can reach levels above d. Choose an even D′ ≥ d bounding both extended histories. At R₁ with the j marks now filled by J^(D′−h) y, the second path replays up to β to the same closed endpoint. Only *after* replay, replace J^(d−h) X by J^(D′−h) X at the old i positions in the start expression. These agree in β since J² X = X. No history with newly computed levels is needed. Doing the same for R₂ gives

    M_D′(X,y) = L X,          M_D′(x,Y) = L Y                              (8)

with the other variable **free** in each equation. In particular the inserted X and Y may expose binders and interact with either computation. We never had to skip those interactions.

By [open perpendicularity](../formal/FrontierResearch/Recurrence.lean#L217), (8) makes all closed fillings of M_D′ equal. In (7) with d = D′ and x ranging over C the first axis gives all L x. This contradicts variation. Thus the claim holds.

### The swap that covers every raw input

Use J z = ⟨π₂ z,π₁ z⟩ and C the Church pairs, containing all proper two-cycles. Put

    L z = V(D(π₁ z, Θ (π₂ z))).

Every J-fixed term is a pair with equal components because it equals its own image. Hence all L P_N agree. Meanwhile L ⟨g,K x⟩ = V(D(g,x)) on **arbitrary** closed inputs by Θ(K x) = x. Thus L varies on C. The lemma gives the result. It actually needs just constancy of the observed composite on (g,Θ g). The same argument works with any choice Y in place of Θ since Y(K x) = x.

For every tag outside the exception, each L Z has a reduct all of whose reducts contain P_N. Starting from any equivalent representative one gets such a reduct by confluence. For finitely many good tags take a common further reduct of the witnesses. The literal calls are disjoint by the same no-proper-redex argument. There are arbitrarily many different normal tags containing any chosen closed normal form. A recurrent representative is impossible by choosing a good tag larger than that representative. For arbitrary closed b including terms with redexes, repeat the same proof with J written as (λu.J) b for fresh u, as in [C006](../research/claims/C006.md). Its action has not changed. The construction Jⁱ still makes V₀ normal. A good call for this spelling reduces to the application with the exact original operator (λu.J) b restored. Stop before erasing b. Thus every representative generates b. The spelling and witness may depend on b.

## 15. Two positive searches can force an entire missing family

Can a proof search for each label be enough, perhaps with only a few undecided inputs? This final test uses a **single** missed solution B of the A108 operator C = C_L of §11. It does not assume exhaustion. Take B = b_L(p) at one of the normal tags of A108. Write K′ = λa b.b.

**Theorem.** Take any two disjoint c.e. β-saturated sets of pointed pairs. Call them 0 and 1. Assume just

    (C_L,b_L(p)) is in 1,          (C_(K I),W(I)) is in 0.                (9)

Then both sets miss a family of genuine solutions parametrized by **all ordered pairs of closed β-classes**. Closed terms give the operators G_a and the solutions X_a(u). Different a give different operators. Even the solutions themselves distinguish the whole pair (a,u). In particular at each of infinitely many distinct operators the two tests together miss a closed injection of the whole quotient. The witnesses can depend on the tests.

**Nonvacuity.** Take block 0 to consist of all valid (g,Y g) for programs passing the two repetition tests of [A108 §1](closed-choices.md#1-which-programs-agree), up to β. Enumerate programs, the two powers and their conversion proofs, plus fixedness at g. This includes every pointwise choice pair. Block 1 may be just the class of (C,B). Disjointness follows from A108 at C. Thus even two consistent positive searches covering every choice and one non-choice can be very far from total on P. A partial numerical test consistent wherever it returns can be treated this way by intersecting its answer sets with P and saturating them by β.

**Proof.** Put

    h(t) = t L (K I),            r(t,u) = t p u
    Q(t,u) = (Cₛ, bₛ(r(t,u)))     where s = h(t),

using the §11 constructions. All pairs are in P. At t = K we get the first pair in (9) for every u. At t = K′ we get the second, again independently of u.

Choose a single waiting term w. Search over all closed a,u for membership of Q(w a,u) in either set. On evidence for 0 command w to equal K K. On evidence for 1 command it to equal K K′. Either command would give the opposite membership at that very pair. Race these events against finding a binder reduct of w, with the response Ω. All events are impossible. Thus w is a zero and neither label holds anywhere on

    (G_a,X_a(u)) = Q(w a,u).

This is one choice of w for the entire family. No comparison for inequivalence is made. Alternatively the violation predicate in w is c.e., β-invariant and proper. Hence **every sufficiently late A083 probe** works for the same tests.

**Separation.** Write hₐ = w a L (K I). Since w has no abstraction reduct, hₐ is a zero and equality of hₐ and hᵦ implies a = b. This uses confluence to cancel each retained spine application. Equality of the operators G_a and G_b implies that of hₐ and hᵦ by applying both to I, peeling W and cancelling an application at two zeros. Equality of the solutions gives the same result by their equations X = W(hₐ X).

For a fixed closed zero h the map r ↦ bₕ(r) is injective **even for nonnormal r**. Write s(r) = Dₕ Dₕ r. In a common reduct of s(r),s(r′), each side is either pending with last operand a reduct of its tag and operator able to expose a binder, or a reduct of h (W(s(r))). Use [exact weak head factorization](../research/claims/C019.md#evidence-for-the-reduction-order) through the two head steps. In the second case the outer application persists and its operator is a zero. Mixed cases are impossible by confluence. Two pending cases give r = r′. Two unfolded cases give a strictly smaller common reduct of s(r),s(r′) inside the W arguments. Descend on endpoint size. Peeling the outer W in bₕ proves the assertion. Finally w a p u = w a p v implies u = v by the same zero cancellation. Thus all advertised separations are in β.

For the particular block 0 above none of the X_a(u) can be obtained by any pointwise choice at G_a. Still **every total bit on P** must put each in its choice block by varying h in §11 with the tag frozen. The row of C and all the newly exhibited rows have infinitely many fixed classes. They cannot witness the finite hypothesis. The other endpoint in (9) is a constant operator with just one solution.

### A sufficient test for *infinitely many* genuine F answers

This gives a weaker domain requirement for the positive attack on two classes. Keep the **same two control pairs** q₁,q₀ of (9), independent of the target F. Let R be partial computable on syntax with outputs respecting β wherever defined on P. Require answers at q₁ and q₀ in **distinct** F-fixed classes. There is no need to decide inequality on other outputs. Consider this test.

    For every closed zero w, there exist closed a,u such that
       R(Q(w a,u)) halts with an F-fixed answer.                           (10)

One successful input per w suffices. The choices of a,u need not be computable in advance. It is enough to give (10) for unboundedly many indices of the A083 sequence, since a hit is a positive predicate in w. For an algorithm not defined at all equivalent names, use a hit at **some β-equivalent input** throughout. This is still c.e. by dovetailing.

**Either** there is an entire family as in §15 with no successful inputs, **or** one can compute a sequence of pairwise inequivalent F-solutions. In particular (10) gives the latter conclusion. This is a sufficient condition, without an assertion of exclusivity.

For the proof prepare simultaneous waiting names w₀,w₁,… with the usual binder test on each. For each i enumerate hits at wᵢ, fixing the first witnessed output zᵢ if one appears. Search for equality of any two witnessed outputs zᵢ,zⱼ at different indices. On a hit command wᵢ to be K K and wⱼ to be K K′. The selected a,u at the two indices may differ. They drop out at the endpoints in (9). Hence the two answers must belong to the different prescribed classes by conversion invariance, contradicting the equality. Any binder event commanding Ω is also impossible. Use one fair schedule stopping at the first contradictory event. All wᵢ are therefore zeros. If one has no hit we have the missing family proved above. Otherwise the searches compute the desired sequence, with positive fixedness proofs. In the second case the first three outputs already refute an exact two-class cover.

This result uses computability on names and genuine solutions at the hits. It is stronger than just a lower bound on their number under (10). It does **not** produce R from the two given solutions. Merely waiting for equality to q₀ or q₁ realizes the endpoint equations with any prescribed A,B and fails (10). Indeed for w a zero, h(w a) I is a zero, whereas L I and (K I) I expose binders. Apply the compared operators to I and peel W to rule out both endpoint identifications.

For a **positive control** take F = C_Ω. On the c.e. set of pairs equal to Q(t,I) for some closed t, return b_Ω(g) using the supplied operator g. This is F-fixed and respects conversion. It gives distinct endpoints, since the operators at (9) differ and b_Ω is injective. It hits every w by taking u = I. It is undefined at all pairs with operator I since Cₛ Ω has a binder and I Ω does not. Thus this control passes (10) without a return on the entire promise.

**What the bit itself would do.** If the two-class separator existed, simply reading it on Q and returning A or B accordingly would give only A. Section 11 puts all Q in the choice block. The endpoint distinction for R is a substantive extra requirement.

## 16. Checks and handoff for the continuation

The main new arguments are ordinary proofs. I checked Theorem 1.5(i) against the author PDF with the digest recorded for [C010](../sources/README.md#one-injective-transformation). The bit in question is partial computable on syntax with a guarantee on P, as in §9. Its existence at an arbitrary hypothetical two-class operator remains **open**. Nonexistence at the concrete non-choice pairs of §§11 and 15 rules out inferring such a bit merely from missing every pointwise choice. An implementation returning Church Booleans directly fails by §13. A β-invariant set without an algorithm is a different requirement.

**Exploratory Lean test.** Does the last step of §14 work with *different* witnesses X,Y and with a collision only after observation? In a temporary file using Lean 4.33.1 and the existing `FrontierResearch.Recurrence` import, one worker, I checked the following implication. For m with two free variables suppose the two one-variable substitutions m(X,y), m(x,Y) are β-equal to closed u,v respectively. From m(a,c) = b and m(d,c) = v for closed inputs, infer b = v. Use `Mask.inst` for both substitutions and `Recurrence.perpendicular`, then transitivity. Apply with a arbitrary in C, d = Y, c = Pⱼ and v = L Y. Lean reported only `propext` and `Quot.sound`. The imported project source files matched the checkout used for the prebuilt modules. This checks the implication **assuming** (7) and (8). The histories, tag argument, c.e. constructions, applications and full theorem were not checked by Lean. No new Lean files in the repository, rebuild, kernel replay or independent review.

**Small controls.** Run `python3.12 -B experiments/overnight-exhaustion-r2/promise.py` from the repository root. Python 3.12.5, one process, deterministic, [script](../experiments/overnight-exhaustion-r2/promise.py) using [E001](../experiments/fixed-descent/control.py). The script replayed 1,003 contractions by de Bruijn and independent named substitution. It covers the two h constructions including free variables and zeros, the selected failures away from a probe, the two different continuation operators, two spellings of the swap at three tags, one level change, copying, erasure, both selectors in (9), a zero with nonnormal tag and the fixedness calculation for the positive control of (10). A first attempt at restoring the original swap spelling used an unsuitable normal-order prefix and incorrect indices. I corrected the five-binder selector and used the displayed spine followed only by the inserted identity contractions. A missed requested path is UNKNOWN. The negative controls use distinct normal forms or the stated ordinary zero argument.

For each designated output at one, two and three inputs respectively, the script enumerated 4, 16, 256 tables. It obtained 2, 4, 16 tables preserving a local 0 and four local tables at each size. It checked recovery of the changed bit at each nonlocal table. This does not test λ-definability, prove the absence of a common reduct by finite search, simulate the waiting programs or decide the general problem.

SHA-256 for `promise.py` is `7507a4de7c0f81d758a4bf1ec6d3f37f03c4f864f8868916230b8dfa463511de`. The E001 dependency has the same digest as §8.

**Stop and next test.** The raw identity extension and the change from H to Q do not transfer the partial bit to a contradiction. Finite exhaustion gives no such extension by a closed term. Stop this route at the exploration cap. A new positive attempt could try to realize R in (10) at the two endpoints and on one input per late probe. A negative test for a proposed R is to exhibit a single zero w at which all a,u fail. The remaining proof obligation is the actual F-fixedness of successful outputs with that coverage. No finite counterexample, third class for arbitrary F, or solution to Q001 is claimed.
