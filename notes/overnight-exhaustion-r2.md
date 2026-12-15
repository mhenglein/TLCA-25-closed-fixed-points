# Finite exhaustion and simultaneous equations

15 December 2026 · [#152](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/152#issuecomment-7721727221) · draft on base `0bce7ac0a34582fe79228dca6294636984e4a061`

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

**A genuine obstruction to forcing movement from a choice.** Take C of [A108 `1–3](closed-choices.md#1-which-programs-agree), which tests pointwise choices on closed arguments. Its U is a singleton {A} and there are infinitely many other solutions. For **every** B ≠ A in S(C), every arity and all rules (1), a local input A gives A by the arrow proof, independently of all other solutions. This conclusion is simultaneous over arbitrary rules, including rules depending on C and B. It continues through finite compositions. No cycle inside {A,B}ⁿ can move at all. Even a table confined to this pair that never produces a third value is automatically missing an A → B arrow. This example satisfies the two fixed equations and has the full choice collapse. It violates exhaustion, so it cannot rule out using exhaustion to force a different construction.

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
