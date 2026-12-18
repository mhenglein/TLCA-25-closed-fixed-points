# What fixed-point tables and closed signals can decide

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825571837) · [First control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825696251) · [Tables](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825764020) · [Endpoint](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825823860) · [Checks](../reviews/closed-signals.md)

A way to exclude a finite exhaustive list with two different entries A,B would be to compute a fixed term for each machine e, giving A or B according to the bit it emits. **Fixedness is required even if it emits nothing.** Given the list we could search for the label of the result. Run a machine which on its own index emits the opposite bit to that label, using 0 for A and 1 for everything else. This is impossible.

We test what can establish such a construction. Even with ordinary closed syntax, substitution under binders, effectiveness, confluence, cancellation, exact operation tables on the whole finite fixed set and simultaneous exhaustion at **every word** in the operators, there is a countermodel if we permit additional equations. The extra steps are between closed terms that cannot reach a binder. They can be hidden from the usual normal form tests. **The original question in pure β is open.**

## 1. Exact boundary with additional equations

Let the data be a nonempty finite set or the natural numbers, effectively indexed. Take a nonempty effective alphabet of total computable transformations πᵢ of the data, uniform in i. A word acts with its first letter outermost. Require

    every nonempty word has a fixed datum.                              (1)

There need be no common fixed datum. Independently prescribe any uniformly computably enumerable (c.e.) family of partial tables on the data, each of a specified positive finite arity and single-valued. An undefined row is allowed.

**Theorem.** Condition (1) is necessary and sufficient for the following simultaneous realization in a c.e. confluent extension of β on ordinary untyped syntax. All closed inputs, including nonnormal inputs, are allowed.

* Distinct data have distinct closed names. There are closed letters hᵢ acting as πᵢ. For **every** nonempty word W, all closed periodic classes of W are precisely the names periodic under that product of transformations, with the same least periods.
* Outside the names each letter is injective and the different letters have disjoint images there. No outside input maps to a name. Thus a letter cancels on the whole space exactly when its table is injective.
* Each partial table has a closed operator g. Its value is a name exactly on tuples of names where its table is defined, with the prescribed value.
* Include a binary first projection among the tables. On named data the partial operations induced by **all** closed λ-terms are precisely the restrictions to c.e. subdomains of the finite expressions built from projections, constants, the transformations and the tables. A partial operation here is defined when the output equals a name.

Necessity of (1) follows by applying the ordinary fixed-point theorem to λx.W(x). For example, use just one identity transformation on k data. In this extension it gives exactly k fixed classes. We can prescribe **any c.e. clone containing constants** on that finite set as the total operations on the fixed classes. A clone contains projections and is closed under composition. Just supply its operations as the tables.

For a case without a common fixed point take six data in three pairs. The first transformation fixes the first pair and swaps within both others. The second fixes the second pair and swaps within both others. Every word fixes six or two data according as both letter counts are even or some count is odd. All six are periodic for every word. Neither input normality nor holding one coordinate constant is used.

The argument extends [Literal exits](literal-exits.md). The key change is a cut **at the common reduct** in §3. Cutting at the raw input would give a wrong label even in the six-element example. Section 6 gives a separate obstruction in **pure β** to realizing this result by ordinary list labels.

## 2. Reading a closed term before adding equations

Write Ω = (λu.u u)(λu.u u). Use literal hᵢ, bₐ and gⱼ of the form Ω N with pairwise distinct closed β-normal tags N. These terms only stutter under β. The bₐ are names for data a. Write W(t) for the nested applications of letters to t. All displays and all machine observations in this section use pure β.

The word read from t has prefix U if t reduces to U(v) for some v. This gives a unique finite or infinite word by confluence. Its length is the depth. Each hᵢ is rigid, has no abstraction reduct and keeps its operand separate. A **zero** means a term with no abstraction reduct.

For each infinite periodic word choose a datum χ as follows. Use the shortest repeating block and its least rotation in a fixed effective ordering. Choose the first datum fixed by this rotated block, by search using (1). Walk backwards around the block, applying each letter's transformation to the datum at the next position. This assigns the datum at every phase and returns to the original one. Repetitions and rotations thus give the same labelling. Extend to an ultimately periodic word by applying its finite prefix. This is independent of where the periodic tail starts and gives

    χ(iα) = πᵢ(χ(α)).

These values are computable on **given finite descriptions**. No detection of ultimate periodicity in a computation is required.

Use the following partial valuation v of closed terms, with finite derivations. Read up to β.

1. A name bₐ has value a.
2. At hᵢ u use πᵢ(v(u)).
3. At an exactly saturated gⱼ use its table on the values of all operands, if defined.
4. At an infinite ultimately periodic word α use χ(α). This is a leaf rule, including inside table operands.

The valuation is well defined. The literal heads and application arities are rigid and have disjoint tags. The overlap of 2 and 4 agrees by the shift equation. Confluence gives the same readings and the same children up to β at any displayed constructor. In particular the rule for a displayed h or g works in both directions, including undefinedness. Every valued term is a zero. At finite depth a valued term ends in a name or a saturated g.

**Replacement.** In any context a closed valued term can be replaced by another of the same value without changing the partial valuation. Mark it in a β display, ignoring steps inside it. Exterior steps replay by substitution because no mark can supply a binder. A surviving mark cannot sit in Ω, in a normal tag, at a bare h or at a proper partial g. None of these sites is closed and valued. Thus at a constructor it covers the whole result or lies inside an operand. In the former case use the given valuation and in the latter use induction on the valuation proof. At an infinite word replay all finite prefixes. If a mark occupies an entire suffix, it has the valuation of that suffix, by rigidity of the preceding letters. The new value there suffices by finitely many applications of 2. Otherwise all prefixes persist. Reverse the replacement for the converse.

## 3. A cut that gives the correct word

Allow β and any earlier extra contractions from closed valued terms to names of the same value, anywhere. In particular the names can only stutter. Take a finite join

    t →* R ←* W(t),                  d = |W| > 0.

**Endpoint test.** If the β depth of R is greater than d times the number of syntax nodes of R, then the pure β word of t is exactly W repeated forever.

First, no step increases depth. Indeed a display on the new side lifts to the old one. A new name cannot supply a binder, form part of an h, or cover a nonempty suffix of a displayed prefix. The remaining operand of the display retains its partial value by replacement. Conversely, if an extra step destroys a prefix, follow the old mark up to the lost display. Some surviving copy must cover an entire nonempty suffix. The result of the step therefore β-reduces to a shorter prefix ending in the replacement name. This is a **literal exit**, regardless of the old mark's depth.

If R has infinite depth, all its prefixes lift on both sides and the claim follows. Otherwise let its depth be s. Then W(t) has depth at least s+d. On that arm a strict decrease has occurred. A literal exit persists under further steps, possibly with a shorter prefix and a changed name. To see this, follow a mark to the literal exit. It cannot sit properly inside the terminal name or any letter. An intersecting change can therefore only replace a whole suffix by a name. Consequently R has a literal exit at s. By replacement both starting terms are valued. This last fact ensures a permanent terminal application even when t has finite depth and its last constructor is a g with divergent arguments.

**Restoring both arms.** Each starting term has a *pure β reduct* obtained from R by restoring selected literal name occurrences to closed valued terms of the corresponding values. Replay β outside annotations, copying or erasing them by substitution. Internal β at a name stutters. On contracting a new extra redex, record the entire previously restored subterm at the new name. It is closed and has the correct value by replacement. This proves restoration by induction. The endpoints thus have the same exterior, with possibly different contents at the names.

Suppose now the word of t deviates from W repeated forever. Index letters from zero. Stop before the first different letter, or at the end if finite, say at n. The corresponding stop on W(t) is at n+d. The first s letters on both restored terms agree, so n ≥ s. Otherwise W(t) would still have the expected letter at n. The second restoration extends the word past s.

Use the [unshared machine and lexical intervals](literal-exits.md#2-a-finite-path-through-a-divergent-computation), with the following precise stop. At empty stack take the first application whose operator, with the environment inlined, has no abstraction reduct. For an emission its operator is β-equal to the corresponding hᵢ. Enter its operand with empty stack and count one. Stop at that permanent application after the specified number of emissions, before entering either child. Thus we may stop at a mismatching h, a name, or a saturated g. Existence of these finite runs follows by weak head factorization to each displayed permanent application. The tests used to describe them need not be decidable.

* The readings of R and its two restorations coincide up to the literal terminal name of R. Indeed replacing closed zeros at the annotations preserves ability to expose a binder and agreement with Ω or each hᵢ in inlined operators. In the latter test use the fact that no mark fits in that literal term. No annotation can be entered with nonempty stack, since the oldest still pending argument would already have been a permanent push at empty stack. To extend past s in the second restoration the run must actually visit a name occurrence at s. Otherwise its terminal application would remain a stop with operator equal to Ω. At the visited site the two fillings are closed. Neither run can subsequently refer to an outside binding.
* For each visit keep its lexical parent. At a body or operator this is the preceding visit. For an operand it is the actual application visit that saved it, even when entry is via lookup. Along the path back from the stop, each right edge carries the interval between the parent's and child's emission counters. Other edges carry no increase. The intervals up to entry at the name are **the same** on the two readings. They partition [0,s] and their number is at most the right depth of that site in R.
* For two β reducts of the **same** source at the same stopping index, the intervals never cross. Here is the [noncrossing argument](exit-diamond.md#3-all-reducts-at-once) with this stop. A contracted β push, immediate pop and binding lookups are deleted, with the other visits paired by substitution. Permanence and tests of operator equality persist by β-invariance. On the selected lexical route this only refines the interval on the old operand, by the path to the substituted copy. All intervals from all reducts occur along the canonical weak head sequence down to the stop. At a permanent root restrict to the operand after the unit interval, or finish at a stop. Otherwise move the first weak head contraction forward by substitution. If it has not yet fired in the proposed reduct, perform it there too. The only interval potentially lost is that of its operand. Until this step that saving push and the selected entry have stayed paired through the internal work, so the lost interval already occurs at the source. Induction on the canonical steps and emissions proves the assertion. Those successive partitions refine one another.

The first d intervals of the second restoration are the literal unit edges of W. Delete them and subtract d from the remaining counts. We now compare two pure β reducts of t, **both stopping at n**. Any shared interval [a,b] of length greater than d would be past the initial unit edges. It would cross its translate [a−d,b−d], which is impossible. Hence

    s ≤ d · (right depth of the visited name in R) ≤ d |R|.

This proves the endpoint test. It puts no bound on the number of letters *inside* a restored name.

**Why a test on t fails.** In the six-element example take W to be two copies of the first letter and V just the second letter. Then W acts as the identity, but χ(W∞) and χ(V∞) differ. Put D = λu.V(u u), z = D D, L = λx.W(x), and t = Lᵐ z for m ≥ 1. Once z contracts to its selected name b for V∞, we have a join at W(Lᵐ⁻¹ b). On the right use W b →* b inside the innermost block. The word of t is infinite with a different tail, and the initial match can be arbitrarily long. The common depth is d m, with d unit edges and m−1 further edges of length d. The test on R avoids identifying two different names.

## 4. The effective rules and the count

Use a certificate S(t,L) on a closed term and an effectively given ultimately periodic sequence of data L. Its meaning is that after any pure β prefix of length q the remaining term has value L(q), including q=0 and the terminal q if finite. The extra steps of our calculus are

    hᵢ bₐ → b_{πᵢ(a)}
    gⱼ b₁′ … bᵣ′ → the named table result, when defined
    t → b_{L(0)} for S(t,L).

The primes in a row denote arbitrary names. A word acts as a closed operator by abstracting over the last input. Use these steps and β in arbitrary contexts, including under binders. Generate S by the following **least** rules.

* Include each name with its constant sequence. Close S forward under one step, keeping L.
* From S(hᵢ u,L) infer S(u,tail L).
* Given the join and strict display threshold in §3, include t with sequence q ↦ χ(shiftᵠ W∞).

All proofs are finite, including the earlier S proofs used in steps of the join. Checking the threshold needs only a witness for a sufficiently long pure β prefix, with no upper test on any depth. The rules are c.e. simultaneously. They are sound by induction on derivations. For forward closure, lift each prefix on the new side to the old side with the same value on the residual, as in §3. Stripping is immediate by putting the head back. The endpoint test uses only earlier sound steps. Thus every extra rule preserves the partial valuation. Recording suffix values avoids deciding which of the transformations are injective.

Each S term either has an infinite word or β-reduces to a word ending at a name. At introduction this follows from §3 or the name rule. Forward steps preserve literal exits, and a first decrease from infinite depth gives a literal exit. Stripping preserves both alternatives by rigidity.

**Confluence.** At nested extra redexes an outer S term stays certified with the same sequence. A literal row or h step has no inner nonidentity extra step. At a common root all results agree by soundness and single-valuedness. Disjoint steps commute. Thus the extra steps are strongly confluent. A β step inside an S term preserves its certificate, and inside a literal extra pattern it only stutters. At an exterior β step a closed extra redex cannot supply a binder. Substitute, copying or erasing it, and contract all surviving copies. This commutes peaks with at most one β step on the extra side. Tiling gives commutation of the finite closures, hence confluence together with β. Closedness of the additional redexes gives a λ-theory. Write ≈ for its conversion. Distinct names remain different. In particular the theory is consistent. Normal forms have no extra step and remain distinct.

**Exhaustion.** Call a term named if it is ≈ a name. If t ≈ W(t), take a join as in §3. A finite depth of R forces a literal exit by the strict decrease on the W(t) arm. It contracts to a name, so t is named. Equivalently, away from names all prefixes survive the path from W(t). Every length at R lifts back to t and increases by d on going around the join once more. An infinite depth at R supplies a finite threshold witness for S(t,L), again giving a name. Apply this argument to every positive power of W. The displayed table rules give the converse and the exact least periods.

**Preimages.** Every reduct of hᵢ x is hᵢ x′ with x →* x′, or a name bₐ with x →* b_c and πᵢ(c)=a. Indeed until a root step only the operand changes. At a root S step use its stripped certificate to reduce the operand, with the recorded value. Taking joins proves the image and cancellation assertions of §1. For a saturated g application, until the first root contraction only operands change. A bare saturated g never has a literal name exit or infinite word, so cannot use S at the root. The only possible root change uses its table. Hence a name can be reached precisely on a defined tuple of named arguments, even at a table that ignores some inputs.

**Signals.** For the identity table on at least two names a computable family of always fixed terms cannot select two names on disjoint recursively inseparable signals. Search the c.e. equality for a name. This uses actual exhaustion on the entire syntax in ≈. The impossibility persists with all desired finite table operations present.

## 5. What arbitrary closed λ-programs do on the data

A table polynomial is a finite expression as in §1, evaluated only if every required subexpression and table row is defined. For a closed M of arity m use the partial operation

    (a₁,…,aₘ) ↦ c   when   M b_{a₁} … b_{aₘ} ≈ b_c.

Its domain is c.e. If nonempty choose one successful input and a finite **semantic valuation** proof there. Follow the supplied names as marks in the pure β displays of this proof. They cannot supply a binder. At a named leaf either a whole supplied name is read, giving a projection, or no mark affects the leaf, giving a constant. At h and g, all surviving marks are inside operands. Recurse and apply the corresponding table. At an infinite leaf all finite prefixes replay on every tuple, so use its constant χ. By the two directions of valuation at a displayed constructor this produces a **single polynomial** giving the semantic valuation on all tuples, including matching undefinedness. Hence the actual partial operation is a restriction of that polynomial. This step alone does not show equality of the domains. An empty operation is a restriction of a constant.

To obtain all restrictions, first construct a closed term which gives a name exactly on a chosen equality. Fix one letter h, take Q = Ω Ω, and use literal templates with closed parameters x,y.

    Pₓ(v) = Q x v
    Dₓ    = λu v.h(u u (Pₓ(v)))
    Rᵧ    = λu.Pᵧ(u u)
    M(x,y) = Dₓ Dₓ (Rᵧ Rᵧ).

**Equality test.** If x ≈ y, replace y by x. The driver and state give the following join.

    M(x,x) →² h(Dₓ Dₓ (Pₓ(Rₓ Rₓ))) ← h(M(x,x)).

So by §4 and valuation its value is the name for χ(h∞). If x and y differ in ≈, then M(x,y) is **unnamed and has no period under any nonempty word**. In both cases it has infinite h prefixes.

Here is the exclusion. Fix two unequal classes X,Y of the completed theory. Use independent representatives of each indicated class at each site. Protect the β-classes of all displays

    U(D_X D_X (P_Xⁿ(P_Yˡ(R_Y R_Y)))),             n,l ≥ 0,

where U is any finite word of letters, including the empty word. Give a display integer n−|U|.

For pure β the state tail R_Y R_Y can grow the Y portion. It cannot change the length of the preceding X portion. For the driver with state v, allow pending forms generated by

    C[v] ::= D_X D_X v
           | h(C[P_X(v)])
           | (λw.h(C[P_X(w)])) v.

Use fresh w. This grammar records one occurrence of the state. A head step at the two halves gives the last production. Supplying the pending binder gives the middle one. The same description applies under any pending binder. Other reductions stay in closed parameters, in the state or at stuttering Ω. Pending supplies can always be completed, giving another display. Each newly exposed driver block has added one h and one X. At a common reduct completion is unambiguous. The exposed letters, a pending applied binder and the application with operator D_X D_X have different shapes. In the state, Q spines and the terminal two R halves are distinct. Count initial X entries until a Y entry or that terminal. The full quotient classes X and Y are disjoint. Thus the integer is well defined by β confluence. Prefixing any letter subtracts one.

No protected term is a literal name up to β. In a completed display a closed valued subterm outside the indicated parameters can only be an entire suffix at the outer letters, including the entire driver call. Such a suffix is protected. Indeed Q and its spines are unvalued, since the second Ω cannot be a normal tag. R_Y R_Y exposes such a spine, D_X D_X can reach a binder, and the interior control applications using local variables are open. This accounts also for the bare Ω and the letter heads.

For any earlier extra step whose redex is unprotected, replacing it by the prescribed name preserves protection and the integer in both directions. Mark the changed closed zero, follow a reduction to a completed display, and replay outside marks. Surviving marks are inside parameters by the preceding paragraph, since otherwise their own terms would be protected. Parameters keep their **completed** quotient classes by congruence. Reversing the argument uses that a name is unprotected. The literal table and letter redexes are unprotected by their finite depth.

Now induct on the S proofs. Forward closure cannot first produce a protected term. Stripping cannot do so since prefixing preserves protection. A new join on a protected t would preserve the integer from both sides even though the word changes it. Thus no S redex is protected. The induction does not assume any inequation that remains to be proved. X,Y were arbitrary classes conditional on being different in the final quotient. Thus all steps preserve the protected family and its integer. No name belongs to the family, and every nonempty word changes the integer. These give both exclusions, even when some data themselves are nonperiodic.

For any c.e. predicate on tuples of data, encode a tuple of names as an ordered Church tuple. Tuple projections reflect ≈. Use a fresh normal tag to distinguish the tuple code from a separate success code. Make a [normal-generator list](finite-without-return.md#2-normal-generators) linking the success code to the tagged tuples enumerated by the predicate. Include reflexive filler pairs. Its output at the supplied tuple agrees with its output at the success code in ≈ exactly for accepted tuples. Indeed [the list kernel over equations between zeros](passive-recursion.md#1-a-classifier-that-contracts-in-every-theory) applies to precisely our extra equations. Its equivalence adds only those listed pairs to ≈. A tagged tuple may for example be ⟨I,t⟩ and the success code ⟨K,I⟩ with K = λx y.x.

Apply M to those two outputs. Feed it as the second argument of the table for first projection, with the desired polynomial in the first argument. The preimage test in §4 requires **both** to be named, including when the first is already the default. This proves the restriction theorem. The same argument with tagged raw inputs realizes every c.e. ≈-saturated predicate on closed terms as namedness, or equivalently as periodicity under the fixed letter when using M alone.

## 6. An obstruction in pure β

Return now to **β alone**. Let J be any A123 normal-generator list implementing ≈ on closed inputs. Use all its c.e. pairs. Suppose a closed observer on two complete backward histories of an ordinary closed F returns J(t) and J(u), where t and u have different partial valuations of §2, including defined versus undefined. **A closed term injects all closed β-classes into the fixed classes of F.** In particular this applies to any two different names observed at periodic inputs. The same holds beneath a common finite stack of injective normal-generator lists.

Here is the proof. Use the family of [Depth observations §1](depth-observations.md#1-one-open-test). If it is not injective, form the theory Γ identifying all points on complete histories of F. Test a prescribed finite path of literal displays of the forms bₐ, hᵢ v or saturated gⱼ with arbitrary arguments, descending as specified at each step. Require a reduct giving the path. All three hypotheses of that result hold.

* A literal display persists on all further reducts by rigidity, giving β-invariance by confluence. Substitution preserves it.
* For perpendicularity use the [mask union proof](masked-returns.md#2-a-certificate-permitting-independent-fillings). A free hole head with any arguments cannot fit anywhere in required syntax. The only unrestricted positions are whole loose arguments. Thus on each axis the marks for its free hole can survive only there, and this persists on further reduction by rigidity. At a common reduct the union can be filled independently.
* The only redex in required syntax is the self-step at Ω. A pending seven-binder call of the cited family cannot fit there or in a normal tag. All surviving calls are in loose positions. Cutting finitely many generations beyond those in the display gives exactly the finite cut required in that lemma.

It follows that all the path tests agree across Γ. Their answers determine the partial valuation. They give all infinite words, including their exact phases, and every finite derivation using such leaves can be transported one constructor at a time. Thus Γ preserves valuation. So does ≈ by §2. By [the exact unapplied kernel in Γ](depth-observations.md#3-exact-kernels-through-generated-equations), Γ-equivalent list outputs require the inputs to agree in the least equivalence containing Γ and the listed pairs. That equivalence preserves the partial valuation, a contradiction. Additional injective lists cancel by the same result.

**Why a rigid representative alone would not suffice.** With the projection table, every named block contains a β-class for which neither of the [two singleton tests](literal-exits.md#5-a-block-obstruction-in-pure-β) works. Here are details to separate the two tests. Let T be a closed term every reduct of which can generate every closed term as a literal subterm. One explicit choice prints the sequence of all closed terms with infinite repetitions down an inert Q stream. At stage n use a program E(n) reducing **forward** to the indicated syntax, by computing its normal [bracket code](../research/claims/C003.md) and using the [forward decoder](../formal/FrontierResearch/Generator.lean). Guard E at a free Church index by replacing applications A B recursively with n I I A′ B′. Put

    B = λd n.Q E(n) (d d (s n)),                  T = B B 0,

with literal Church successor body s n = λu v.u(n u v). Outside the stutters B is normal. Complete the two head steps and normalize the successor to print one cell. These advances, fully developing earlier cells' contents at each advance, are cofinal by the [full-development argument](finite-without-return.md#cofinal-finite-forests). Hence from any reduct every later term can still be printed.

Put D = λd x.h(d d x) and Y = D D T. The β equation Y = h Y gives a name in ≈. Every reduct of Y can still reach a term containing a reduct of T, by completing any pending supplies. Each driver round uses the state once. Thus the projection-table expression g bₐ Y belongs to the block for a and every reduct can generate every closed term. The same property holds for every β-equivalent representative by confluence. No representative can be recurrent, since reducts with arbitrarily many literal h heads in the last argument keep them on every further reduction. A recurrent representative would have to contain arbitrarily many such heads. The path obstruction still applies to all these blocks.

**Boundary.** Equation (1) and complete tables, even on all powers simultaneously, do not suffice as premises for a proof with closed signals valid in the effective extensions above. At h itself pure β has infinitely many fixed classes by the [zero case](../formal/FrontierResearch/Address.lean#L321). The obstruction in §6 concerns the indicated list representation. It does not allow replacing an arbitrary observer by an inverse to an arbitrary encoder. The next test for a β construction is whether the common-endpoint cut still bounds a *first disagreement* if the closed operator can move a token instead of preserving a literal head. In that setting a disagreement can end at different argument positions on the two paths. The proof of §3 relies on a common actual storing position.
