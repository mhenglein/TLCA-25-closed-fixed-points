# Stationary pairs and the time needed to read a list entry

14 December 2026 · [A143](../research/approaches/A143.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7711759842) · [Stationary test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7711870938) · [Checks](../reviews/A143.md)

## 1. What the bound gives

Write = for β-conversion of closed finite terms, except for specified open expressions. Write →* for reduction including under binders. Use the literal [C021](../research/claims/C021.md) list classifier J with arbitrary closed parameters c = (E,s,d,t₀). The list at index n has ends E tₙ and E (d tₙ), where tₙ₊₁ = s tₙ. Put

    ⟨x,y⟩ = λw.w x y,       C x y = L(⟨x,y⟩),       k = C I I.

Here I is the identity, w is fresh, and L(M) means J's literal output abstraction with M already supplied. A closed program computes C by forming the pair and applying J. The distinction between an application and the actual abstraction matters for costs.

Consider the [shift of A124](two-coordinate.md#1-a-two-cycle-would-be-enough-for-three-classes-if-it-were-unique) sending ⟨x,y⟩ to ⟨y,C x y⟩. An unequal stationary pair for the simultaneous update

    x = C x y,       y = C y x,       x ≠ y                         (1)

gives a proper two-cycle of the shift. In [A127](diagonal-test.md) all pairs in the constructed histories change at each step. Here we obtain actual stationary pairs for a restricted list. We also prove a limitation for the full diagonal, where C z z = k for every closed z.

* Under the bound in §2 there are infinitely many solutions of (1). Every coordinate in the family differs from every other coordinate. In addition there are infinitely many solutions of z = C z z. So the shift itself already has infinitely many stationary classes.
* The bound can hold even if the list identifies the diagonals of **all solvable terms** and the diagonal of k. Here solvable means having a head normal form.
* With the full diagonal, even a separate **computable** budget for each index cannot suffice for the test in §6. The maximum cost up to index N eventually exceeds every total computable function of N. Any upper bound at all indices, supplied as an oracle, decides the halting problem with one query per program.

The first and third parts are compatible. The third concerns the cost of particular written representatives. It does not rule out a stationary pair for the full diagonal. Nor does it settle [the original fixed point counts](../research/problem.md).

## 2. Costs and sources

Write x ≼ᵢ y when some common reduct is reached from x within i parallel β rounds. The reduction from y has no bound. A round can contract any selection of existing redexes, inner ones first. It may idle. The parallel diamond, tiled into a rectangle, gives

    x ≼ᵢ y and y ≼ⱼ z   imply   x ≼ᵢ₊ⱼ z,
    x ≼ᵢ y and x →* u   imply   u ≼ᵢ y.

Write A(x) for the first abstraction on the deterministic weak head path from x, if it exists. This path contracts on the left spine until the first outer binder or a variable head. Every abstraction reduct of x is a reduct of A(x), by [exact factorization](../formal/FrontierResearch/InnerDelay/Paths.lean). Use

    price(x,M) ≤ i   iff   A(x) exists and A(x) ≼ᵢ L(M).

Thus the initial time to reach the first binder is free. A comparison x ≼ᵢ L(M) implies this price bound by confluence with an abstraction and the second rectangle rule. For any abstraction U, if U ≼ᵢ x and price(x,M) ≤ j, then U ≼ᵢ₊ⱼ L(M). Indeed their first common reduct is itself a binder and can be reached from A(x). See [Duo.pay](../formal/FrontierResearch/LateSources/Duo.lean).

A set S of actual closed terms, with no effectiveness requirement, must have the [source property](../formal/FrontierResearch/DiagonalTest/Steps.lean). Whenever an end reduces to a pair ⟨u,v⟩, there is a z in S with z →* u and z →* v. These paths can differ.

Here is the [bound](../formal/FrontierResearch/LateSources/Stationary.lean). Fix one b. For each z in S with z = C z z require some u,v with

    price(z,⟨u,v⟩) ≤ b,      and      if z = u = v then u belongs to S.    (2)

The membership in the conclusion is literal. No other z requires a price. A useful special case has a chosen representative of k in S and C z z = k for each member z. Then it suffices to use that representative for u and v for just the members z equal to k up to β. The proof is [Result.anchored](../formal/FrontierResearch/LateSources/Result.lean).

## 3. Putting a delay inside an abstraction

Take any expression B(x) with at most x free. For any natural number h we construct a closed abstraction X with

    X →* C X Y,      where Y is B(X).

Use the [A136 notation](inner-delay.md#2-the-open-argument). Write L(M) = λa.J₀(a M), so J₀ takes the entire payload including its open head. Write H(p) = λa.J₀(p a), with a fresh for p, and emit(r) = λv.v r. Put

    F = λp.emit(⟨H(p),B(H(p))⟩),
    P = Delay.point(h,F),       X = H(P).

These are actual templates. [Choice.make](../formal/FrontierResearch/LateSources/Choice.lean) factors the body through a writer taking H(p) as argument. Its forward reduction gives exactly the displayed result. The [delay](../formal/FrontierResearch/Directed/Delay.lean) gives P →* F P. Thus P a →* a ⟨X,Y⟩, proving the claim. Only the whole application P a is open at a.

**Cost deduction.** If X ≼ᵢ z and price(z,⟨u,v⟩) ≤ j, where j < h, there is an r < i with either

    X ≼ᵣ u and Y ≼ᵣ v,   or   X ≼ᵣ t and Y ≼ᵣ t for some t in S.          (3)

First use §2 to reach a comparison X ≼ᵢ₊ⱼ L(⟨u,v⟩). The open payload projection [Match.matchOpen](../formal/FrontierResearch/InnerDelay/Match.lean) gives a reduction from P a to a T in i+j rounds, allowing padding. Some M, either ⟨u,v⟩ or a literal end, reduces to T. By [Spend.spent](../formal/FrontierResearch/InnerDelay/Spend.lean) the first h rounds can be subtracted. Before those compulsory contractions are finished, the operator before the last a is an application with just one possible nonidle step. The remaining program still reduces to a ⟨X,Y⟩. Advance the left term for free, strip a and undo the lifting of the closed arguments. This gives ⟨X,Y⟩ ≼ᵣ M with r+h = i+j. Every reduct of a Church pair is a pair with the corresponding two reductions. If M is an end, use its source. This is [Duo.charge and step](../formal/FrontierResearch/LateSources/Duo.lean).

An earlier plan put the delay before the first abstraction of X. In that version the common reduct of X and z could still be an application. Replacing z by A(z) for free would then be unjustified. Keeping X an abstraction throughout repairs precisely that step.

**Excluding a source.** Assume h > b. If X = Y then no t in S can satisfy X ≼ᵢ t for any i. Otherwise take the least such i. We have t = X = Y = C t t, so (2) applies. Use (3) at t with j = b. Its second alternative contradicts minimality. Its first gives u = X and v = Y, hence t = u = v. By (2) the actual u is in S, again a contradiction.

**Excluding a fast competitor.** For every z,v with price(z,⟨z,v⟩) < h we have X ≠ z. Otherwise minimize i in X ≼ᵢ z, available by confluence. The first alternative in (3) lowers i. The second forces X = Y and a comparison with a source, already excluded. See [Stationary.source and separate](../formal/FrontierResearch/LateSources/Stationary.lean). There was no need to join the two independent reductions from one printed term at a prescribed cost.

## 4. Counting solutions

Choose an arbitrary sequence Bᵢ(x) of second coordinates, allowing repetitions. At each step take h larger than b, four, and the finitely many previous prices price(Xⱼ,⟨Xⱼ,Bⱼ(Xⱼ)⟩). The displayed forward reductions ensure finiteness. The new X differs from all earlier ones by §3. [Many.rules](../formal/FrontierResearch/LateSources/Many.lean) checks this simultaneous choice. In particular taking Bᵢ(x) = x always gives infinitely many stationary classes of the shift. Thus **no** set of sources satisfying (2) exists with the full diagonal, even without any effectiveness assumptions.

For unequal pairs take the same second coordinate rule everywhere. With Θ = D D and D = λu f.f (u u f), put

    B(x) = Θ (λy.J ⟨y,x⟩).

Here J is the closed unary classifier. Two head steps unfold Θ, one supplies y and one contracts J. So Y = B(X) reaches the literal C Y X in four rounds. [Programs.four](../formal/FrontierResearch/LateSources/Programs.lean) checks the raw term. Every X differs from **every** Y by the fast competitor argument. Finally, the source property and projection in [Steps.off](../formal/FrontierResearch/DiagonalTest/Steps.lean) imply that equality of two outputs at unequal inputs recovers both input classes. Equality of two Y terms therefore implies equality of their X terms and hence of their indices. This proves [Result.both](../formal/FrontierResearch/LateSources/Result.lean) in full.

### An infinite restricted list

Here is an ordinary application. Let H consist of all closed terms reducing to λa.λb.U or to λa.a U₁ … Uₘ for any m ≥ 0. This includes every closed term with a head normal form, and also terms such as λa.λb.Ω. Membership has a positive test by enumerating finite reductions. No L(M) belongs to H even up to β. Its open body has an infinite deterministic head computation, the repeating [stage block](../formal/FrontierResearch/Stages.lean). The two indicated body shapes instead stop. In detail each eight-step stage block ends at another stage, so a deterministic head path can never end at a binder or a variable head. Exact weak head factorization of a reduction to either shape would give just such a path, because a restricted suffix preserves the spine and head kind. Both shapes persist under further reduction, so confluence excludes conversion as well.

Use [A127 §5](diagonal-test.md#5-producing-the-programs) without the stopping test. At address zero print ⟨I,I⟩, at one print the diagonal of the actual application K = J ⟨I,I⟩, and at addresses n+2 print diagonals of terms enumerating H up to β. Make every partner address zero. For example decode candidate finite certificates of membership in H and default to I on failure. The selector's last branch returns the pair of two copies of the same decoder applied to the same raw address. As in A127, use the recursive enumerator argument e in the second branch to write the classifier application with enumerator e. After unfolding, this is literally K. Thus the printed sources can be taken to be I, K and those actual decoder applications, including before full reduction of the address. The [dispatch and source proof](../formal/FrontierResearch/DiagonalTest/List.lean) applies even when the unused branches have reduced.

Take S to consist of the actual terms I, K and the raw decoder calls from these addresses. Every member of H is represented up to β, since its finite witness has a code. Conversely every decoder call at a selected address is in H by confluence and preservation of the two target shapes. All sources have diagonal value k and K = k. Only the term K among the indicated sources can be equal to k. It has a finite price to C K K by confluence. Use K itself as the representative of the anchor in (2). This gives the bound. In fact C z z = k exactly for classes represented in H or by K. In the forward direction compare with the diagonal of I. A direct match gives z = I, and an end match gives z equal to a source by [Steps.read](../formal/FrontierResearch/DiagonalTest/Steps.lean). Realization gives the converse. This construction needs no test for nonsolvability.

## 5. A positive certificate of high cost

From now on the classifier parameters used for a **comparison target** can vary freely. Write L_d(M) for the literal output at parameters d. For any closed X define ρ(X) to be the least price for comparison with **any** L_d(M), or infinity if no such price exists. Thus ρ(X) is finite for X equal to k by confluence. It is a function of the representative, not generally of the class.

Call a term loose if it reduces to λa.V a. The final argument must be the bound variable itself. V can also contain a and can have any shape.

**Tail exclusion.** No L_d(M) is loose. Open its outside binder. In the [stage description](../formal/FrontierResearch/Stages.lean) the body is an application whose last argument reduces from a nonempty tail or the initial tail G₀. In a nonempty tail its first item cannot expose a binder, so the application persists. The initial tail either keeps an application or exposes a nonempty tail. This is true even at a pending binder of the stage. Thus the last argument remains an application and cannot be a. See [Tail.excludes](../formal/FrontierResearch/LateSources/Tail.lean).

The direction matters. The reverse reduction λa.(λv.J₀(v M)) a → L(M), with the stage template renamed to use v, is possible. Looseness is a property of forward paths. We never transport it from one representative to an arbitrary convertible term.

Write Dᵢ(U) for i successive complete developments. Each contracts all redexes present at the start of its round, inside first. Then

    U ≼ᵢ V   iff   V →* Dᵢ(U).

If the first round goes to P, then P reaches D₁(U) in one round by the triangle property. Fill the rectangle between this step and the remaining rounds, and induct. The converse uses the complete developments themselves. See [Probe.exactCost](../formal/FrontierResearch/LateSources/Probe.lean).

Use the following certificate for an actual term X and a natural number b.

    A(X) exists and D_b(A(X)) is loose.                              (4)

This is a positive test. Run the head computation, do the specified finite developments and search for a finite reduction to the displayed shape. If (4) holds, ρ(X) > b. Otherwise some literal output reduces to D_b(A(X)) and hence is loose. This excludes **all** common endpoints in the budget. One arbitrarily selected b-round path would not suffice. Even splitting b between comparison to another term and one step from that term's first binder cannot help, by §2. See [Cost.lower and through](../formal/FrontierResearch/LateSources/Cost.lean).

There are many terms for which (4) holds at every budget. A **zero** R is a closed term without an abstraction reduct. Put W(R) = λa.R a. If R is a zero, every reduct of W(R) has the form λa.V a. The application to a cannot contract, and reduction under weakening comes from reduction of R. Thus for any X = W(R), the first abstraction exists and any D_b(A(X)) can be joined with W(R). The common reduct has that final argument. This proves (4) by confluence. On the other hand if R is equal to a term K with a binder reduct, W(R) = K. Indeed reduce R to a binder λv.P equal to K and contract (λv.P) a under λa. This uses β alone. See [Probe.retained, reaches and target](../formal/FrontierResearch/LateSources/Probe.lean).

## 6. What the full diagonal forces

We use the following ordinary effective argument. The [Lean version](../formal/FrontierResearch/LateSources/Search.lean) checks the implication from the two explicit outcomes of a run. It does not implement an interpreter for the numerical search.

Take an effective enumeration of rows. Each row i gives a finite nonempty list of jobs (X,b), with b a natural number. It can also give other finite evidence. Require that for every zero R some row has **all** its X equal to W(R). Allow an extra positive condition on a row and the proposed W(R), provided a matching row satisfying it always exists for each zero. For instance, the row may need to exhibit actual reductions from a link end. Assume a computable target K(i) with a binder reduct at every row.

**Selection.** One can effectively obtain a row i in which all jobs have X = K(i) and all pass (4) at their assigned budgets. The conclusion includes the extra condition at the actual probe W(R) when required. The target can depend on i. There is no assertion that it is a prescribed syntax tree reached in a bounded time.

To prove this, construct a closed R whose computation searches for a row matching W(R), with the extra condition and certificates (4) for every job. Dovetail enumeration of the rows, conversions, witnesses for the condition and finite reductions. Fix a deterministic ordering of simultaneous successes. On success at i, R returns K(i). Without success R has no abstraction reduct.

Here are details of the implementation. Use natural number codes for finite syntax with bound indices. For a code e of T let r(e) be the code of T applied to the Church numeral for e, using a fixed default at invalid codes. Compute the code of W applied by syntactic insertion to this expression. Write a closed program T taking e and making the indicated searches on that computed code. Set e to the code of this T and R to T applied to its numeral. Thus r(e) is the exact syntax of R. The program never reads the syntax of an arbitrary λ argument.

For the waiting loop use Θ on a step function with the numerical input and a stage number. At stage n use a total numerical test of success by n steps of the search. On failure take the recursive call at n+1. On success compute the code of K(i) and use the [forward decoder](../formal/FrontierResearch/Generator.lean) on its compiled normal tree. These numerical operations use the machine step and encoder as in [A048 §2](../research/approaches/A048.md#2-arrange-the-list-after-running-the-procedure) and [A127 §5](diagonal-test.md#5-producing-the-programs). In particular the loop must have the claimed behavior on failure. With fresh variables for the Boolean branches a successful finite test reaches its selected variable by weak head steps. Confluence and exact head factorization give this since a restricted suffix cannot uncover a lone variable. Substitute the actual branches. Every failed stage now takes a nonempty weak head path to the next stage, with the numeral expressions allowed to be unreduced. Endless failure gives an infinite deterministic head path. Any binder reduct would require a finite head path to a binder, which is impossible. Merely specifying the partial function on successful computations would leave a gap here.

If there is no success then R is a zero. Coverage gives a row, and §5 gives all its certificates. Since the row is finite, these appear together at some finite stage. This contradiction forces a success. Now R = K(i), so W(R) = K(i) by the last β calculation of §5. The conversions and certificates already found are genuine finite proofs on the original syntax. This proves selection.

This argument allows any finite collection of effective changes of representatives. A partial procedure may replace a candidate by a finite nonempty list of equivalent terms with separate budgets, provided enough procedures halt to supply a whole matching row for each zero probe. Enumerate completed rows only. A procedure that waits for a proof of equality to k need not meet this requirement.

### Actual end reductions

Assume C z z = k for all closed z. For any X unequal to I the comparison C X X = C I I must exhibit an actual end M reducing to ⟨u,v⟩ with X →* u and X →* v. Indeed the [directed projection](../formal/FrontierResearch/Directed/Project.lean) gives a direct match with ⟨I,I⟩, impossible by pair recovery, or a match with an end. Apply this to W(R) for R a zero. It is unequal to I since its reducts have a final application under the binder and I is normal. Both u and v are already binders. This is [Cover.printed](../formal/FrontierResearch/LateSources/Cover.lean).

Enumerate the finite proofs of reductions from actual ends M to pairs ⟨u,v⟩ of binders. Give the row both u and v as jobs. This supplies the required coverage, regardless of repetitions, orientation of links or the implementation of E. Take K(i) = k. Selection gives a row with both coordinates in the class of k and both prices above the respective budgets. Now if Z reduces to either of these binders, A(Z) reduces to it by factorization. Advancing a source is free. Therefore Z cannot have a cheap price either. See [Entries.ancestor and sources](../formal/FrontierResearch/LateSources/Entries.lean).

In particular this applies to **every** common source for this pair, even if the source is chosen after seeing the row by a noncomputable rule. It also applies to the literal projections π₁ M and π₂ M, since they reduce to the respective components. A full list cannot avoid the result by changing its decoder or selecting one of many possible common sources. This proof uses only coverage on the zero probes and the literal output shape, without requiring an exact kernel off the diagonal.

## 7. Cost by list index

Here is a strengthening with the original numerical index, independent of the number of steps used to find a pair reduct. For each actual end M let

    p(M) = min(ρ(π₁ M), ρ(π₂ M))   if M = ⟨k,k⟩,
           0                        otherwise.

Use the literal projections π₁ M = M (λx y.x) and π₂ M = M (λx y.y). Let p(n) be the maximum of these two end costs at index n. This is always finite. In the first case each projection has class k and thus can compare with a literal output. The minimum gives a budget even the cheaper projection cannot beat.

**Halting test.** Every total function bounding p(n) from above decides the halting problem with one query per machine. Conversely the halting problem computes p itself. The same conclusions hold for its running maximum P(N) over n ≤ N. The queried bound is required to be total, even on indices with charge zero.

For a machine e on empty input construct Rₑ as in §6 with the following ordered waits.

1. Search for a reduction of an actual end M at n to a pair ⟨u,v⟩ of binders with u = W(Rₑ) and v = W(Rₑ). Record the first success in a fixed dovetailing.
2. Wait for e to halt. Let t be the number of machine steps used by e.
3. Wait for certificates (4) at budget t for both recorded binders. Then return k.

Use **one** loop of §6 for all three waits. At stage s simulate the ordered search from the start for s machine steps. The first witness, t and the binders are finite numerical data on the simulated tape. The test succeeds only if the last wait has finished. The only two branches are then the return of k and the recursive call at s+1. Thus an infinite wait at any one of the three places gives an infinite weak head path from the original Rₑ. In particular there is no intermediate return of the stored data under a binder.

The program is uniform in the finite machine description. Implement the first search on the exact code of Rₑ as above, with e written into the program before self-application. The first wait always ends. Otherwise Rₑ is a zero and §6 supplies the witness. Consequently the selected index n(e) is a total computable function, found by running the very same first search externally. Its computation need not be fast.

If e halts, the last wait also ends. Failure there would leave Rₑ a zero. The already recorded conversions and §5 would supply both certificates. Therefore Rₑ = k and the selected M is equal to ⟨k,k⟩. Each projection reduces to its recorded binder, so

    e halts in t steps    implies    p(n(e)) > t.                    (5)

No converse is claimed. Even if the other end at that index has a large cost, one query to an upper bound at n(e) gives a time by which e must have halted if it ever will. Simulate e through that time. The argument also works with a bound promised off a finite prefix by hardcoding actual upper bounds on the finitely many exceptions. This last reduction need not be uniform in a description of the exceptions.

Conversely, an oracle deciding halting decides every computably enumerable test by asking whether its search halts. Test M = ⟨k,k⟩ this way. If true, the predicate ρ(X) ≤ b for each projection is also computably enumerable. Search for the first abstraction, parameters d, input Y and a proof of comparison with L_d(Y). Only finitely many candidate b need to be tested successively since some b works. Take the indicated minima and maxima.

**Eventual growth.** For every total computable f, P(N) > f(N) at every sufficiently large N. Fix a binary universal machine with finite program descriptions permitting a fixed interpreter and a self-delimiting integer parameter in O(log(m+2)) bits for the integer m. Invalid descriptions can be treated as nonhalting. Define the computable, nondecreasing and unbounded function

    H(m) = max({m} ∪ {n(e) : length(e) ≤ m}).

Let T(m) be the greatest halting time among programs of length at most m, or zero if there are none. By (5), P(H(m)) > T(m) as soon as at least one program halts. For all sufficiently large m, a program of length at most m can compute max{f(j) : j ≤ H(m+1)} and then run longer than that number before halting. Its code needs only fixed algorithms and the integer m. Computing H uses only the first searches, already proved total for every description including this one. Thus T(m) eventually exceeds that maximum. For N ≥ H(0) take the largest m with H(m) ≤ N. Then N < H(m+1), and m tends to infinity with N. It follows that P(N) ≥ P(H(m)) > f(N) eventually.

This is an assertion about the running maximum. Individual indices may repeatedly have cost zero. Each wait in the proof describes an effective computation. The huge costs concern forward comparison in the λ calculus, not the running time of our external search.

## 8. Two applications of the cost calculation

**Other labels.** Replace k by any prescribed literal output K = L_d(T) in the definition of the end cost, in the successful return of §7 and in the projection comparison. The proof of coverage uses the original full diagonal throughout. It does not depend on K. Each projection in the class of K still has finite price. The conclusions of §7 thus hold separately for the diagonal of every chosen label, with halting as a common oracle for computing all these costs. For a finite collection, take the minimum of their running maxima. It still eventually exceeds any given total computable function, by taking the largest of the finitely many thresholds. This applies in particular to implementations of [C016](../research/claims/C016.md) by a literal J acting directly on pairs, including when additional transpositions are identified. It concerns the ends representing ⟨K,K⟩. It does not require the labels K to be list ends themselves and gives no exclusion of a retraction.

**Every attainable count.** A similar obstruction applies to testing the fixed equation itself, even with exactly one fixed class. Given any closed F take [C003](../research/claims/C003.md)'s normal G = λx a.a (x P Q), with the same number of fixed classes. For any computable sequence Zₙ covering every W(R) with R a zero up to β, define

    g(n) = least i with A(Zₙ) ≼ᵢ G Zₙ     if G Zₙ = Zₙ,
           0                              otherwise.

Every fixed input has a binder reduct by confluence with the contracted G application. Its price is finite. Again one query to any total upper bound on g decides halting, the halting oracle computes g, and the running maximum eventually exceeds every total computable function.

Indeed no G Z can reduce to λa.V a. To reach an outer binder it must contract the application of G, since G is normal. Its result and every further reduct have the shape λa.a U with U closed relative to a. In particular U cannot be the free name a in the opened body. Thus (4) still excludes comparison in b rounds, now even with G Z for arbitrary closed Z. As return value use K = (λx.G (x x))(λx.G (x x)), which is fixed and has a binder reduct. In the first wait of §7 simply find n with Zₙ = W(Rₑ). In the last wait require only (4) for Zₙ at the observed halting time. In particular **neither wait tests fixedness**. Suppose e has halted. If the certificate search ran forever, Rₑ would be a zero and Zₙ would be equal to W(Rₑ). By §5 this alone gives (4) at every budget, a contradiction. Only after establishing success do we use Rₑ = K and hence Zₙ = K. This makes Zₙ fixed. Its certificate now gives g(n) > t. The rest of §7 is unchanged, with fixedness in place of membership in one prescribed class. The calculation also works if the price uses the contracted G output throughout.

Thus even a list of representatives chosen by an algorithm to cover every closed class cannot give computable budgets for checking just its fixed members after this count-preserving change of operator. A list enumerating only certified fixed points has a different promise. The change of presentation is relevant. For example, with the identity, every term with an abstraction reduct compares from its first binder at cost zero to the identity applied to that term. In this example some fixed terms have no first binder at all.

**A direct version.** Suppose now that the enumeration covers all closed classes. The same result about g holds with the original F in place of G if, for x free, a finite reduction from F x reaches either

    λa.λb.U      or      λa.a U₁ … Uₘ.

Here m can be zero. Fix the reduction and let r be its length. On every closed Z the corresponding reduction from F Z costs at most r rounds by substitution. It ends at a term whose every reduct still has the indicated outer shape. Each fixed term has a binder reduct.

In the second shape choose l = m+1, and in the first take l = 1. Use Wₗ(R) = λa.R a … a with l arguments. If R is a zero, every reduct still ends in that suffix. Indeed no application on this spine can contract first. The innermost would need a binder reduct of R and any later one would first need an earlier contraction. Only R can change. For any X = Wₗ(R), confluence first gives A(X), then joins Dᵢ(A(X)) with Wₗ(R) for every i. The join retains the suffix.

In the first wait seek Zₙ = Wₗ(R) up to β. In the last wait seek reduction of D_{t+r}(A(Zₙ)) to an abstraction with that suffix, with any operator. If R remains a zero, such a reduction exists by the preceding argument. Choose the Curry fixed point K = (λx.F (x x))(λx.F (x x)). On success return

    λx₁ … xₗ.K x₁.

The last l−1 variables are unused. Then Wₗ(R) reduces to λa.K a and equals K by β since K has a binder reduct. Thus the recorded Zₙ is fixed. A comparison A(Zₙ) ≼ₜ F Zₙ would give a comparison at t+r with the displayed shape, by the right rectangle rule. That shape would then reduce to the certified suffix. This is impossible for a second binder or a variable head with fewer than l arguments. Hence (5) holds for g, and the oracle and growth proofs apply directly. If F has a head normal form headed by a later argument, contracting its application to x gives one of these two shapes. This sufficient test leaves other presentations untreated.

## 9. Scope

The [formal proof](../formal/FrontierResearch/LateSources/Result.lean) includes the stationary pair construction, the diagonal family and their incompatibility with a common bound on a full list. For the variable budgets it checks the shape, projection, certificate and selection implications with the run made explicit. The interpreter, its termination argument, the infinite restricted list, the extension to several waits, the oracle calculation and eventual growth are ordinary proofs.

The restricted list loses exactly the full coverage used to start the waiting argument. Conversely, the cost theorem for a full list gives no guarantee that a comparison of the two proposed programs would encounter a source with high cost. Can one force a cheaper source just for the reductions encountered in those comparisons, or rule out the encounter altogether? Neither a solution of (1) with the full diagonal nor a finite count greater than one in [Q001](../research/questions/Q001.md) follows here.
