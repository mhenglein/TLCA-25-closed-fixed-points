# Prescribing which fixed point choices agree

14 December 2026 · [A138](../research/approaches/A138.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7709008459) · [Extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7709219008) · [Review](../reviews/A138.md)

For example, one closed operator can give **exactly three** answers on the whole family of [A133 §3](bare-seed.md#3-a-finite-test-with-changing-arguments). Two come from

    Δ₁ = λx.f(x x),           D₁ = Δ₁ Δ₁,
    Δ₂ = λx y.f(x y x),       D₂ = Δ₂ Δ₂ Δ₂.

Every other choice in the family, up to β, gives the third answer. Here f stands for the operator to be supplied. These are two different ways to feed a program back to itself. In the second, after the first layer, the first argument becomes both operator and last argument. The second becomes first argument. Testing only the first two transfers would miss the last position.

The construction below does this for any positive finite count. More generally it prescribes an entire computably enumerable equivalence relation. There are always infinitely many further closed fixed classes. Thus the result concerns the choices specified below. The [original question](../research/problem.md) ranges over all closed solutions.

## 1. Precise statement

Work in finite λβ, with a free name f. A term T(f) is **productive** if it displays arbitrarily many successive unary f layers, meaning T →* fⁱ Tᵢ for every i. A **choice** satisfies M =β f M. A **presentation** consists of finite proofs

    M =β Yθ,                   Y →* fᵖ (Yσ),                  p ≥ 1.          (1)

Here Y may use f and finitely many further parameters. Both substitutions fix f. The values of σ can use all these variables, those of θ only f. Substitutions avoid capture. The family ℱ consists of choices admitting a presentation. Input certificates include the choice equation. We can enumerate ℱ by finite syntax and proofs. No bound is placed on p, the computation, changes to parameters or the initial conversion. Section 4 only needs (1) for the recognition test.

For every n ≥ 1 write

    Δₙ = λx₁ … xₙ.f(x₁ x₂ … xₙ x₁),       Dₙ = Δₙ Δₙ … Δₙ    (n+1 copies).

Thus Dₙ →ⁿ f Dₙ by consuming its arguments in order. A presentation with p = 1 suffices. Set a(M) = n if M =β Dₙ and a(M) = 0 if there is no such n. These alternatives are disjoint by §2.

**Theorem.** The number a(M) is computable on ℱ. For any computably enumerable equivalence R on the nonnegative integers one can construct a single closed [literal classifier](../research/claims/C021.md) C with

    M[C/f] =β N[C/f]     iff     a(M) R a(N)                     (M,N ∈ ℱ).   (2)

Every number is used. The default 0 is attained by Θ f where Θ = U U and U = λu v.v(u u v). The head steps give Θ f →² f(Θ f). At any application stop before f the last argument is f. For Dₙ the last argument at these stops is a reduct of Δₙ, hence an abstraction. Thus equality would require a common display f P with a smaller join P of Θ f and Dₙ. This contradicts minimality. A resulting answer on ℱ is absent from the list up to β exactly when its number is a positive singleton R-class.

The two stages of the proof are separate. First detect the choices in open syntax. Then prove the necessary distinctions are retained by this particular closed C. We do not apply the open label calculation after filling f. Lean checks the arithmetic and reconstruction from the recorded substitutions, the descent comparing two sets of closed terms, and the pending application tests. The label semantics, algorithm, transfer and list construction are ordinary proofs. The [review](../reviews/A138.md) gives the precise division.

## 2. What to read on two displayed nodes

Use [Lévy's labels, §2, pp. 3–4](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=3) as in [A133 §§1–2](bare-seed.md#1-reading-two-labels-per-layer). Initially give each node its own letter. A word is built from letters, concatenation and upper and lower brackets. At a redex with abstraction label l and application label u, append ↓[l] and the old variable label at each replacement root. Then append ↑[l] and u at the result root. This order also covers a body consisting of the bound variable. Each displayed layer f P has a pair of labels, on the application and on f. Count layers starting at 0. These labels do not depend on the chosen path, by labelled confluence and the fact that every reduction after that display takes place in P. This works independently at every finite depth.

The height of a word is its maximum bracket depth, zero for letters. The height of a bracket counts that bracket and its contents, ignoring any enclosing brackets. Fix d ≥ 0. A bracket is high if its height exceeds d. In a word inspect the high uppers reached **without entering any lower bracket**. Keep their nesting. Call the resulting ordered forest the upper forest. A chain of length zero is the empty forest. A high child cannot lie inside a low bracket. The row of a word is its top level, excluding all bracket contents.

**Test for n.** For some d and integer c, at every sufficiently late layer i require the following.

1. The upper forest on the two nodes is a single chain of length n, starting on the application. Write Lₙ,…,L₁ for the contents of those upper brackets from outside to inside. The rows of L₂ through Lₙ have no high lower. The height of L₁ is i+c.
2. In the row of L₁ take the last n+1 high lowers, newest (rightmost) first. There must be that many. For j = 1,…,n the jth has height i+c **including** the lower bracket. Its contents have upper forest a chain of length j−1. The next lower has height i+c−n and its contents have empty upper forest.

For every productive T these conditions are equivalent to T =β Dₙ. Moreover in the positive case they hold for all sufficiently large fixed thresholds d, with an appropriate c.

**Meeting the literal program.** Every finite reduct of Dₙ can be advanced to fᵐ Dₙ for some m. Use induction on the length of its path of single contractions. The empty path needs nothing. For a nonempty path the first step of Dₙ is forced since all arguments and the operator are normal. Expose the rest of the first n head steps as follows. At each stage the head redex has a stack of original normal arguments, including the one about to be used. Until it contracts, all other steps are inside the head abstraction's body. For example after one step at n = 2 the body already contains Δ₂ y Δ₂. If the head redex has not contracted by the endpoint, append its contraction there. Move it in front of the body steps. Here is the commuting square for one body step P → P′. The term (λx.P) Q goes via (λx.P′) Q to P′[x:=Q]. Contracting first gives P[x:=Q], which takes one step to the same P′[x:=Q]. Indeed at the contracted position in P write (λy.U) W with y fresh. That position is an application and the path to it does not cross a variable. After substitution it contains (λy.U[x:=Q]) (W[x:=Q]). The contractum there equals (U[y:=W])[x:=Q] by substitution composition, with the surrounding binders renamed fresh. This is also the [contractSub identity](../formal/FrontierResearch.lean#L93). Put the untouched outer arguments back. Iterate this square once per body step. The argument being substituted has no steps to duplicate. This gives the same endpoint or an extension, with no increase of the number of steps left after the chosen head step. After all n, the path left from f Dₙ is shorter than the original by at least the first step. It lies inside the argument, so induction finishes the proof.

**Necessity.** By confluence and the preceding argument the term under test reduces to fᵐ Dₙ. Choose d bounding every label at this finite meeting. Follow the deterministic head calculation from there. In each layer let h(t,0) be the height of the operator's first binder, and h(t,j) the root height of argument j, for j = 1,…,n. Use local time t from the meeting. The first binder name has no high upper in its upper forest. Each further binder name acquires the preceding upper bracket. The old labels of the remaining binders, spine applications, the two display nodes and bound variables are from the meeting. Indeed all new operators and arguments are copies of whole arguments. Only their root labels change. In particular a copy gets a lower, which hides its contents from the upper forest. The display application acquires the last upper.

The operator height grows by at least one per layer since its next value comes from the first argument with a bracket around the old operator name. After it exceeds d, the jth binder name has height h(t,0)+j−1. Its upper forest has length j−1. The row of that name for j ≥ 2 gains only an upper and bounded material. Reindexing after this finite prefix gives the exact equations

    h(t+1,r) = max(h(t,r+1), h(t,0)+r+1)     (0 ≤ r < n),
    h(t+1,n) = h(t+1,0).

The [height calculation](../formal/FrontierResearch/RotatingSeeds/Heights.lean) gives unit increments for h(t,0) from t ≥ n. Indeed start with equality of the last and first heights at every positive time. Transport the bound h(t,r+1) ≤ h(t,0)+r+1 one place to the left. The maximum then gives that exact upper bound at the next place, which is at most h(t+1,0)+r. This reaches position 1 after n−1 transfers. Returning to the original indices gives height i+c.

Trace the current operator backwards. Its latest bracket came from argument 1 at i−1. That argument came from argument 2 at i−2, and so on through argument n at i−n. The last slot was filled from argument 1 at i−n−1. For the first n, the bracket from time i−j has height (i−j)+c+j. The last has height (i−n−1)+c+1. All these brackets eventually exceed d. The bound variable labels appended after them add no high brackets. This proves the test, including n = 1. Since the lengths of the upper chains eventually distinguish every two n at a common large threshold, the Dₙ are pairwise inequivalent.

## 3. Why these marks force the program

**The active computation.** Perform d complete developments, each contracting all pre-existing redexes inside first. By the creation and residual argument in [A133 §2](bare-seed.md#2-why-the-labels-force-both-halves), every label now has height at most d and every remaining redex has abstraction name of height d. In every continuation each contracted abstraction therefore has name of height at least d. This uses the three creation cases and preservation of a residual's name. Now take only deterministic weak head steps to each successive f, continuing in its argument. This gives finite segments by productivity and [exact head factorization](../formal/FrontierResearch/WeakHead.lean#L284). It preserves the labels under test. No step is taken inside a binder.

The active spine consists of the applications on the leftmost path and the terminal variable or abstraction, excluding side arguments and binder bodies. At the start of each segment all upper forests are empty in the current term. During the segment every visible high upper is on that spine. To prove this, at a contraction the forests on the contracted application and abstraction move to the result root. The first is appended there and the second is enclosed in the single new high upper. The remaining spine nodes stay. All forests inside the body, the argument and other side branches were empty. New copies receive a lower around the old name, so no upper inside that lower is visible. Every bound occurrence still has its bounded label from the developments. Substitutions cannot introduce references captured by an enclosing binder. Thus the asserted property is maintained. At the display f P the whole P is off the spine and starts the next segment with empty forests.

This accounts for **exactly one** visible high upper per step of the segment. Each old occurrence is moved once, the new one records this step, and no extra one enters. Two incomparable occurrences stay incomparable. If one step's result is not the operator of the very next contraction, its new upper is not in that next abstraction name. It lies either on an outer application or on the application being contracted next. In both cases the two uppers are incomparable. If the segment ends immediately after a step below an outer application, its new upper cannot be on the display application.

Thus a single chain of length n on that application forces exactly n consecutive contractions. Each intermediate result is the abstraction used at the next step, and the last step is at the root. There are exactly n original arguments. The first abstraction already exists at the start. Each later one must come from the next original binder of the same body. If it came from an inserted argument, its root would receive a high lower before receiving the preceding upper. That high lower remains in the row of Lⱼ, contrary to the test for j ≥ 2. An application in the intervening body would not give the required immediate binder. Hence the states and steps are literally

    Aᵢ Bᵢ,₁ … Bᵢ,ₙ       with Aᵢ = λx₁ … xₙ.Mᵢ,
    Mᵢ[xⱼ := Bᵢ,ⱼ] = f (Aᵢ₊₁ Bᵢ₊₁,₁ … Bᵢ₊₁,ₙ).                           (3)

The substitutions on the left can be simultaneous. The Bᵢ,ⱼ have at most f free. The inner binders have fresh names and none occurs freely in the arguments.

**Roots of copies.** At each binder record its row of high lowers, newest first. Record on each such lower its height and the number 1 plus the length of the upper chain in its contents. Use a dummy positive type for earlier entries of other shapes. The test and the single-chain conclusion give height i+c+j−1 for the jth abstraction name. Indeed each successive name has just one high upper at top level, around the previous name, and no high lower. Consequently the new record for the jth substitution has type j and height i+c+j. After restricting to the late segments, these are the only new records.

Here is the precise source property in (3). At the start of a late step every pre-existing record of type j has height **strictly less** than i+c+j. Choose the start large enough to cover the finite heights present before the test first held continuously. Records from subsequent earlier steps satisfy this by their dates. Reset the time to zero there, increasing c accordingly to a positive natural number. A copy of argument j that is an abstraction gains exactly the record (j,i+c+j) before its previous history. Interior binder labels in that argument stay unchanged. A pre-existing binder of Mᵢ keeps its root label even when its body changes. The head binders that receive uppers are all consumed, and the final root is an application. Bound variable labels contribute no high lowers. Thus a new record at a binder reached from the output by application edges must be at the **whole substituted argument**. A proper part of a copied application only has earlier records.

[Shell](../formal/FrontierResearch/RotatingSeeds/Shell.lean) keeps just the binders reached by application edges, with raw bodies below them. [Origin.through and output](../formal/FrontierResearch/RotatingSeeds/Origin.lean) prove this source property by inversion of marked substitution. For example if the body is a single variable and its replacement supplies the entire output application, each of the requested proper positions in it has only earlier records. The same check is needed when a variable supplies a prefix of the next spine. Dropping interiors below a binder in this one-step argument loses no relevant position. At the next step read the actual labels again. The strict bound on all older records above applies also to newly exposed interiors.

**From labels to the marked equation.** To make the interface with [Trace.Steps](../formal/FrontierResearch/RotatingSeeds/Trace.lean#L27) explicit, open the n binders of Aᵢ at distinct names 1 through n and use a separate name for f. Define the shell of a term by preserving variables and applications, and at a binder retaining its recorded history and its entire unlabelled body. Use the fixed operation of reabstracting the n names in order for close. This gives op and range. The strict bound on every existing binder above, applied recursively on both children of an application and at the root of a binder, gives previous and args. For move, follow just the n contractions in (3). After those steps the shell of the output is exactly fill of the open body by the input argument shells, as follows.

* A free f keeps its shape. At xⱼ the inserted argument has no free name among the parameters, so later substitutions do not touch it. If its root is a binder, the bracket around Lⱼ is high and has height i+c+j. Its contents have exactly j−1 visible uppers in a chain. Hence the pair prepended to the newest-first history is exactly (j,i+c+j), with the old history unchanged after it. The appended bound-variable label contributes no high lowers. For an inserted application or variable the root label is discarded, and all retained descendants are those of the argument.
* Application children undergo the same calculation independently. A surviving binder of the old body keeps its history. Its interior undergoes ordinary capture-avoiding substitution with the substitution lifted over that binder. This is precisely the binder clause of fill.
* The only additional root labels in these n steps are on the consumed intermediate binders and on the final result root. That root is an application, so these updates do not alter any retained history. This completes the induction on the opened body. On the output side take the shell of f applied to the next row. It is exactly the application and row used in move, with the actual histories of the next state.

Finally at i = t+1+r the (r+1)st entry in the operator history for r < n is (r+1,t+1+r+c). At i = t+1+n the entry of index n, counted from zero, is (1,t+c+1). These are the two clauses of Readout. The shift of the time origin has already been incorporated into c.

**Recover the slots.** Number the operator 0 and the arguments 1,…,n. Write H(t,r,k) for entry k, starting at zero, in the history at slot r of state t. Use type 1 and height 0 as padding and for nonbinders. The following identity holds for 0 ≤ r ≤ n and all t,k.

    H(t+r,0,r+k) = H(t,r,k).

At r = 0 this is literal. Suppose it holds at r < n. The entry H(t+1,r,0) is H(t+1+r,0,r), which the test makes (r+1,t+1+r+c). Thus slot r at t+1 is a new copy from argument r+1 at t. Removing its latest record gives exactly the old history. This proves the identity for r+1. At r = n the extra entry of the test gives H(t+1,n,0) = (1,t+c+1), so the last slot also came from argument 1. See [Tracks.rotation](../formal/FrontierResearch/RotatingSeeds/Tracks.lean#L61). The types and heights are both needed in this reasoning.

In particular all n arguments are binders. Each of the n+1 slots is a direct substitution site in the body. The indicated positions force the argument of f in Mᵢ to be x₁ x₂ … xₙ x₁. The head is f itself, since substituting binders for variables cannot produce that variable head. This recovers Mᵢ exactly, even if several arguments happened to be identical. Every Aᵢ is Δₙ. Argument j moves to the operator in j more steps without changing its unlabelled term. Hence every Bᵢ,ⱼ is also Δₙ. This proves T =β Dₙ.

**Why the extra lower matters.** Replace Δ₂ by Q = λx y.f(x y y) and use Q Q Q. Each layer still takes two head steps. At d = 0, starting with bare letters, the operator height at layer i is i in both examples. For Δ₂ the first and second arguments at positive i have heights i+1 and i, and for Q they have heights i+1 and i+1. This follows at once by updating both output arguments from the second input for Q. At i ≥ 3 the newest three pairs (type,height) on the operator are

    Δ₂     (1,i)   (2,i)   (1,i−2)
    Q      (1,i)   (2,i)   (2,i−1).

The next operator always comes from the first argument, and that argument comes from the second. It is the preceding transfer to the last slot that differs. For every fixed d these same observations hold at sufficiently late i. Thus the first two tests alone would keep Q Q Q. The third rejects it.

[Spine](../formal/FrontierResearch/RotatingSeeds/Spine.lean) and [Forced](../formal/FrontierResearch/RotatingSeeds/Forced.lean) reconstruct the body and row. [Trace.recognized](../formal/FrontierResearch/RotatingSeeds/Trace.lean#L72) combines them with the mark inversion. Its hypotheses are the marked simultaneous substitution steps, old bounds and operator records. The identification of these data in labelled head reduction above is an ordinary argument.

## 4. A finite decision without a bound on the arity

Run the label calculation on Yθ of (1). Use the [finite substitution construction of A133 §3](bare-seed.md#3-a-finite-test-with-changing-arguments). At each of the p positions r = 0,…,p−1 there are two finite seed words. At layer i = pm+r the labels are obtained by m iterations of one letter substitution ρ on these seeds. The images of letters are nonempty bracketed words. To recall the reason, perform the open path once. Read the labels at the displayed nodes, then the labels on the corresponding nodes of Y in the remaining Yσ. The latter give the replacements, omitting free parameter occurrences. No parameter can be used as a contracted binder or other active node on this open path. Its filling can be left unreduced, and cannot enter those labels. The two label updates commute with replacing initial letters by words. Thus iterating the path gives exactly the claimed words. The conversion to M is used only to transfer the answer.

**Finding the only possible n.** Draw a finite graph on letters. Each occurrence of u in ρ(v) gives an edge from v to u weighted by its bracket depth there. The height of the iterate of a word is the maximum weight of a walk of the specified length starting at a letter occurrence, adding its initial depth. All weights are nonnegative. Call a bracket template growing if a letter inside can reach a positive weight cycle. Its height under iteration tends to infinity. The other bracket templates have a common computable bound by removing cycles. Use all bracket occurrences in the seeds and replacement words as templates.

Track occurrences of growing uppers outside all lowers. Such a bracket, once created, persists at its place in the nesting order. It eventually exceeds every fixed threshold. Every occurrence arises in the seeds or is created from a letter also outside all lowers. Use the graph restricted to those letter occurrences in the images, starting from those in the seeds. This restriction applies to visibility only. For growth the entire contents count, including material below lowers. Count each growing upper outside lowers in a replacement as one output from its letter. Infinitely many such outputs occur precisely if there is a cycle reachable from a seed with a path from that cycle to an output letter. Both connecting paths may have length zero. The cycle itself must be nonempty and may have weight zero. Each traversal and exit gives another birth time. In the other direction the relevant paths lie in a finite acyclic graph and can be counted with multiplicities. Include the initial occurrences.

An infinite count excludes every n. A finite count equals the eventual size of the upper forest for every sufficiently large d, since all other uppers have bounded heights. Thus all p counts must be the same positive integer n. Otherwise return 0. In this inference we use necessity for **all sufficiently large thresholds**, which was proved in §2.

**Testing that n.** We give details to avoid guessing a cutoff or assuming eventual growth of a particular last occurrence. We use Presburger arithmetic, the decidable first-order arithmetic of integers with addition, order and fixed constants. Integer variables can equivalently be represented by differences of naturals. We use [quantifier elimination with divisibility by fixed constants, Theorem 4](https://www.cs.cit.tum.de/fileadmin/w00cfj/tcs/2023ss/logic/14-decidable-theories.pdf#page=4).

* For each bracket template the height at age a, meaning the height after iterating the substitution a times in its contents, has an effective Presburger graph. Indeed the possible pairs (walk length, weight) for its finitely many starting positions are semilinear. One proof uses the [regular-language counting theorem, Theorem 1](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/SSMH-icalp04.pdf#page=4) on words of edges, then takes the two fixed linear combinations of edge counts and adds the starting depth. Include the template's own bracket in that depth. Every age has a finite nonempty set of possible values. Assert that a value occurs and no larger one occurs. Ties give the same height. The positions of the recorded brackets use word order and require no choice of a maximizing walk.
* With parameters i,c,d fixed during a calculation, give a word a finite summary. Keep its upper forest, with overflow past n vertices. At the root row and at each retained upper's inner row, keep the last n+1 high direct lowers in order, or all if fewer. For each kept lower record the two height tests against i+c and i+c−n, and its contents' upper forest up to n vertices. Record also the height test on the contents of each kept upper against i+c. No further rows below a lower are needed. Use the corresponding finite summary for each of the two words. All of §2 is readable from these summaries.
* Concatenation joins forests and clips the two lists of direct lowers at the root, leaving enclosed rows alone. For a bracket around a subexpression, its template and the current age supply the height tests, including whether it is high. A low bracket contributes nothing. A high lower contributes a single record with its contents' forest and hides that forest from the outer word. A high upper attaches its contents' forest and row below a new upper node. Overflow of a hidden forest must stay local to that record. In particular a lower later dropped from the recorded suffix cannot force rejection.
* Compute the vector of summaries of all ρᵃ(v), starting with the letters at age 0. To obtain age a+1, evaluate each fixed expression ρ(v) using the age-a vector at its letters and the age-a height tests at its own brackets. This is a finite-state update controlled by a fixed finite collection of Presburger predicates in a,i,c,d. At the end evaluate the two seeds at age m in the same way.

For clarity, the state after m updates is itself Presburger definable. Eliminate quantifiers in the controlling predicates. For fixed parameters each linear inequality in the running age changes truth at most once. Split equalities into two inequalities. There is a bounded number of intervals of integer ages on which all inequality truth values are constant. Guess the endpoints between 0 and m and the truth values in a formula, checking them throughout the intervals. The remaining congruences repeat with a fixed common modulus. On each interval guess the starting phase and the finite block of truth values, checking all used phases. Repeating a block iterates a function on a finite set, with computable preperiod and period. Its effect for any number of full blocks and any final remainder therefore has a Presburger description. Compose over the bounded number of intervals. This also covers m = 0 and short last intervals.

The final test asks for d ≥ 0, c and a cutoff such that for all m above the cutoff all p final summaries pass at i = pm+r. The coefficients p,n are now constants. Decide this sentence. On success return n and otherwise 0. This proves computability on ℱ, given a presentation or by first searching for one on the promise. The same decision works for any productive term with such an effective substitution rule for its late labels.

## 5. Early meetings after replacing f

For arbitrary literal parameters E,s,d,t₀ let C = λx.L(x) be the [C021 classifier](../research/claims/C021.md) and T* = T[C/f]. L is literal syntactic insertion into the output abstraction. Define

    Vₙ = λx₁ … xₙ.L(x₁ x₂ … xₙ x₁),       Bₙ = Vₙ Vₙ … Vₙ    (n+1 copies).

Use fresh variables on every insertion. Then Dₙ* →* Bₙ and Bₙ reaches L(Bₙ) by weak head steps. Thus Bₙ is fixed. We need the following fact **without any hypothesis about the list**.

**Application lemma.** If T is productive and T* and Bₙ have a common reduct which is an application, then T =β Dₙ.

First recall four facts about the head calculations.

* If T is productive and its first open head calculation reaches f T′, then T′ is productive. Also T =β Dₙ iff T′ =β Dₙ, since one can cancel the free head f in a common reduct and Dₙ →* f Dₙ. Productivity is invariant under β by confluence and permanence of displayed prefixes. The filled calculation reaches C T′* and then L(T′*). Every abstraction reduct of T* is reached from this very L(T′*) by exact factorization.
* C applied to two or more arguments never reaches a weak head normal form. The [stage blocks](../formal/FrontierResearch/Stages.lean#L231) repeat without using the payload as operator. Substitution for the free stage name and adding pending arguments preserve those steps. With zero or one argument C exposes a binder. Thus no f-head can become a variable head after filling f, also in a term with other free variables.
* If an open term U headed by a variable z other than f has some arguments, the head and arity persist when filling f. Conversely, if U* is convertible to z W₁ … Wₐ, the open weak head calculation of U reaches z U₁ … Uₐ with Uⱼ* =β Wⱼ. Indeed an infinite calculation or a binder would persist under filling, and the previous fact excludes head f. Now compare variable-headed terms by confluence. This includes a = 0. By repeating on the children one can lift a normal spine consisting entirely of variables other than f.
* If P has a free name z in every reduct, so does L(P). Moreover L(Q) =β L(P) implies Q =β P. For the first assertion, the stage and tail calculation retains a payload with a reduct of P in every reduct. A complete block puts it into an item, a pending binder puts it in the first item of the opened body, and at a visible position it lies under the free stage name. Items have no binder reduct, so tails split into the two children. For the second assertion follow that payload in a common reduct. The opposite source is Q or a closed literal end. The latter cannot supply z. This is the [open comparison of A032](../research/approaches/A032.md) with any finite list of fresh names. Keep them all different from the stage name and from every opened pending variable. The head blocks do not inspect P and the simultaneous induction on the two stage and tail endpoints uses no bound on the number of these names. In particular the same argument cancels L repeatedly when P is an iterated L around a variable-headed term.

**One full operator.** Suppose R has at most f free, R* =β Vₙ, and R U₁ … Uₙ is productive for some Uⱼ with at most f free. Then R =β Δₙ.

Apply R to n fresh variables z₁,…,zₙ. The filled result is convertible to L(z₁ z₂ … zₙ z₁). Thus the open head cannot be one of the z's. An infinite path would persist, and an abstraction would persist after substituting Uⱼ for zⱼ, contradicting productivity. The open calculation must reach f P with exactly one argument, since that head and its arity persist on substituting the U's. Cancel L by the last fact and lift the normal spine by the previous one. This gives P =β z₁ z₂ … zₙ z₁.

No η step is needed to conclude. Expose the leading binders of R one at a time, opening with these fresh names. If fewer than n are supplied before a free or opened variable is reached, that variable must be f. There can be just one argument pending, the final zₙ, and no earlier arguments to f. This would make P =β zₙ, impossible. Otherwise all n binders have been exposed and their opened body reduces to the claimed f expression. This proves the assertion by abstraction.

**A partially consumed call.** Factor a path from Bₙ to the common application in the lemma. It stops with some k < n arguments consumed, with m = n−k arguments still pending. Each is a reduct of Vₙ. The operator before those m arguments is a reduct of a binder Rₖ. For k = 0 take R₀ = Vₙ. For k > 0 its opened body, using the m remaining variables z₁,…,zₘ, is

    L(Vₙ … Vₙ z₁ … zₘ Vₙ)                 (k leading copies).

Reducing successively inside that payload gives in both cases

    Rₖ z₁ … zₘ  →*  Lᵏ⁺¹ (z₁ z₂ … zₘ Vₙ … Vₙ z₁)             (k copies).    (4)

To check the order, an n-argument call with first term Vₙ and remaining entries a₁,…,aₙ becomes L(a₁ a₂ … aₙ a₁). Each step moves the second term of the whole string to both front and end. For k > 0 the last of these k moves copied z₁. The initial L and the k new ones must all be kept.

On the T side use the open head prefix to f T′, filled as above. Factor the reduction to the same application. It cannot pass L(T′*). A stop earlier than C T′* is a filled open head redex with its argument stack. That final stop C T′* is itself the filling of f T′. A restricted suffix preserves the head abstraction and every application on the spine. The number of arguments before it is therefore exactly m on both sides. Thus for some open R,Q₁,…,Qₘ we have

    T →* R Q₁ … Qₘ,          R* =β Rₖ,           Qⱼ* =β Vₙ.

Each comparison follows by taking the very same children of the application endpoint. The equality for Rₖ does not require matching unreduced bodies literally. If R = f then m = 1. Apply both filled operators to z₁ and cancel the first L. The resulting equality would identify z₁ with Lᵏ of the final spine in (4). For k > 0 the latter has a binder, and for k = 0 the latter is z₁ z₁. Neither can meet the lone variable.

**Replay with variables held free.** Let τ send the fresh zⱼ to Qⱼ, keeping f fixed, and τ* send them to Qⱼ*. These variables occur in none of C,Vₙ,Qⱼ. For any open P in f and the z's,

    (Pτ)* = (P*)τ*,

by structural induction, renaming each binder fresh before the induction step. Moreover P →* U implies Pτ →* Uτ. For a single redex this is precisely the substitution composition square of §2, now for a simultaneous substitution. Iterating proves it regardless of how many copies are made or erased. Neither assertion tries to invert a reduction of Pτ.

Write Z = z₁ … zₘ Vₙ … Vₙ z₁, with k copies of Vₙ. Suppose P* =β Lˢ(Z) and Pτ is productive. Induct on s. For s > 0, an open variable head zⱼ would survive filling f and conflict with the outer binder. An infinite path or a binder would survive τ and conflict with productivity. Thus P reaches f U with one argument, since the arity survives τ. The displayed reduction replays on putting back the Q's. Hence Uτ is productive. Cancellation gives U* =β Lˢ⁻¹(Z), since z₁ persists through all reducts of the latter term. Apply induction to U **before** substituting τ.

For s = 0 the variable-head lifting fact gives a spine with head z₁, and matching arguments. Those opposite z₂,…,zₘ and the last z₁ reduce to exactly those variables, by the same fact at arity zero. Each of the k other arguments Pⱼ has Pⱼ* =β Vₙ with all z's still free. Therefore the conclusion of the induction is

    P =β fˢ (z₁ … zₘ P₁ … Pₖ z₁),           (Pⱼτ)* = (Pⱼ*)τ* =β Vₙ.

For the last equality, substitute τ* throughout a conversion to Vₙ, which contains none of the z's. This argument does not need any particular copy of Qⱼ to survive a filled reduction. Now take P = R z₁ … zₘ, s = k+1, and substitute τ into the open conclusion. Equation (4) supplies the hypothesis and Pτ is the productive term obtained from T. We get

    T =β fᵏ⁺¹ (S₁ S₂ … Sₙ S₁),                  Sⱼ* =β Vₙ for all j.

The first m terms are the Q's. The remaining k are P₁τ,…,Pₖτ. All S's have at most f free.

Finally the displayed inner application is productive. At rotation r use the cyclic order Sᵣ,…,Sₙ,S₁,…,Sᵣ₋₁ with its first term repeated at the end. The first term is applied to exactly n arguments. The full-operator argument gives Sᵣ =β Δₙ. Replacing this operator alone by Δₙ and consuming the n arguments gives one f and the next cyclic order with its own first term repeated. The new call is productive by cancellation and β-invariance. Starting at r = 1 and doing this n times gives every Sⱼ =β Δₙ, including when n = 1. Thus T =β fᵏ⁺¹ Dₙ =β Dₙ, proving the application lemma.

In particular Bₙ and Bⱼ for j ≠ n cannot meet at an application. Apply the lemma to T = Dⱼ using Dⱼ* →* Bⱼ and the distinctness in §2. This does not yet separate them at abstraction endpoints.

## 6. Programming the list

We distinguish **requests**, which are computed on codes, from the literal λ terms used to answer them. Produce a total sequence of ordered pairs of instructions as follows.

* A default instruction carries an open certified choice with number 0. For every such M request M against Θ f.
* For every pair of distinct R-related numbers request those two numbers. A positive number n uses the positive instruction n. A zero uses the default instruction Θ f.

Pad with the pair Θ f, Θ f. For example at each positive index test one finite record of a successful enumeration and the indicated computation. Return the padding on failure. This covers every request, including when there are only finitely many nontrivial pairs. Put the two instructions of pair k at indices 2k and 2k+1. Take Scott t₀ = λz g.z, s = λu z g.g u, tᵢ₊₁ = s tᵢ. Use a closed d sending t₂ₖ to t₂ₖ₊₁ and t₂ₖ₊₁ to itself up to β. One can count to a Church numeral by Scott recursion, compute 2⌊i/2⌋+1, and iterate s from t₀. Thus every literal link E tᵢ, E (d tᵢ) connects one requested pair or two answers to the same instruction. Both kinds of literal index K have Scott normal forms.

**The two parts of a reply.** For a proposed program e let Cₑ = λx.Lₑ(x) use this e and the other parameters just fixed. Bind the actual list by

    E = Θ (λe t.(H e t) (J e t)),                       C = C_E.            (5)

The templates below are finite. They use Cₑ or Lₑ by literal insertion with e as a variable. The first head steps of E give exactly λt.(H E t) (J E t). Require H e t to start by inspecting t, so it has no binder reduct at a free t. For example use t A (λu.A) with A the actual computation at e,t. On a Scott index it reaches A by head steps, and with a free index its head is that variable.

At a literal index K execute the total numerical calculation for the instruction. In the default case H E K reaches the literal identity I by weak head steps. Use one argument template for both instructions.

    J e t = Select t (N t Cₑ) (Emit e (Number t)),

where Select chooses the default or positive branch by head steps. On a default index it reaches (N K f)* without reducing inside that branch. Its open predecessor before the selection is

    Select K (N K f) (Emit E (Number K)),

with E inserted as a closed constant in the unused branch and f kept free only in the first branch. This entire predecessor is productive and β-equal to M with f free. Its filling is **literally J E K**. Thus one may apply §5 to every reduct of the default argument, even one reached before selection. N evaluates the finite open syntax by the S,K,f interpreter of [A133 §6](bare-seed.md#6-exactly-two-answers-on-a-family-of-choices). On invalid requests use the padding. All numerical tests are total on these indices. The selection at two fresh variables reduces to the selected variable by confluence and head factorization. Substituting the actual branches preserves that head path, so no evaluation inside an unselected branch is needed.

**Positive branch.** Write W = E K and J′ = J E K at an index for n. We need J′ =β Vₙ and the following literal weak head behavior on arbitrary arguments X₁,…,Xₙ.

    J′ X₁ … Xₙ   →*   L(X₁ X₂ … Xₙ X₁).

Use a positive numerical counter represented by Scott numerals, computed from the instruction. Emit first tests whether n = 1. If so it returns λx.Lₑ(x x). Otherwise it returns λx.G e (n−1) x x. The recursive calculation G e k u v, with k arguments still required, selects

    λx.Lₑ(v x u)                      if k = 1,
    λx.G e (k−1) u (v x)              if k > 1.

Use Θ for the recursion and do the test **before** returning the binder. Here u is the first argument and v is the partial application so far. Neither is evaluated. This gives the stated head behavior by induction. Doing the same computations under the binders yields J′ =β Vₙ. In particular the argument is not supplied with a quotation of E.

For a positive answer H E K builds J′ applied to n−1 copies of J′. For example start with accumulator J′ and repeat the operation v ↦ v J′ exactly n−1 times, passing the unevaluated application to a recursive loop and returning the accumulator at zero. The body of H contains the finite J template and uses the same expressions E,K after substitution. Thus this head path reaches the literal application before entering its operator. Its first abstraction has **another abstraction as body**, since just one argument remains to be supplied to Emit. For n = 1 this is λx.L(x x). For n > 1 it is the final branch of G. In either case the inner abstraction is the literal output binder. Set

    Y = J′ J′ … J′                 (n+1 copies).

Then W reaches Y and Y reaches L(Y) by weak head steps, and Y =β Bₙ. Every abstraction reduct of either W or Y is therefore reached from that L(Y). The same assertion for Bₙ uses L(Bₙ). For a default W the path goes through I (J E K), then J E K, then the literal output at the next productive specialization of §5. All literal ends are fixed.

## 7. Every positive application still meets a pending call

Say X delivers B if **every application reduct** of X has a common **application** reduct with B. Mere conversion allows the meeting to be a binder. Both requirements are necessary in the argument below.

For a positive instruction n, each of Bₙ,Y,W delivers Bₙ. This is immediate for Bₙ. For Y write it as P J′ with P consisting of n copies of J′. P is convertible to the prefix of n copies of Vₙ. Its head path reaches a binder whose body is a binder, as computed in §6. By factorization, an application reduct of P J′ must retain the final argument, since consuming it gives a binder. Thus it has the form P′ Q with P →* P′ and J′ →* Q. Join these two parts separately to the prefix and last argument of Bₙ. This gives the required application. The same proof applies to (H E K) (J E K), since the operator has the same first binder and the same conversion.

For W = E K itself there is also the case where K is still pending. Factor through the head path of E to λt.(H E t) (J E t). An early endpoint is E′ K′ with E →* E′ and K →* K′. Join E′ to that binder. The common binder body is necessarily h j, with H E t →* h and J E t →* j, since H E t at a free t has no binder reduct. Apply the joined binder to K′ and contract once. This gives the application h[t:=K′] j[t:=K′]. Its two parts are separately convertible to H E K and J E K. Join them to the prefix and last argument of Bₙ as before. This handles reductions under the unused branches and under the pending binder. See [Pending.deliver](../formal/FrontierResearch/RotatingSeeds/Pending.lean#L82).

For a **default** W, Bₙ and W have no common application reduct. Every application reduct of Bₙ has last argument a reduct of Vₙ by §5. On the W side consider the possible stops.

* Before K has been consumed the last argument is a reduct of K. Every reduct of K can continue to the Scott normal form with exactly two binders and a variable head after them. Vₙ itself starts with n+1 binders. Reduction preserves all of them. For n > 1 this already excludes the Scott form. For n = 1, open the two binders of V₁ at fresh names. The body is a literal stage. Its deterministic weak head computation repeats whole blocks forever, irrespective of the open payload x x. By exact factorization no reduct can expose a variable head or another binder. Thus the Scott form is impossible also at n = 1. This argument uses the body under the binders. Vₙ itself is already in weak head normal form.
* If J E K is still pending at the application with H E K, its reduct cannot equal a reduct of Vₙ either. Start with the **entire** open predecessor of §6, including the unused branch, and expose f T′ at its head. Filling gives a head path of J E K to C T′* and L(T′*). Any reduction to a binder must factor through that first binder, because the restricted suffix at every earlier application preserves the spine. The body of L(T′*) is a stage. Again no reduct can expose another binder. Hence every binder reduct has exactly one leading binder and is incompatible with the n+1 of Vₙ. Reductions inside the unused branch are included in this factorization. The body at issue never needs to have a variable head.
* After consumption by I the result is reached from J E K. Its open predecessor in §6 has number 0. The application lemma would give number n, a contradiction.

The two head paths to the binder of E and to I justify this division by [Pending.supply](../formal/FrontierResearch/RotatingSeeds/Pending.lean#L16). See [Colors.fallback](../formal/FrontierResearch/RotatingSeeds/Colors.lean). These separate tests for the literal list syntax avoid assuming that conversion preserves a pending stop.

## 8. Separation and counting

Choose a single R-class A of positive numbers which does not contain 0. Use two sets of closed terms. These are sets of actual expressions, without closing under β.

* On the left put Bₙ for every n in A and every associated Y and W of positive instructions in A.
* On the right put the Bₙ for positive n outside A, their Y and W, and all default W. Also include T* for every productive open T with T ≠β Dₙ for all n in A.

Every literal pair lies on one side by the choice of requests. Every term on the left is syntactically an application. There is no common application reduct across the two sides. Indeed from such a meeting first advance to a common application with Bₙ for n in A, by §7. If the right member has a positive index j outside A, advance the resulting application again, this time to one also reached from Bⱼ. It is still reached from Bₙ, contradicting §5. For the default W use the last part of §7. For T* use the application lemma directly.

In the notation of [Colors.Sides](../formal/FrontierResearch/RotatingSeeds/Colors.lean), take P and Q to be exactly the left and right sets. The pair check supplies pairs. For applications write Bₙ or Y as its n-term prefix applied to its last argument, and W as E K. In test take M = Bₙ, using reflexive delivery for Bₙ, Pending.pair for Y and Pending.deliver for W with h = H E t and j = J E t at a fresh t. For a right positive use N = Bⱼ and the same delivery facts. For a default end use Colors.fallback with the two last-argument exclusions of §7, and for any other right specialization use §5. These instantiate the two alternatives of test. Consequently no term belongs to both sides.

It remains to check the two Next conditions called left and right. Each side has the following property. If X on that side reduces to an abstraction U, then L(Z) →* U for some Z on the same side. For positive terms this was checked with Bₙ or Y in §6. For default W and productive specializations use the next open argument after exposing one f. It is productive and cannot equal any of the excluded Dₙ by cancellation. This is a property of the **given** endpoint U.

Suppose the two sides meet. Choose a smallest common reduct over both sets. It is an abstraction by the application test and closure of terms. Obtain one L from each side reducing to it. By [Links.extract](../formal/FrontierResearch/Links.lean#L188) their inputs are connected by a finite path through those inputs and literal ends. Each edge is a list pair, a join at a strictly smaller term, or a reversal of such an edge. The former stays on one side. So does the latter by minimality. The two endpoints cannot be on opposite sides. This contradiction is [Partition.avoid](../formal/FrontierResearch/RotatingSeeds/Partition.lean) and [Colors.distinct](../formal/FrontierResearch/RotatingSeeds/Colors.lean#L67). There is no need for a computable test for membership of A.

Every choice of positive number n specializes to Bₙ up to β. Every choice of number 0 is explicitly linked by the enumeration to Θ C. Since the linked terms are fixed, the equality of their images given by C021 implies equality of the terms themselves up to β. The same reasoning identifies any two prescribed R-related numbers. If the two numbers are unrelated, at least one of their classes excludes 0. Use it for A above, comparing the literal Bₙ or Θ C representatives. This proves (2). If A is a positive singleton, there is no instruction on the left since only distinct related numbers generated positive requests. The left still contains Bₙ. Its class is therefore unlisted. Conversely the padding lists the answer at 0, and a distinct related pair lists the answers at both numbers.

Consequently the set of positive n for which Bₙ is unlisted can be any set with computably enumerable complement. Join exactly that complement to 0 and leave the other numbers alone. This is sharp even for arbitrary literal parameters, since a listing witness consists of an index, an endpoint choice and a finite β-conversion from Bₙ.

For a prescribed finite count k ≥ 1, take the positive singletons 1 through k−1 and put all other numbers, including 0, together. For infinitely many answers one can simply use equality. One can also prescribe a nondecidable equivalence, for example identifying 0 with every positive machine index that eventually halts and leaving the others alone. Only the enumeration of the equivalence is needed to compile the list.

**Infinitely many other classes.** For each positive Y there is a head path to L(Y). Every W has a head path to L(Y) for such a Y or to L(T*) for a productive T. Every productive T* has the same property with a new productive argument. Thus the set S of all these terms, including every literal end, has the exact head property of [A136 §4.3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/2fceedca7c311bd328a31d1bd1c9cd1e139925d0/notes/inner-delay.md#4-what-happens-at-a-nearest-end). Apply [escapeChain](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/96ce68ce4cce9795fb46a859c8fb2217455b8570/formal/FrontierResearch/InnerDelay/Chain.lean#L31) at bound zero. This is an application of a theorem checked separately on the released A136 branch. It yields infinitely many fixed classes outside S, even outside **all** productive specializations whether presented or not. The same conclusion follows by the ordinary application comparison of [A133 §7](bare-seed.md#7-the-fixed-classes-missed-by-the-enumeration), adding the Y to the competitors since they have the same exact output property. This second proof needs no branch dependency.

## 9. The remaining problem

Deciding the positive choices on ℱ allows a prescribed equivalence on the answers. In particular an arbitrarily large finite collection of pairwise different unlisted fixed classes can coexist with just one further answer on ℱ. The construction leaves infinitely many other solutions. It cannot give a finite counterexample to [Q001](../research/questions/Q001.md).

**All productive inputs for the nondefault answers.** Fix C as in (2) and a number n outside the class of 0. Even for a productive T with no presentation or fixed point equation,

    T* =β Bₙ    iff    T =β Dⱼ for some positive j with j R n.

For the forward direction choose the class of n for A in §8. Every T missing the indicated Dⱼ gives a member of the right side, so its filling cannot meet Bₙ. Conversely use Dⱼ* →* Bⱼ and (2) for Dⱼ,Dₙ. Thus the untested choices cannot add any members to a nondefault answer. There is no analogous assertion here that they must give the default.

**Which other families admit the construction?** Let ℊ be any computably enumerable family of choices including Θ f and every Dₙ. The following are equivalent.

1. The number a(M) is computable on the promise M ∈ ℊ.
2. For every computably enumerable R we can effectively construct the classifier of (2) for ℊ, with the positive singleton and outside-class conclusions.
3. For some closed C, equality of M[C/f] and N[C/f] on ℊ means exactly equality of a(M) and a(N).

Indeed the only use of the finite presentation in §§5–8 was to enumerate the default instructions. In 1 we can do this by running the decision on the given enumeration, so 2 follows. Take equality for 2 ⇒ 3. Given 3, hardcode C and search simultaneously for a β-conversion of M[C/f] to Θ C or any Dₙ[C/f]. The representatives cover all possibilities by 3, and exactly one number can match. This decides 1 even though there are infinitely many representatives. In particular, to extend this conclusion to the family of all choices it would suffice to enumerate those equal to none of the Dₙ, since recognition of the positive cases is already a search for a conversion.

**A single unlisted input.** For an arbitrary literal classifier with Bₙ unlisted, the same proof as §8 gives

    T* =β Bₙ    iff    T =β Dₙ                                      (T productive).

Indeed take the single left term Bₙ and on the right all T* with T productive and T ≠β Dₙ. All application meetings are excluded by §5. At a binder the path of smaller joins may contain literal ends outside both sets. Follow it from the left vertex until the first vertex different from Bₙ. An edge to a literal end would give a conversion to a listed term, impossible. The only possible next vertex is the right input, by a smaller join, contradicting minimality. The reverse implication follows by filling f. Thus even finite total count with this unlisted class would make recognition of Dₙ decidable on **all** choices, by parallel search against finitely many fixed representatives as in [A133 §6](bare-seed.md#6-exactly-two-answers-on-a-family-of-choices).

Can one decide whether M equals any of the Dₙ, returning n or 0, on the sole promise M =β f M? The two labellings of [A031](../research/approaches/A031.md) need not directly provide the single substitution used in §4.
