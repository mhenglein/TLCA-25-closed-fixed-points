# Recognizing Curry's choice before and after a list classifier

14 December 2026 · [A133](../research/approaches/A133.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7706897904) · [Review](../reviews/A133.md)

Work with finite terms and β alone, with application associating to the left. A free letter f is held fixed during open conversions. Put

    Δ = λx.f(x x)               D = Δ Δ
    U = λx y.y(x x y)           Θ = U U.

Thus D → f D and Θ f →² f(Θ f). The first term is Curry's choice at f. They are different. The only reducts of D are fⁿ D. A reduction of Θ f reaching one of these cannot stop with the last argument f. By [exact head factorization](../formal/FrontierResearch/WeakHead.lean#L284) it must take the two steps first. The exposed f removes one layer from the alleged meeting. Descent on n excludes the meeting, including n = 0.

**Result.** There is a single closed combinator C taking **exactly two fixed values** on the following family of choices. For every M(f) with M =β f M and a finite presentation as in §3,

    M[C/f] =β D[C/f]     if M =β D,
    M[C/f] =β Θ C        otherwise.

The first fixed class is absent from the classifier list. The second contains every member of the tagged family in [A024](../research/approaches/A024.md#2-close-a-cycle) at period one. Arbitrary closed parameters can include C itself. The presentation permits a fixed positive block length, changing parameters at each block and a change of representative. We decide membership in the first case given a presentation. For the larger family of all choices, §6 gives an equivalence with a decision problem.

**Limit.** This C has infinitely many more closed fixed classes. Section 7 gives a separate family and shows why enumerating more choices of the same kind cannot remove it. Neither the presentation hypothesis nor the choice of a single free operation is part of [TLCA 25](../research/problem.md).

## Route and dependencies

1. The [original question here](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7706897904) concerns the term with no last tag. [A024](../research/approaches/A024.md) can obtain infinitely many classes when one of its tagged terms is unlisted. Test a possible extension by varying parameters at Curry's choice.
2. In the free case count bracket occurrences on the two displayed nodes of each layer. Check a converse by tracking which abstractions gain a new bracket. Use [A015](../research/approaches/A015.md#a-computable-certificate) and [A031](../research/approaches/A031.md) for presentations. An arbitrary symmetric proof only gives a relation between two labellings.
3. At a closed classifier first try to transport labels down a stored payload. This would require tracking a particular position in a join. Instead [compare both pending and exposed forms](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7707391700) using the open test x x inside the two halves.
4. To check the self-reference, let the comparisons include the list programs themselves. Check the full count separately by moving a recursive argument into the initial stage.

The [counter argument](../formal/FrontierResearch/BareSeed/Trace.lean) and [closed descent](../formal/FrontierResearch/BareSeed/Descent.lean) are kernel checked on the indicated hypotheses. The path arguments, decision algorithm and constructions here are ordinary proofs.

## 1. Reading two labels per layer

Call T **productive at f** if for every n it reduces to fⁿ Tₙ for some Tₙ. The final argument can change with n. Equivalently one can expose successive heads f with one argument by deterministic weak head steps, continuing in the argument. Indeed factor any reduction to the displayed shape. The restricted suffix preserves the head variable and number of arguments. Confluence and persistence of every displayed f show that the property is β-invariant. A finite proof T =β fᵖ T with p ≥ 1 implies productivity. For a productive T the first head calculation ends at f T′ with T′ productive. Also T =β D iff T′ =β D, by cancellation at f.

Use [Lévy's labelled calculus, §2, pp. 3-4](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=3) with the [project's convention](first-uses.md#3-reading-the-names-of-required-contractions). Start with distinct letters at every node. A label is a nonempty word of letters and bracketed words. There are upper and lower brackets ↑[ ] and ↓[ ]. At a contraction with abstraction label l and application label a,

* append ↓[l] and the old variable label at the root of each inserted argument,
* append ↑[l] and a to the root of the resulting body.

If both apply to the same root, use that order. Height is maximum nesting depth, zero for a string of letters. Fix d ≥ 0. Call an occurrence of a bracket high if **the bracket with its own contents** has height greater than d. Its enclosing brackets do not enter this test. At each layer j, starting with j = 0, read the labels of its application and its head f. These are intrinsic to the initial labelled term. Indeed compare any two finite paths displaying j+1 layers. Labelled confluence gives paths from their labelled endpoints to the same labelled term. At an f A the only possible reductions are in A, since f is a free variable. Their updates can touch the root of A but neither node outside it. Iterating through the first j+1 layers proves equality of their displayed labels, even when the two suffixes differ. This argument also identifies the displays along every calculation from a labelled reduct, keeping its inherited labels.

**Test.** For any productive T, the equality T =β D holds exactly when there exist d,b such that at every sufficiently late layer j the following conditions hold.

1. In the two labels together, at all nesting levels, exactly one upper bracket is high. It is at the top level of the application label.
2. Immediately inside this upper bracket, at least j−b of the top-level brackets are high lower brackets.

In condition 2 count occurrences in that row only. Two equal words in different places count separately.

**Necessity.** A common reduct with D is fⁿ D. Choose d at least the height of every label on that finite reduct. Continue contracting its only redex. In each copy of Δ the body in the open variable x is normal. Write lᵢ,rᵢ for the two abstraction labels at step i beyond this reduct. If uᵢ,vᵢ are the labels on the two x occurrences in the left half then

    lᵢ₊₁ = rᵢ ↓[lᵢ] uᵢ,              rᵢ₊₁ = rᵢ ↓[lᵢ] vᵢ.

All the interior labels of the halves are unchanged copies from the finite reduct. This includes uᵢ,vᵢ and the application x x. Thus the height of lᵢ tends to infinity and each new upper bracket on a displayed application encloses lᵢ. No high upper appears in that name or in any other part of the display. Each late step adds one high lower to the top row of the right name. The next left name has the same high count. This gives condition 2 after increasing b for the initial layers.

## 2. Why the labels force both halves

**Cutting off old contractions.** Perform d complete developments of T. A round selects all redexes present at its start. Contract them inside first, leaving any newly created redexes to the next round. At the end of round k every label has height ≤ k and every remaining redex has abstraction name of height exactly k.

Both assertions hold at k = 0 by the fresh letters. Suppose they hold at k. An originally selected redex that contracts still has its old name, of height k. The only new brackets enclose such names. All other updates just concatenate or copy, so the new height bound is k+1 even inside copied arguments. No residual of a selected redex survives this development. Every remaining redex was created during it or descends from one so created. In the [three creation cases, Lévy §2](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=4) the creator's name occurs bracketed in the new name. The residual of a redex keeps its name. Thus every remaining name has height at least k+1. This finishes the induction. Starting now at round d and allowing arbitrary single steps, residuals keep the lower bound d and any creation increases the height from its creator. This proves the required bound for the whole continuation.

This does not require normalizing erased arguments. For instance Δ′ = λx.(λu.f(x x)) Ω with u unused and Ω = (λx.x x)(λx.x x) gives Δ′ Δ′ =β D. The self-loop in Ω can continue indefinitely before erasure. Its redex after each complete round is newly created, even when the unlabelled syntax has stayed the same.

**Recording the head steps of one layer.** From now on do only deterministic weak head steps. Descend into the argument of each exposed unary f. Productivity and exact head factorization make each segment finite. The active spine consists of the application nodes down the left side and the terminal variable or abstraction, excluding the body and all side arguments.

First, at the start of every segment **no node** in the remaining term has a high upper at the top level of its label. At the beginning this follows from the bound d. Within a segment such top-level uppers occur only on the active spine. To see the induction step, write the spine as

    (λx.M) N A₁ … Aₖ.

The root label of λx.M can carry such an upper, but it goes into new brackets in the result. The old application label for (λx.M) N is appended at the result root, still on the spine. Neither M nor N nor the Aᵢ have a top-level high upper anywhere by the induction hypothesis. In particular substituting N cannot introduce one away from the spine. A copy may acquire the old abstraction name **inside** a lower bracket. At a display f U the entire U is off the spine. This gives the starting assertion for the next segment, including segments of length zero.

Second, assign distinct upper bracket occurrences on the current spine to all steps of this segment so far. Count occurrences at any nesting depth. Initially there are none assigned. At the next step every old spine node outside the contracted application persists. Occurrences on the redex application move to the appended application label. Those on the abstraction move into the new upper bracket on the result root. Use just this occurrence of the old abstraction name, regardless of copying into lower brackets elsewhere. Assign the new upper itself to the new step. These positions are distinct, including the new enclosing bracket and any assigned brackets inside it. No step outside this spine is taken. This gives an injection into high uppers on the two displayed nodes. No converse about arbitrary off-spine occurrences is needed.

Thus condition 1 implies at most one step. Zero steps would contradict the starting assertion because the test requires a top-level high upper. If the unique step had an exterior argument, the root of the exposed unary application would be an old application with unchanged label, again impossible. Thus this step is a root contraction.

Start a suffix where both conditions hold. Its terms have the form

    Pᵢ Qᵢ = (λx.Mᵢ) Qᵢ  →  f (Pᵢ₊₁ Qᵢ₊₁).

Each abstraction now carries a natural number, the count of high lower brackets at the top level of its label. At every step only a copied argument with a binder at its root gains a unit at that root. Indeed every **bound** variable occurrence still has its original label from the end of the complete developments, of height ≤ d. No step enters an abstraction, and no external insertion can introduce a variable bound by a surrounding binder. The replacement root can acquire a lower bracket from this substitution, followed by the label of that occurrence. The result root is an application. Here is the precise translation. Replace every λ node by a marked λ with its own count. Erase the labels of all variables and applications. If Qᵢ is a variable or application, its insertion adds no counter and leaves all its interior counters alone. If Qᵢ is an abstraction, append exactly one high lower at that root and keep all interior counts. This is bump in [Marks](../formal/FrontierResearch/BareSeed/Marks.lean#L30). The old label of each bound x adds zero high lowers. Descending into inner binders merely shifts the inserted terms. Thus induction on Mᵢ gives fill (slot Qᵢ) Mᵢ, and its translated result is exactly the application f (Pᵢ₊₁ Qᵢ₊₁). The upper on the application does not affect this translation. The consecutive marked triples (counter of Pᵢ, body Mᵢ, argument Qᵢ) satisfy [Growth.next](../formal/FrontierResearch/BareSeed/Growth.lean#L20). The number in condition 2 is the **operator** counter, since the unique high upper is the one created now. The argument counter is determined below, separately.

Write sᵢ for the largest counter anywhere in Pᵢ Qᵢ. The displayed upper contains precisely the operator name, so after reindexing, i ≤ sᵢ+b. Also sᵢ₊₁ ≤ sᵢ+1. Thus sᵢ+b−i is a nonincreasing natural number and eventually constant. From some m onward every step raises the maximum. The [growth proof](../formal/FrontierResearch/BareSeed/Growth.lean) shows Qᵢ must be an abstraction at the old maximum once it is positive, and Qᵢ₊₁ must be a copy of Qᵢ. Erasing counters gives the same term Q thereafter.

Every binder with counter greater than sₘ then has underlying term Q, with the usual shift below extra binders. Start with the vacuous assertion at m. The only new large root is a copy of Q. Already large abstractions survive substitution as the same term because the enclosed copy was shifted past the binder being replaced. The [origin invariant](../formal/FrontierResearch/BareSeed/Origin.lean) also keeps track of their interiors. Condition 2 puts Pᵢ above sₘ for all sufficiently large i. Thus Q Q contracts in one root step to f (Q Q).

This forces Q = Δ. Writing Q = λx.M, substitution in M produces f (Q Q). Neither application nor the head f can come from inserting the abstraction Q. Each final Q must come from x, since a proper part of Q is too small to produce Q without an insertion, and inserting Q strictly inside it produces more than Q. See [Half.uniquely](../formal/FrontierResearch/BareSeed/Half.lean#L63) and [Trace.forced](../formal/FrontierResearch/BareSeed/Trace.lean#L53). The original T thus reduces to fʲ D and is convertible to D.

**Parameters.** If T(f,z) is productive with z free, filling z by any term cannot change the two displayed labels at any layer. Follow the open head calculations. A filled occurrence is never used at the head, even to obtain an intermediate abstraction, and cannot supply a displayed node. Its internal labels therefore do not contribute. Formally maintain marked fillings through each substitution, using fresh binders. A mark copies or disappears as an argument, and can only reach the head if the open path queries z. This proves

    T(f,U) =β D for some U    iff    T(f,z) =β D.

The same holds for several parameters at once. In particular the arbitrary-tag method cannot vary an open productive term through D.

## 3. A finite test with changing arguments

Here is the finite presentation used above, in the free-head version of [A015](../research/approaches/A015.md#a-computable-certificate). Give finite proofs

    M =β Yθ,                     Y →* fᵖ (Yσ),                  p ≥ 1,      (1)

where Y has free variables among f and a finite parameter list. Both substitutions keep f. The values of σ use those variables and θ may use f. Parameters and binders are distinct. We ask whether M =β D. For this test we do not need a separate proof of M =β f M. The latter is required when counting fixed choices.

**Label rule.** Perform the second path once with separate letters for all nodes of Y. Use the output pairs of words at the p displayed layers as seeds. For each node of Y other than a free parameter occurrence, read its label in the tail Yσ. This defines one word substitution ρ on the retained letters, including those of f. No discarded letter occurs in these words or in a display. A free parameter cannot supply a binder, contracted application or bound variable occurrence along the specified open path. Its letter stays on that occurrence until erased or copied. A displayed head f is distinct from every parameter. The path can erase nodes of the old Y. Yet ρ is non-erasing as a word substitution. Its value at a retained position is the label of the **new** node in that position, which is always a nonempty word. The same restriction to nonempty words applies to τ below.

Consequently the display in block n ≥ 0 is given by ρⁿ on the seeds. Indeed repeat the open path after filling the parameters, without reducing the inserted terms. The two label updates commute with replacing letters by words. The invariant at the unfilled nodes of the next copy of Y follows by substitution. The fillings may acquire different internal labels in different copies. This never affects the invariant. This calculation also applies to Yθ. A finite conversion to M is used only to transfer equality to D. In particular an occurrence of f in a filling has its own initial letter, even when the displayed head uses the same variable name.

More generally the following algorithm works whenever the actual labels of a productive term, from some layer onward, are given by these finite blocks. For example, in the notation of [A031 §1](../research/approaches/A031.md#1-what-every-proof-supplies), suppose a letter-to-word substitution τ on the letters of X satisfies τ(Aᵢ) = Dᵢ for every node of the common U. Then the layer words of X satisfy the recurrence with ρ = τ and p = 1. This follows by substituting in A(wₖ₊₁) = D(wₖ). A relation between arrays of numerical heights alone would not give this word identity.

**Which brackets grow?** Make a directed multigraph on letters. Draw an edge from v to each occurrence of u in ρ(v), weighted by the number of brackets enclosing that occurrence. The words are nonempty, with no empty bracket contents. Under iteration the greatest depth of a letter is the greatest weight of a walk, including the starting depth. A letter has unbounded heights exactly if it can reach a cycle of positive weight. Without such a cycle, removing repeated vertices loses no weight. All of these properties are decidable in a finite graph.

A bracket in a seed or in a replacement word **grows** if its contents include a letter reaching such a cycle. The height of the bracket including its evolving contents is then unbounded. Heights never decrease. Every other bracket stays below a computable common bound, by the simple path estimate over the finite templates. Each bracket in any iterate is an old bracket or was created at some substitution, so these cases exhaust all brackets.

Fix one of the p layer positions. We must have exactly one growing upper bracket in the two words over the whole sequence of iterations, at top level in the application. Brackets persist. Thus two growing ones eventually violate condition 1 for every d. With zero growing uppers their heights would be uniformly bounded. This contradicts the unbounded upper heights at every late position in the calculation for D in §1. Here necessity uses equality to D directly, since the width of a row alone does not bound its height. Conversely one growing upper in the indicated position gives condition 1 for every sufficiently large fixed d and all late blocks.

This test is finite. Count growing upper brackets already present and new ones born from each letter, capping all counts at two. Track whether a growing upper lies in the wrong word or below any bracket. For births, track the multiplicities of letters in each word separately at depth zero and positive depth, also capped at two. Along an old bracket's history its enclosing brackets persist. New brackets at a letter position are read directly from that letter's replacement. Nonnegative addition and multiplication commute with capping at two if the result is capped too. The finite state repeats. Reject at a wrong position, a second growing upper or permanent absence. On success locate the first occurrence by finite expansion.

**Counting the immediate lower brackets.** From that occurrence onwards consider the contents of the growing upper. Let g(n) count its growing immediate lower brackets at block n. At every sufficiently large d there is an r such that the number h(n) of actual high immediate lowers obeys

    g(n−r) ≤ h(n) ≤ g(n)                                      (2)

for all late n. Choose d above all bounded heights. There are finitely many growing bracket templates. Choose r so that r iterations suffice to exceed d for each. Old brackets retain their parent. This proves (2).

If the term equals D, §1 gives h(n) = pn + O(1) after also taking d above the heights of the initial join. Hence g(n) = pn + O(1). Conversely this last condition at every position gives condition 2 of §1 by (2), with one b for the finite set of positions. Thus it suffices to decide this exact growth condition.

Count the letters directly in that row, outside any child brackets. In the next block a letter v produces the top-level letters of ρ(v) and contributes as output the number of growing top-level lowers in ρ(v). Existing brackets survive and cannot send a letter out into the row. Consequently g(n+1)−g(n) is the total output of the current multiset of letters.

Restrict the directed multigraph of this row to vertices reachable from the initial multiset that can reach a positive output, allowing paths of length zero. Retain parallel edges. Test the following two failures.

* A strongly connected component with a cycle is not a simple directed cycle, counting edge multiplicity. There is a vertex with two different internal outgoing edges. Complete the edges to return walks and repeat each to the same positive length. Concatenating these choices gives unboundedly many paths of the same length along a sequence of lengths.
* Two different cyclic components occur along one path. Take loops in the two components at vertices of this path, repeat to a common positive length and distribute an arbitrary number of such blocks between the two loops. The different times of leaving the first component distinguish the paths.

In either case append a fixed continuation to a positive output and prepend a fixed initial path. The increments of g are unbounded, contradicting g(n) = pn + O(1). Otherwise a path has only finitely many possibilities for the parts outside a cycle, the entry and exit vertices and the edges leaving the cycle. Once those are chosen, the length determines how many times it circles. Hence the vector of multiplicities is bounded. Iterate the exact vector without capping until it repeats, including the empty case. Check that total output over its period equals p times the period length. This is necessary and sufficient for the required growth. Run the calculation at all p positions.

**Scope.** These are finite algorithms on the given presentations. They supply a partial classifier on syntax by searching for (1). The letter substitution condition after (1) is another checkable witness. No proof here produces such witnesses for every symmetric equation M =β f M.

## 4. Two tests on the literal classifier

Take arbitrary closed E,s,d,t₀ and the [C021](../research/claims/C021.md) classifier C = λx.L(x). Its list ends are E tᵢ, E (d tᵢ) where tᵢ₊₁ = s tᵢ. Use the literal output abstraction L(X), with X inserted directly. Define

    V = λx.L(x x),          B = V V,          T* = T[C/f].

In particular B → L(B), so B is fixed, and D* →* B by reducing inside the two abstractions. Say B is unlisted if it is not convertible to any literal end. Here and in the following sections T has no other free variable unless indicated.

**Open input.** For fresh x and any U with at most x free,

    L(U) =β L(x x)     implies     U =β x x.                      (3)

This is the [open-payload argument of A032](../research/approaches/A032.md) applied directly to [Payload.shorten](../formal/FrontierResearch/Payload.lean#L156). Keep x distinct from the free stage name a and from names exposed in pending bodies. The stage calculation uses a M as an argument and never examines M. Hence it holds with M open in x, using fresh binders throughout. At a common reduct trace the designated input x x on one side. A complete block moves it to the first item in the tail. Items cannot expose a binder, so applied items compare their children independently. In a pair of pending operators, open the binders with the same fresh name and continue in the smaller body. An exposed operator and a pending one have different root constructors. In a pair of visible positions, the matching payload must reduce to x x, since x x is normal and a is free. The possible sources are U and the closed literal ends. A closed source cannot reach x x. This gives (3). These are the cases of the closed comparison with x kept free, including where a final tail first exposes an extra item. Applying a putative equality C =β V to x would give L(x) =β L(x x), contradicting (3).

**Lifting the normal result.** If U has free variables among f,x and U* =β x x then U →* x x. In fact C with any number of arguments never exposes a variable head. With zero arguments it is a binder and with one it exposes L. With two the body is a stage with the stage name filled by the second argument. Its weak head blocks continue forever. The [literal head steps](../formal/FrontierResearch/Stages.lean#L231) use the supplied payload only as an argument, so filling the name and adding further arguments preserves every one of these steps. This also applies to open arguments.

By confluence U* reduces to x x. Run weak head reduction before filling f. A head f is impossible by the last paragraph. A binder or an infinite sequence of steps would persist under the filling. Thus the calculation reaches head x with exactly one argument, say x W, and W* reduces to x by exact factorization. The same argument with zero arguments yields W →* x. This proof concerns uses at the head. Extra occurrences of f inside erased material need no replacement rule.

**One half.** Suppose P(f,x) satisfies P* =β L(x x), and P[x:=Q(f)] is productive at f for some Q. The open weak head calculation of P cannot reach head x since this would persist at P*. A binder would survive substitution of Q and contradict productivity. Infinite open steps would also persist. It must reach f U, with exactly one argument since the arity persists after substituting Q. Now L(U*) =β L(x x). The arity here cannot be zero or greater than one because every visible f survives with its full argument list. By (3) and lifting, U =β x x. Thus P =β f(x x).

## 5. Detecting a meeting before the first layer

**Pending application.** If T is productive at f and T* reduces to V₁ V₂ with V →* V₁ and V →* V₂, then T =β D.

To prove this, follow the open head path of T to f T′. On filling f this gives a head path to C (T′*) and then to L(T′*). Every step before reaching the open f remains on the head spine after filling. The first abstraction cannot be passed by a weak head step. By [factorization](../formal/FrontierResearch/WeakHead.lean#L284) a reduct V₁ V₂ must come from a stop before that abstraction followed by reductions restricted to the spine arguments and the head body. Both V₁,V₂ are abstractions. Stopping at C (T′*) would imply C =β V₁ =β V, already excluded.

At an earlier stop there is an open head redex. There can be no additional arguments since the operator of V₁ V₂ is a binder. Thus the stop in the open calculation is precisely (λx.P) Q with x fresh for Q and C. We have

    λx.P* →* V₁,       Q* →* V₂.

In particular P* =β L(x x) by opening the binder. The next open term P[x:=Q] is productive by β-invariance from T. Apply the one-half argument of §4. We obtain P =β f(x x), so T =β f(Q Q) and Q Q is productive.

The weak head path of Q must reach a binder. An infinite path would persist with the extra Q pending. Head f with a positive number of arguments would give at least two in Q Q. A bare f would give Q* =β C, contradicting Q* =β V. There are no other free names. Write the binder as λx.P′. Again P′* =β L(x x) by confluence at V and opening the two abstractions, and P′[x:=Q] is productive by the reduction of Q Q. The same one-half argument gives Q =β Δ. Hence T =β f D =β D.

**General descent.** Call a set S of closed expressions suitable if

1. every literal end is in S or is known inequivalent to B,
2. no member of S has a reduct V₁ V₂ as above,
3. whenever X in S reduces to an abstraction W, there is a Y in S with L(Y) →* W, at that exact endpoint.

Then B is unlisted and no member of S equals B up to β. The proof is [Descent.avoid and unlisted](../formal/FrontierResearch/BareSeed/Descent.lean#L60). Consider a smallest common reduct R of B and a member of S. The pending case is excluded by 2. Otherwise B exposes L(B) at the first step, so R is a binder and 3 supplies the two sources L(B),L(Y). Use [C021](../research/claims/C021.md) at R. Give literal B weight one and the other sources weight zero. Condition 2 excludes even literal B among members. Every listed pair thus preserves weight by 1. Any smaller join between these sources preserves weight by minimality or the given inequivalence. The [weight theorem](../formal/FrontierResearch/Links.lean#L140) would give equal weights to B and Y, a contradiction. In particular this works when all ends are in S and one has **no prior proof** of unlistedness.

**Transfer.** Suppose B is unlisted. For every productive T(f),

    T* =β B      iff      T =β D.                                  (4)

For the forward direction apply descent to the set of all T* with T productive and T ≠β D. Condition 1 follows by hypothesis and 2 by the pending argument. An abstraction reduct of T* is reached from L(T′*) by exact head factorization. The next T′ is productive and not convertible to D by §1. This gives 3. The reverse implication uses D* =β B.

Combining (4) and §2, a single specialization of a productive open family at this classifier can hit B only if the entire open family already equals D. Apply (4) after filling any extra parameters by closed terms. Thus the variation used in A024 cannot start at an unlisted B through any such family. The assumption about the list matters. A classifier listing all closed inputs paired with a single fixed input identifies all closed arguments, including the two examples at the start of this note.

## 6. Exactly two answers on a family of choices

Let ℱ be a computably enumerable family of finite terms M(f) satisfying M =β f M. Assume ℱ includes D and Θ f. The following are equivalent.

* There is an algorithm, on the promise M ∈ ℱ, deciding M =β D.
* There is a literal list classifier C with unlisted B giving exactly two answers M* up to β on ℱ.
* There is a literal list classifier C with unlisted B giving finitely many answers M* up to β on ℱ.

Two answers imply finitely many. Conversely, given finite count on the family, choose one closed representative of each answer, starting with B. Hardcode these finitely many terms and C in a program. On input M in ℱ search in parallel for a conversion from M* to any of them. Exactly one class will match. By (4) the answer is positive exactly for the first class. This proves existence of a decision algorithm. It need not recover a complete list of representatives from C. In particular if the decision problem is undecidable, every literal classifier with B unlisted has infinitely many fixed classes already on ℱ. If the family is supplied by a coding of certificates one may first search for a certificate of membership. The test outside the promise need not terminate.

For the construction, enumerate just the negative cases. The negative answers need only be computably enumerable within ℱ, since equality to D is enumerable. Use a total enumeration indexed from zero with a default Θ f. For example test one finite computation record at each index, using a separate index zero for Θ f. Valid records must include evidence of emission by the given enumeration and termination with a negative decision. Every negative case thus occurs up to β. No test on an unbounded unsuccessful search is required at a single index. The resulting two-answer construction differs from [A029](../research/approaches/A029.md), where all choices at a free head give one answer and additional points come from a separate classifier.

Here is the binding of the list to the classifier. Take Scott indices

    t₀ = λz g.z,        s = λu z g.g u,        tᵢ₊₁ = s tᵢ,         d = λu.t₀.

Write Cₑ for the literal classifier using e as its list program at these other parameters. There is a closed program N with N tᵢ f equal, **with f free**, to the term at index i. One implementation converts the index to a Church numeral by recursion at zero and successor. Use finite computation checks as above. For the result use an application tree on S,K,f, compiling binders by bracket abstraction. The constant case uses K, the variable case S K K, and the application case S on the two recursively abstracted children. Contracting under the binder recovers the input by β. Evaluate the finite tree by structural recursion with f left as a variable. This is the open interpreter of [A029 §2](../research/approaches/A029.md#2-enumerating-all-the-open-proofs) with the proof check replaced by the finite computation check. It requires no quotation of an arbitrary value. Now take

    E = Θ (λe t.N t Cₑ),          C = C_E.

Use the literal template Cₑ inside the displayed abstraction. The first head steps of Θ restore exactly E for e. For t = tᵢ or d tᵢ the head path of E t reaches (N t f)*. All earlier stops are applications with t still last. Every such t has a normal form with two initial binders and a variable head. No reduct of V has a head normal form, since the body under its two binders is a stage. A restricted suffix cannot turn the last t into a reduct of V. Indeed the head path of the body of V with both binders opened never reaches a variable. If a reduct of V had a head normal form then V itself would have one.

Add all literal ends to the set S used for (4). The prefix argument just given excludes an early pending collision. Once it has finished, N t f is productive and distinct from D by its conversion to the selected negative entry. Its specialization obeys conditions 2 and 3. This proves unlistedness of B without assuming the two answers distinct. Consequently (4) holds. Each listed M* is fixed by its open equation. The links identify C(M*) with C(Θ C), so M* =β Θ C. This proves both answers.

In particular let ℱ consist of all fixed choices with a presentation (1). This family is enumerable by finite conversion certificates, and §3 gives the decision. The two starting examples have presentations using their displayed reductions. With an arbitrary closed tag v the term R R v for R = λr t.f(r r t) admits the same one-layer presentation. For the open variable tag the first two steps retain the tag at any pending stop. A common reduct with D must expose f and then give a smaller common reduct with D. Thus the open tagged expression differs from D and by §2 so does every closed specialization. At C the literal A024 term uses λr t.L(r r t), obtained by contracting C beneath the binders. All such terms therefore give the second answer.

## 7. The fixed classes missed by the enumeration

First suppose **every fixed literal end, on reaching an abstraction W, has W as a reduct of L(T*) for some productive T**. This means every such W, allowing T to depend on W. No common time bound or negative decision is required. Section 6 has this property. In fact a countable family of fixed points then misses the specializations of **all** productive T, including choices without presentations.

**A different position for the recursive call.** Open the outer binder of L, using a for the free name. Write J(p) for the initial stage with its argument a X replaced by p, so L(X) = λa.J(a X). Put

    H(Y) = λa.J(Y a),          R = λr t v.v H(r r t),
    Pᵢ = R R eᵢ,               Zᵢ = H(Pᵢ),

where eᵢ = λu.u(u(…u)) with i+1 occurrences of u. Here H is syntactic insertion, and all binders are fresh. The two head steps of Pᵢ give λv.v Zᵢ. Hence Zᵢ →* L(Zᵢ) and C Zᵢ =β Zᵢ. This is the continuation encoding of [A052](third.md#simultaneous-closure-under-input-encodings) used to separate a family when all listed terms meet the stated hypothesis.

**What can meet its payload?** The special payload Pᵢ a reduces only to applications. A weak head prefix stops at one of

    R R eᵢ a,     (λt v.v H(R R t)) eᵢ a,      (λv.v Zᵢ) a,      a Zᵢ.

Then a restricted suffix may reduce the arguments and any pending body. In the first two cases the operator of the whole application is an application with last argument eᵢ. In the third it is a binder. In the fourth it is the variable a.

* A join with a Y must use the fourth case and gives a strictly smaller join of Zᵢ with Y.
* A join with Pⱼ a for i ≠ j cannot use either of the first two cases since the normal tags must agree there. The third case must meet the third case. Open its binder with one fresh v and strip the variable v from the body to get a smaller join of Zᵢ and Zⱼ. The fourth case likewise gives a smaller join.

These statements permit arbitrary internal reductions of H or the list programs. Opening the surrounding binders does not affect a closed subterm.

**Following the position.** In a comparison of Zᵢ against Zⱼ or L(Y), the stage proof of §4 now tracks the entire Pᵢ a. The eight head steps of a complete block move the old payload exactly once to the new item in the tail, insert the ordinary a (E tₖ) at the front, and retain the old tail. This calculation never calls the payload. At a stop before consuming it, the operator is an application ending in a reduct of that payload. At the pending stop the operator is a binder with the item in its body. Open this binder with a fresh name, keeping it distinct from a. Each such step either exposes the compared payloads or passes to a smaller body or argument.

For precision, when the mark is in an item of a tail, the item has no binder reduct by the repeating head block. Hence the tail application has independently reducing children. A matching right tail cannot be a free name. A final G tₖ on the right, if still before its expansion, has an operator able to reach a binder and cannot match such an item. Otherwise it introduces an item with ordinary payload a (E (d tₖ)) and the old tail. Descend in the operator if the selected item is first, and in the argument otherwise. This is exactly [the stage and tail induction](../formal/FrontierResearch/Payload.lean#L91) with the two possible initial payloads just analyzed. The mark stays in the compared position, possibly inside a pending body. Its partner at exposure is therefore Pⱼ a, a Y or a literal list payload. In particular the argument does not use a generic inference about a mark buried somewhere inside an arbitrary input.

Minimize a common reduct of Zᵢ with any of the following terms over all i and all rivals.

* Zⱼ with i ≠ j.
* T* with T productive at f.
* Any literal end.

Every Zᵢ is a binder. For the last two rivals a join forces the rival to be fixed. The other side must therefore expose L(Y) with Y again a productive specialization. For another Zⱼ we already have the two initial stages. At exposure the preceding comparison gives a strictly smaller common reduct of Zᵢ with a rival of one of the three kinds. This contradicts minimality. It proves the promised separation and infinitude, even if every productive fixed choice could be covered by the list.

### Allowing exceptions after the first abstraction

Here is a stronger sufficient condition. For fixed W write A(W) for the first abstraction reached by deterministic weak head reduction. It exists since W =β L(W). Every abstraction reduct of W is a reduct of A(W) by exact factorization. Write d(U,V) for the least number of parallel rounds on the U side of a common reduct with V. The second path has no bound. The [parallel rectangle](../formal/FrontierResearch/Directed/Budget.lean#L56) gives two rules. Advancing U is free and appending a comparison on the right costs at most its first budget.

Let 𝒮 contain the actual literal ends. Suppose there is a natural number b such that for each fixed W ∈ 𝒮 there is a Y ∈ 𝒮 with

    d(A(W), L(Y)) ≤ b.                                               (5)

Then infinitely many fixed classes miss 𝒮. This charges only the work **after** reaching the first abstraction, whereas [C025](../research/claims/C025.md) charges the comparison from W. We can include every productive specialization in 𝒮 at no extra cost. For T* the head path exposes precisely L(T′*) and T′ is productive. Under the first hypothesis of §7, (5) now holds with b = 0. We may also allow finitely many exceptional fixed ends. Take Y = W for each exception and use the maximum of the finitely many costs. Finiteness here means finitely many terms. A bound on the number of classes alone gives no such estimate by this argument.

**A delay inside the output.** Use H as above. Put F = λp v.v H(p). For h = b+1 take the [delayed term](../formal/FrontierResearch/Directed/Delay.lean#L45) P = point h F, and put Z = H(P). More explicitly, write v Iʰ for h applications to the identity and take a closed normal code Q with decoder D₀(q) = q J₀ S K I as in the cited construction. The decoder constants here are the normal combinators of that construction, independent of the stage notation J.

    U = λv q.D₀(q) (v Iʰ v q),         N = U under h unused binders,
    P = N Iʰ N Q,                      P′ = U N Q.

Then P a reduces in h rounds to P′ a, then to F P a, then to a Z. Thus Z →* L(Z) and Z is fixed. Every reduction of P a to a V must spend at least h rounds before reaching P′ a. Until that point all arguments and the suspended operator are normal, and each nonidle round can only remove one unused binder. In particular, if P a reaches a V in m rounds and M →* V, then

    m ≥ h,                        d(Z,M) ≤ m−h.                     (6)

Indeed P′ a has a comparison with a M at cost m−h. Advance the first term to a Z for free, then strip the rigid head a from both paths. This works with the variable a free. Both starting terms Z and M below a are closed, as are all their reducts.

**Projection with the same cost.** Suppose Z compares with L(Y) at cost m. The stage and tail induction above gives P a reducing in at most m rounds to a V where M →* V for M equal to Y or a literal end. Here are the changes needed to keep the budget. At each stage use [factor](../formal/FrontierResearch/Directed/Budget.lean#L81) to split the m rounds into a head prefix followed by m restricted rounds at the same endpoint. The prefix carries the selected P a intact. In a visible position two applications split off the entire payload as an argument with at most m rounds. In a pending position split off the operator and pass to its body with at most m rounds, opening the binder by renaming. For a nonempty marked tail split the two children at the same cost since its operator cannot become a binder. The right side uses the ordinary descriptions, including the expansion of G. These are the cases of [Directed.Project](../formal/FrontierResearch/Directed/Project.lean#L43), with P a allowed as the single extra left payload. In particular there is no assumption that P a has a free head before reduction. At the visible comparison the right payload is a M and the left path still starts at P a. Apply (6).

If Z equals any member W of 𝒮, minimize i = d(Z,W) over such members. This W is fixed. A common endpoint at that cost is an abstraction because Z is one, so d(Z,A(W)) ≤ i. Apply (5) to compare Z with L(Y) at cost at most i+b. Projection and (6) now give a comparison with a member of 𝒮 at cost at most i+b−h < i. This is impossible. Adjoin Z to 𝒮 and enlarge b by taking its maximum with d(A(Z),L(Z)). Iteration gives the claimed infinitely many classes.

In particular finite fixed count would force a single fixed class containing ends with arbitrarily large d(A(W),L(W)). Indeed if each fixed class had its own bound for these ends, their maximum would give (5) with Y = W. Delaying only the first abstraction cannot account for this requirement.

## 8. What remains

The complete dichotomy in [Q001](../research/questions/Q001.md) is open. In particular §6 only counts the answers on its specified family. Even a decision of equality to D for every fixed point combinator would leave the additional fixed classes of §7. In the other direction an unlisted B is compatible with the collapse of every tagged call tested in §6. The number of other fixed classes with an unrestricted list is unknown here.

Can every proof M =β f M be used to decide M =β D? A positive answer would give exactly two **canonical** answers with the first unlisted. By §6 it is necessary even for finite count of the canonical answers at an unlisted B. Extending this to every closed fixed point would additionally require controlling solutions that do not come from an open choice.
