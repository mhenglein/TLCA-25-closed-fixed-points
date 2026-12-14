# What can differ outside the arguments of Ω?

14 December 2026 · [A148](../research/approaches/A148.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/139#issuecomment-7714948711) · [Lean](../formal/FrontierResearch/GuardedOccurrences/) · [Checks](../reviews/A148.md)

## 1. A test on two points

Write Ω = (λx.x x)(λx.x x), J = λu x.u u x and eᵢ = λx.x(…x) with i+1 occurrences. If a closed F fixes

    Ω M (J J eᵢ)    and    Ω N (J J eⱼ)      with i ≠ j,

then F has countably infinitely many closed fixed classes. M,N are arbitrary closed terms. We will use M = N = the [C007 generator](../formal/FrontierResearch/AllPoints.lean) U. In that case every representative of **either** point generates every closed term as a literal subterm. The same holds after every nonconstant closed observer. None of these representatives is recurrent. The two trees that expose applications behind stuck heads also coincide. The useful distinction here is *where* generation can happen.

Terms and classes use [ordinary λβ](../research/problem.md). Call a closed application C a guard if every one-step parallel reduct is literally C. Thus C never exposes a binder. A redex inside C may reproduce itself. Ω is the simplest example. In any term, ignore the right child of each literal application C T, including under binders. Keep checking the function child. For example, at Ω M N we ignore M and still check N. This convention concerns **syntax** at a chosen reduct.

Two open terms have the same exterior at C if they agree as trees after these omissions. Write A ≈ᴄ B for the existence of reducts of A,B with the same exterior. This auxiliary test changes no equation in the definition of a fixed point.

Call X deep for F if for every n there is a closed Y with Fⁿ Y =β X. Call X doubly deep if one can always choose a deep Y. All fixed points qualify. A context H is a finite term with at most one free name. H[T] substitutes T there. It may erase or duplicate.

**Main result.** Suppose F has finitely many closed fixed classes, C is a guard and H[Y] ≉ᴄ H[Z] for two deep inputs. For every doubly deep X, every closed V ≈ᴄ H[X] and every closed D there is a reduction of V to a term containing literal D **outside** the ignored arguments. V need not represent H[X] modulo β. The target and path may depend on D. The theorem also applies if Y and Z differ from X.

[Copies.all](../formal/FrontierResearch/GuardedOccurrences/Copies.lean) proves this statement. Hence a single omission forces infinitude when the other hypotheses hold. The witness is a sequence of closed points in disjoint β-classes. [C001](../research/claims/C001.md) gives the upper bound. Sections 2–5 and 8 describe the Lean proofs. Sections 6, 7, 9 and 10 give ordinary extensions. The [last test](#10-an-open-power-test-without-a-fixed-zero) applies directly to every closed F.

## 2. A uniform open equation

Set Rᵢ = Vᵢ Vᵢ where Vᵢ = λv p y.y (v v eᵢ L Q). Here L is the reader and Q the normal code for F in [C012](../research/claims/C012.md). The tagged closed solution is Sᵢ = Rᵢ eᵢ L Q. Its recursive redex Rᵢ has two normal halves. The unused binder p discards the separate argument eᵢ. Our test counts Rᵢ, without requiring the rest of that application.

Call a term clear at i if it has no Rᵢ outside ignored arguments. Say i can be avoided at W if **every** reduct of W admits a further clear reduct. One clear form alone is insufficient. Call H protected at depth k if

    H[Fᵏ x] →* P(x)     with every free x inside an ignored argument.      (1)

The free name x is fresh, and P need not contain x. This is a reduction with x still free. Every larger depth also works by substitution.

[Collision.collision](../formal/FrontierResearch/GuardedOccurrences/Collision.lean) proves that if Sᵢ =β Sⱼ with i ≠ j, X is doubly deep and i can be avoided at H[X], then (1) holds at some k. Only i is tested. Under finite count [Tag.same and Tag.literal](../formal/FrontierResearch/FiniteSections/Tag.lean) identify all the Sᵢ. Indeed a single closed function produces fixed points on every input and specializes at the eᵢ. Apply [A073](../research/approaches/A073.md) at its one common input. Thus if (1) fails at every k, for each i there is a reduct of H[X] containing Rᵢ outside ignored arguments in **every** further reduct. Confluence gives simultaneous persistence for any prescribed finite list. No address is held fixed.

Here is the proof.

**Open axes.** [Axes.openAxes](../formal/FrontierResearch/GuardedOccurrences/Axes.lean) gives an integer n ≥ 1 and a binary context B such that, with S = Sᵢ,

    B[u,S] =β Fⁿ u =β B[S,u]                                            (2)

for open u over any set of names. Merely knowing these equations for closed u would not justify this use. Take a common reduct of the two solutions, tracking their two seeds separately by generation. The [byDepth construction](../formal/FrontierResearch/Probes.lean) makes one term with slots on the two sides. Returning the other side's slots to the original seed recovers the chosen tracking. Choose N at least both finite replay bounds. In a slot at generation d insert the N−d truncated layers on the corresponding input, with subtraction truncated at zero. The chains satisfy the required equations through both bounds. On the fixed input they are convertible to the original seed by [seedBack](../formal/FrontierResearch/Probes.lean) and weakening. The varying side computes F^(N+1) u by [Cut.power](../formal/FrontierResearch/OpenProbe/Cut.lean). Convert the two closed solutions to the same S on the fixed sides. This gives (2) with n = N+1.

**Cut one call.** If i can be avoided at G[S], follow a reduction to a clear term, tracking the seed by [Track.red](../formal/FrontierResearch/BohmSeed.lean). Its remaining marks all lie in ignored arguments. To check this, a tracked token outside them would violate clarity. In the application case an operator literally C remains C under tracking. Indeed a rigid term has only rigid subterms, whereas Rᵢ contracts to a binder. So the operator contains no mark. Substitute truncated layers at the marked variables. Every occurrence of the new free x lies inside an ignored argument. Finite replay gives a convertible expression G[Fᵏ x] with k positive. Protection survives reduction, so confluence gives (1) for G. See [Cut.cut](../formal/FrontierResearch/GuardedOccurrences/Cut.lean).

**Combine two substitutions.** For a term M with free names x,y, suppose replacing x by a closed term leaves y protected after reduction, and replacing y by a closed term does the same for x. Then M has a reduct with both names protected. This step permits arbitrary surrounding redexes.

A [mask for x](../formal/FrontierResearch/BohmView.lean) preserves the syntax except that a spine headed by x may become anything. Pull the two reductions back through the respective masks, join the resulting open terms, and [push](../formal/FrontierResearch/Recurrence.lean) each mask forward to this join. Protection in the images survives. For that last assertion, a guard stays literally C, and a contracting binder cannot be a guard. Ordinary substitution therefore preserves protection, including in the contracted argument if it is copied. See [Basic](../formal/FrontierResearch/GuardedOccurrences/Basic.lean).

Check the common open term by induction. A spine headed by either forbidden name is impossible since the opposite mask would still show that head. Cross a binder allowing its new name. At an application first prove protection for the function child. If a mask shows C there, this child itself equals C. Indeed if a protected source has a mask image no larger than C in node count, the two trees are identical. Induct on the mask, ruling out an exposed exceptional head. In the application case the left child agrees by induction. If that child is C, the whole image is already larger than C. Otherwise check the right child too. This proves the size assertion. If neither mask showed a guard operator, both images protect their right children, so continue there. See [Overlay](../formal/FrontierResearch/GuardedOccurrences/Overlay.lean).

**Finish.** Choose a deep T with Fⁿ T =β X. Put A = H[B[–,–]]. Then A[T,S] and A[S,T] both represent H[X]. The one-call argument applied at each occurrence of S gives a common depth k protecting the varying name in A[T,Fᵏ y] and A[Fᵏ x,T]. Pick t with Fᵏ t =β T. Apply the preceding mask argument to A[Fᵏ x,Fᵏ y] using t in either place. Set y to S and use (2). This gives (1) at k+n. In particular the proof never tries to infer a property of a free variable from its occurrence in an already closed output.

## 3. From an open expression to an exact copy

[Exterior](../formal/FrontierResearch/GuardedOccurrences/Exterior.lean) checks that sameness of exteriors is an equivalence. For transitivity, an intermediate left child equal to C forces the matched child to be C by the size argument, since a term of size at most that of C has no ignored argument. Renaming and aligned substitutions preserve the relation. A parallel reduction on one side can be matched on the other. In a skipped application, reduce neither the unchanged C nor the arbitrary other argument. In a root contraction outside skipped arguments, match the two bodies and arguments, then substitute. Confluence now makes ≈ᴄ an equivalence and a congruence containing β and C u ≈ᴄ C v. Equivalently it is the least such congruence, since sameness of exteriors is generated by structural congruence and the displayed rule.

By (1), any two substitutions into P give terms with the same exterior. Every deep Y has a preimage at depth k, so (1) forces H[Y] ≈ᴄ H[Z] for every deep Y,Z. This is [Separation.deepAgree](../formal/FrontierResearch/GuardedOccurrences/Separation.lean). The terminal variable stays free until this substitution step.

Avoidance at i transfers along ≈ᴄ. First check clarity on two terms with the same exterior. A normal term has no application of C, since a closed normal term must start with a binder. Thus both normal halves of Rᵢ must match exactly, and a skipped operator cannot itself be the first half. This settles recognition of the whole redex. Descend through the unskipped children. To transfer avoidance, join an arbitrary reduct on the target side with its comparison reduct, match steps back to the source, continue to a clear reduct there, and match these steps forward. See [Change](../formal/FrontierResearch/GuardedOccurrences/Change.lean).

Now suppose V cannot generate D outside the ignored arguments. Replace F by the β-equivalent F′ = (λw.F) D with w fresh. The fixed classes and both notions of depth are unchanged. Each seed for F′ can generate D outside ignored arguments. Apply [seedRed](../formal/FrontierResearch/Generator.lean) and enter the two binders. Pass the variable-headed application to its argument. Unfold the inner loop and read its packing to obtain F′ applied to a term. Enter the function and stop at (λw.F) D. The left child is a binder, so D is available. This is [Copies.padded](../formal/FrontierResearch/GuardedOccurrences/Copies.lean).

If a reduct of V contained such a seed outside the ignored arguments, perform this local calculation. A turn into a right child had a function different from C, and the local reductions leave that sibling untouched. Hence the path still works. Every reduct of V is therefore clear. Transfer avoidance to H[X] and use §2. This forces (1) for F′ and hence for F by conversion. We have proved both the main result and [Relevant.missingTerm](../formal/FrontierResearch/GuardedOccurrences/Relevant.lean), which obtains (1) directly from the omission under finite count.

In particular suppose some V ≈ᴄ H[X] is a λI-term, meaning every binder uses its variable. Its reducts are λI by [C017](../research/claims/C017.md), so none contains K = λx y.x. This gives (1) even if H[X] itself has no λI representative. The condition on V imposes no λI restriction on F.

## 4. Two different tags behind a repeated head contraction

Put P = J J. The head steps at P t cycle between P t and (λx.P x) t. Every reduct of P eᵢ is A eᵢ with A obtained from P by finitely many wrappings B ↦ λx.B x. This follows from [the two frame cases](../formal/FrontierResearch/ReturnedArguments/Cycle.lean). A step in P leaves it or gives one wrapping. In a wrapper, the body reduct has the same final fresh name and a wrapped operator. A root contraction supplies the unchanged final argument to that body. The eᵢ are normal. No η rule removes a wrapping.

Every reduct of Ω M (P eᵢ) therefore has the form Ω M′ (A eᵢ). Neither Ω M′ nor A is literally Ω. Thus exterior agreement at Ω forces matching of the normal eᵢ and hence equality of indices. On the other hand the term agrees with Ω I (P eᵢ), which is λI. Section 3 proves the example in §1. See [Control.infinite](../formal/FrontierResearch/GuardedOccurrences/Control.lean). In the reverse control Ω I (P eᵢ) and Ω K (P eᵢ) agree but are β-inequivalent. Cancel at the stuck applications to get the impossible equality I =β K.

For M = N the two Berarducci trees coincide. This last interpretation is ordinary. Such a tree displays a variable, a binder or an application whose function cannot reach a binder, and otherwise bottom. The row displays the outer applications and has the same first argument. In P eᵢ the operator of **every** reduct reaches a binder and the term itself never does. Thus that entire component is bottom for every i. See [A131 §5](hidden-demand.md#5-one-depth-for-a-tree-with-applications).

## 5. Why an observer cannot remove the generator in this test

A zero is a closed term with no binder reduct. Let H be a closed function with two β-distinct outputs, and let X be a zero. Every reduct of H X contains a whole reduct of X. Indeed [pull the path](../formal/FrontierResearch/OpenLabels/Fill.lean) to H x with x fresh. Each marked occurrence either survives as a whole reduct of X or is lost. The filled root cannot act as a binder. If none survived, the same open reduct would give identical outputs at any two closed fillings. This contradicts the hypothesis on H. The two inputs witnessing nonconstancy may be unrelated to X.

Suppose also no reduct of X is recurrent. For any one finite term T there is a reduct Y of X such that no reduct of Y occurs in T. First avoid the root. If it can occur as an entire closed reduct, continue past that reduct to a point from which it cannot be recovered. This is possible by nonrecurrence. Then avoid the children in turn by induction, retaining all exclusions already obtained. This works also under binders, comparing with the lift of a closed term.

If H X had a recurrent representative T, choose Y for T. Confluence gives H Y →* T since a common reduct returns to T. The preceding whole-copy property at Y contradicts the choice of Y. See [Observers.nonrecurrent](../formal/FrontierResearch/GuardedOccurrences/Observers.lean).

For X = Ω U (P eᵢ), the stuck spine retains a whole reduct of U at every stage. [AllPoints.allReducts](../formal/FrontierResearch/AllPoints.lean) gives universal generation and nonrecurrence there. A return of the whole row would force a return of that component. Now for any representative of H X, join it to H X. The common reduct contains a whole reduct of X and can generate every target. This proves [Observers.test](../formal/FrontierResearch/GuardedOccurrences/Observers.lean) for all nonconstant H. Such an H may still identify our two points. This test rules out applying the missing-term or recurrence arguments at these observed classes. It makes no claim about other fixed points of a proposed F.

## 6. An ordered list of guards

This section is an ordinary consequence of §3. Take H to be the identity. For a fixed F, call C available if there is a doubly deep X, some V ≈ᴄ X and a closed D that V cannot generate outside the arguments of C. The witnesses can differ for different guards. Under finite count, for each available C we have

    Fᵏ x →* Pᴄ(x)

with every free x protected at C. If w is any finite word C₁ … Cᵣ of available guards, take the sum of the depths. The corresponding open power reduces to

    P₁[P₂[…Pᵣ[x]…]].

Indeed reduce the outer power after substituting the remaining powers for its input. Do the same in each surviving copy. Every path to a surviving x now enters right children of literal applications of C₁,…,Cᵣ in that order. It can pass through other guards too. Repeated letters count separate applications.

For the empty word relate all terms. For Cw use the structural rules of §3 at the same word and the following extra rule.

    Relate C p to C q at Cw if p and q are related at w.

Equivalently one can match syntax while spending the next letter at each suitable application. Deleting letters weakens the test. To check deletion of the first letter, induct on the derivation. The structural rules descend unchanged. At the extra rule use application congruence at w with C related to itself and the given comparison of p,q. For deletion later in the word descend in the same way, deleting the corresponding letter in the shorter word at the extra rule.

Related terms admit matching reductions. First prove aligned substitution by induction on the derivation. When spending the letter C, use that it is closed and weaken the supplied substitutions to the remaining word. Renaming under binders works in the same induction, or first by the structural rules. For a single parallel step under the structural rules, match at the same constructor. In a root contraction the matched operator must also be a binder because the extra rule has application roots. Use aligned substitution. At a spent letter the operator stays C, so match only the argument at the shorter word. At the empty word the other side may idle.

Consequently **any two deep points have reducts related at w**. Take preimages at the sum of the depths. The displayed expressions on the two preimages are related, by spending the selected letters. They are convertible to the two points. Join the first expression with its point and copy its path on the second expression. Join that result with the second point and copy the path back. This uses neither a common reduction strategy for the two points nor a bound on the last two paths.

For example, prefix the two rows from §4 by one more Ω, forming Ω (Ω M (P eᵢ)) and Ω (Ω N (P eⱼ)). A single Ω test now always agrees. The guard is available by replacing the whole argument by I. Two letters Ω Ω require agreement of the inner rows at Ω. Indeed at the outer application either a letter is spent or both remain and we can delete one. Thus two fixed inputs with distinct i,j still force infinitude.

## 7. Two inputs passing every finite word

Here is an ordinary control for §6. List rigid closed applications C₀,C₁,… so that every finite word occurs as a subsequence. This is computable. Enumerate finite words by a bound on their total syntax, discard failures and concatenate. Rigidity is decidable on the written term by enumerating the finitely many parallel contractions. It does **not** imply normality. Ω is rigid.

Use Church zero and successor, writing nₖ for successor iterated k times on zero. Take a closed E with E nₖ →* Cₖ. For example compute the normal finite tree code of Cₖ on the numeral input by λ-representation of total recursive functions, then use the [forward decoder](literal-coverage.md#2-a-test-using-four-normal-arguments). Even conversion to Cₖ suffices here, by rigidity and confluence. E nₖ has no binder reduct. Such a reduct would have to join the rigid application Cₖ and would remain a binder.

With the same U as above, put

    D = λr n q. Ω U (E n (r r (succ n) q)),
    Xₖ(q) = D D nₖ q.

Use two different closed normal tags eᵢ,eⱼ. The three weak head steps from Xₖ(q) give Ω U (E nₖ (Xₖ₊₁(q))). The latter cannot reach a binder, so Xₖ(q) is a zero as well. For any prescribed finite word, unfold both inputs through all its chosen positions, reducing the displayed E nₖ to Cₖ in both. Copy the identical structure down to the last chosen application and spend the letters at those positions. The remaining pair is related at the empty word. This works for **all** guards regardless of availability.

In contrast, the final argument survives an unbounded number of unfoldings in a precise sense. At an application follow the right child, stopping at a binder. For each k and normal tag q **every reduct R of Xₖ(q) ends at q**. Induct on the size of R for all k at once. Use [Shorten.expose](../formal/FrontierResearch/Shorten.lean) for each of the three steps. If the path stops before any of them, reductions below the root still leave the literal normal final argument q. In the remaining case R is a reduct of the displayed result. Use [Orbit.separate](../formal/FrontierResearch/ClosedChoices/Orbit.lean) twice. Neither Ω U nor E nₖ can reach a binder. Thus the right child of the right child is a strictly smaller reduct of Xₖ₊₁(q). Apply the induction hypothesis. Merely finding q as a subterm would prove nothing, since U can produce every tag.

The inputs are distinct by confluence. Every reduct of the displayed result retains a reduct of U in the first argument of Ω. [Control.generator](../formal/FrontierResearch/GuardedOccurrences/Control.lean) and [AllPoints.fromReducts](../formal/FrontierResearch/AllPoints.lean) therefore give the same generation and nonrecurrence properties as in §5, including after any nonconstant closed observer. Yet §8 implies **every** closed F fixing both inputs has infinitely many fixed classes. This argument does not require a program choosing a fixed point at every operator.

## 8. One final abstraction for a finite list

This part is checked in Lean. Assume a closed F has finitely many fixed classes and a fixed zero X. By [C004](../research/claims/C004.md) every fixed point is a zero. Reaching a binder is a finite observation. Let a(x) be any term satisfying

    a[T] =β F T    for every closed T.                                 (3)

In particular take F x or any open reduct of it. No η rule is involved.

**The open term.** Some reduct b of a ends at a binder, following the right child of each application. Otherwise every reduct ends at x. None can be x itself, since (3) would make every closed term fixed. For any fixed Y, pull a reduction of a[Y] to an open reduction of a as in §5. The last x in the open result is filled by a whole reduct S of Y. The filling may vary at the other occurrences. Since the open result is larger than just x, S is strictly smaller than the filled result. Both end at the same binder.

This is the hypothesis of [End.onFixed](../formal/FrontierResearch/ReturnedArguments/End.lean). In detail put D = λr p.a[r r p] and Tᵢ = D D eᵢ. Each Tᵢ is fixed by (3). Every reduct of Tᵢ either retains eᵢ as its final argument or is a reduct of a[Tᵢ], by the two head steps. In the second case pass to the smaller S just obtained. Induction on size shows that every reduct ends at eᵢ. Hence the Tᵢ are pairwise inequivalent, a contradiction. See [Terminal.lastBinder](../formal/FrontierResearch/GuardedOccurrences/Terminal.lean).

**One term for the whole list.** Fix any finite list of written fixed representatives Y, allowing repetitions and several representatives of the same class. One can arrange, with the same b for the list,

    a →* b,      Y →* b[Y′],      Y →* Y′    for each member Y.           (4)

Indeed process the list starting at a. For a new Y and the current open reduct c we have c[Y] =β Y. Since Y is a zero, [Spine.meet](../formal/FrontierResearch/LiteralCoverage/Spine.lean) supplies an open reduct d of c and a reduct Y′ of Y with Y →* d[Y′]. One Y′ works at all its occurrences. Previous reductions extend by taking c to d under their respective substitutions. After processing the list, use the open result once more and extend all the paths to that b. See [Align.common](../formal/FrontierResearch/GuardedOccurrences/Align.lean).

The final binder of b[Y′] is exactly the substitution instance of the final binder of b. If that binder does not depend on x, one **literal** final abstraction occurs on a reduct of each member. Otherwise for each member some reduct has a final abstraction containing a whole reduct of that same member. These alternatives need not be exclusive. [Align.list](../formal/FrontierResearch/GuardedOccurrences/Align.lean) proves the disjunction. Starting again with any later representatives is permitted.

A closed zero cannot be normal. Hence a normal abstraction cannot contain a whole reduct of a zero, even under a binder. If two fixed points have disjoint sets of possible ends and one is a zero with always normal ends, the count is infinite. [Align.tags](../formal/FrontierResearch/GuardedOccurrences/Align.lean) gives exactly the constant-tag case used in §7. This reasoning supplies no general cancellation of an enclosing abstraction. For instance B = (λr.Ω (λu.r r)) (λr.Ω (λu.r r)) reduces to Ω (λu.B). Its final abstraction contains B itself. The constant function with value B has just one fixed class.

## 9. Entering a binder when the last abstraction contains the input

This is an ordinary extension of §8. Keep its hypotheses, including the existence of a fixed zero. At an application follow the right child, at an abstraction enter its body, and stop at a variable. Record the full word of moves and the distance of the variable from its binder, counting intervening binders.

**A shared path.** For every finite list of fixed representatives there are reducts with the very same recorded word and distance. This conclusion has no normality or missing-copy condition. One can use (4) with b satisfying the stronger requirement that its path ends at a **bound** variable. An example below shows why it matters that we enter binders.

Take a after aligning the finite list, before requiring a last abstraction. Suppose the path from every open reduct of a ends at the free x. As in §8, none of those reducts is x. Use the same tagged states Tᵢ. Now claim the path from every reduct of Tᵢ has suffix

    enter a binder, then take i right turns and stop.

Before consuming the normal final eᵢ this holds directly. Otherwise pull the reduction of a[Tᵢ] back as in §8. At the end of the open path we enter a whole reduct S of Tᵢ, lifted past the surrounding binders. It is strictly smaller. Its path seen under those binders is unchanged because S is closed. Apply size induction at S and prepend the moves down to that occurrence. The last binder in the word determines i. Hence these states are pairwise inequivalent, a contradiction. Some b therefore ends at a bound variable, so the path and binder distance survive substitution identically for all list members.

**Other directions.** Here is a version with a choice at applications. For any child viewed as a term on its own, keep track of its references to surrounding binders by de Bruijn indices. Replace a whole subtree by a hole whenever both conditions hold.

* It refers to no binder outside that subtree. The distinguished free x is allowed.
* It has no abstraction reduct, treating x as a variable.

Take the outermost such cuts. Call the remaining finite tree the shape. This is a mathematical test, without a decidability assumption. Use the same definition on closed syntax, where there is no free x.

Filling the x occurrences independently by closed zeros preserves this shape. Indeed the outside binder references are unchanged. An exposed abstraction in a subtree with no such references survives substitution. In the reverse direction, mark each x by its own name, substitute the corresponding zero and pull the reduction back as in §5. A binder on the filled side can only come from a binder on the open side. Identifying the names again gives an open binder reduct. At a cut consisting of x alone both sides are holes. Otherwise recurse outside the cuts. Lifting a whole closed filling across extra binders also preserves all the shapes used inside it, since none of its variables refers to the new binders.

Fix any rule selecting left or right from the two child shapes, using the same rule at every application. To simplify the tag condition use dᵢ = λv₀ … vᵢ.v₀ in place of eᵢ. Require the rule to go right whenever the right shape is dᵢ for any i. Those shapes are the uncut tags. Continue entering each binder and recording the final index. The rule may be arbitrary on the remaining pairs.

Always inspect the current node in the **original syntax**. Shapes serve only as inputs to the direction choice. At x x the two inputs are holes, but a choice still enters one of the actual occurrences of x. At a filled application both inputs can again be holes. Enter the selected actual operand, inspect its actual root, and compute new child shapes there if needed. Never try to continue inside a hole of a computed shape.

The same proof works with this rule. The pending cases reach the normal dᵢ, whose last index is i. In the expanded case every choice up to the selected x is preserved by the shape property. We compare one open endpoint and its fillings, **never** paths before and after a contraction. For example (λz.I) eᵢ can lose the whole final tag. Pull the entire reduction first, using independent fillings for any copies, then compare paths at that endpoint. The rule restarts on the lifted closed filling exactly as it would at the root of that filling. Thus if all open paths reached x, the final index would distinguish all the states. This proves the shared path assertion for each rule.

Even **a finite set of choices of b covers every such rule** for a given finite list and starting a. Each successful b needs only the decisions at the finitely many applications along its path. To see finiteness, enumerate the countably many pairs of shapes with a free choice. If there is no finite cover, at each step pick a bit leaving a part with no finite cover. Both parts cannot have finite covers. The resulting rule has a successful b. Once its finitely many decisions have been fixed, that single b covers the whole remaining part, a contradiction. If there are finitely many choices the result is immediate. The finite set need not consist of a single b, and the paths for different rules need not agree.

**Test of the extension.** In §7 replace the body of D by

    Ω U (E n (λu.Ω U (r r (succ n) q))).

Again take the two normal tags eᵢ,eⱼ. The finite-word comparisons still work, passing through the new binder by structural congruence. The outer terminal now can contain a whole copy of the input. Indeed after the three head steps, reduce the inner U under λu to generate the input literally. Both list members thus pass the second alternative of [Align.list](../formal/FrontierResearch/GuardedOccurrences/Align.lean).

Nevertheless following right turns and entering binders gives suffix one binder followed by i right turns at **every** reduct of the first input, and j at every reduct of the second. Repeat the size induction of §7. The pending cases still end at the literal tag. In the expanded case the two stuck operators lead to the new abstraction. Its reduct is an abstraction with a reduct of its body. The new Ω U cannot fire either, so its right child is a smaller reduct of the next state. The lifted state is closed. The two sets of suffixes are disjoint for i ≠ j. The shared path assertion therefore proves infinitude for every F fixing these two modified inputs. No fixed upper bound on the number of binders entered would suffice for this particular induction.

**Limit.** Common readings give no comparison of the children that were passed over. Distinct classes can have identical results for every rule. Take Ω I d₀ and Ω K d₀. The required right turn always reads d₀, but cancellation at the inert operators would force I =β K. This pair already fails simpler tests. What remains for [Q001](../research/questions/Q001.md) is to force agreement of entire terms or produce further solutions when the differences persist away from all tested paths.


## 10. An open power test without a fixed zero

This part is an ordinary proof. F is now arbitrary. Use **any** expression a(x) satisfying (3), for instance F x. Put a⁰(x) = x and aⁿ⁺¹(x) = a[aⁿ(x)].

**Result.** If F has finitely many fixed classes, there is an n ≥ 1 and a forward reduction

    aⁿ(x) →* b(x)

such that **every** free occurrence of x in b lies below the function child of some application. Entering a binder does not count as such a turn. In particular the path taking right children and entering all binders ends at a bound variable. For every k ≥ 1, the power at kn has a reduct in which all occurrences require at least k left turns. Substitute the k reduced blocks into each other, using fresh binders and reducing separately in duplicated arguments. If F has two different fixed classes the occurrences cannot all disappear since substitution of each class in the power recovers that class.

Here is a stronger projection used to prove the result. Write

    D = λr p.a[r r p],      Tᵢ = D D eᵢ,      Tᵢ → → a[Tᵢ].

The two arrows are deterministic weak head steps. In particular each Tᵢ is fixed. Use a fresh constant τ with the sole extra rule

    τ → a[τ].

This rule is allowed at any position. A symbolic term m may have ordinary free names. Write m{Tᵢ} for replacing all τ by the closed Tᵢ.

**Exact projection.** Given m{Tᵢ} →* R, there is a symbolic reduction of m to K using β and the extra rule such that R is literally K with its remaining τ occurrences filled independently by closed terms A eᵢ. Each filling is a reduct of Tᵢ, and A is a reduct of D D. A filling under binders is understood with the usual lift. No claim is made that these positions can be inferred uniquely from R.

Prove this for arbitrary m by induction on the size of the **endpoint R**. Use [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean) on the concrete reduction. It supplies a finite sequence of deterministic head steps followed by reductions in the body of the head binder, if any, and in the separate spine arguments. No step of that last part contracts a spine redex.

Follow the finite head sequence symbolically. A head redex already in the symbolic term contracts in both terms. Substitution commutes with inserting the closed Tᵢ, including erasures and duplications. A head name cannot step in either term. At a head τ with any exterior arguments, the next two concrete steps, if present, are exactly the two displayed steps, retaining the exterior arguments. Match both by one extra rule and continue. This consumes the finite head sequence except possibly for the first of those two steps.

If we stop at a head τ before or after just one of its steps, keep that whole τ. In both cases the concrete head part is an application ending in eᵢ. Below-spine reductions preserve the final normal argument. Its operator is a reduct of D D. This proves the filling assertion there. The exterior arguments have their own ordinary reductions. By induction project each onto its symbolic argument and combine, doing no spine contraction. At any other stopping head the head is a name or a binder. Retain it and use induction on the independent reducts of the arguments and, for a binder, of its body with one additional name. These endpoints are all strict subterms of R. The symbolic steps in separate children lift by congruence. This also covers stopping at an unapplied binder or before an enabled spine contraction. There is no induction on the length of a path reordered by factorization.

**Finite powers, forward direction.** Give every initial τ depth zero. An ordinary step copies or erases depths with the occurrences. A rule at depth d creates only occurrences of depth d+1. Choose N strictly greater than every recorded depth. At every stage replace a token of depth d by a^(N−d)(x), with x fresh. The extra rule is now literal equality. All ordinary contractions remain forward contractions, since the replacements commute with substitution for the ordinary bound names. We obtain

    m{aᴺ(x)} →* K with a^(N−d)(x) at each remaining token of depth d.       (5)

In (5), the braces allow the free x with capture avoided. Both N and the depths can depend on the projected history. This is stronger than a β-equation with an arbitrary common reduct.

**Application.** Under finite count two different indices have Tᵢ =β Tⱼ. Choose a common reduct R and project each side starting with m = τ. Follow the path in R taking right children and entering every binder. If it meets an i-filling A eᵢ, its word ends in a binder followed by exactly i right turns. The corresponding j-suffix is incompatible. Thus on at least one side the path avoids all fillings. Use (5) on that side. No replacement changes this path, which in the closed R ends at a bound name. This concerns one chosen reduct. A later contraction can move a left occurrence to the right. This proves the result. Even one collision suffices. Conversely if every reduct of every positive power ends at the free x, the Tᵢ themselves are pairwise inequivalent.

For example take a(x) = λu.(J J) x with J as in §1. Every reduct of an application (J J) N has a [wrapped operator and a reduct of N](../formal/FrontierResearch/GuardedOccurrences/Control.lean). By induction on powers, following right children and entering binders always ends at x. The closed operator λx.a(x) therefore has infinitely many fixed classes. Every fixed point reaches an abstraction, so the fixed-zero hypothesis of §8 is unavailable here.

**Several locations in one endpoint.** Let H be any unary context. For a finite set of indices take a common reduct of the Tᵢ. It exists under finite count by [Read.collision](../formal/FrontierResearch/ReturnedArguments/Read.lean) and confluence. Apply H and make any further reductions to R. For **each** selected i the projection with m = H[τ] marks a disjoint family of subterms A eᵢ in R. Replacing that entire family by any one closed fixed point Y gives a term β-equal to H[Y]. In fact interpret τ by Y in the symbolic derivation. The extra rule is now β-equivalence by (3). Leaving the original fillings gives the class of H[Tᵢ]. So when H separates two fixed classes, no family can be empty. Merely generating the subterms would not imply this replacement property.

Families for different indices need not be disjoint from one another. On any one downward path through R, meeting two distinct families requires entering the operator child of the earlier mark. Its normal tag has no subterm of the form A eⱼ. A path with at most k left turns can thus meet at most k+1 families. After selecting more than h(k+1) indices, any h such paths, **even chosen after R**, miss one whole family together. Equation (5) then gives an open power under H with those paths unchanged down to their endpoints.

The replacement property is simultaneous within a family, not a claim about changing just one member. In particular two different readings of R can use nested positions. Neither confluence nor (5) says that an arbitrary fixed representative Y reduces to the instance obtained by replacing that family with Y. This is the remaining distinction from the shared-list result for zeros.
