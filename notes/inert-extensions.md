# Finite fixed counts under additional equations

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7750363426) · [First model](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7750562730) · [Oracle tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7750690184) · [Checks](../reviews/inert-extensions.md)

[Q001](../research/problem.md) asks for the number of closed fixed classes in **β alone**. Can cancellation, confluence and effective access to equations explain why only one and infinity have been attained? [A006](../research/approaches/A006.md) realizes any finite count on codes. [A018](../research/approaches/A018.md) obtains the dichotomy in a larger theory. [The criterion using directly indecomposable theories](boolean-extensions.md) starts from a count already attained in β.

We obtain the following ordinary results for each finite n ≥ 2.

* On ordinary syntax a **confluent** extension of β has a closed injection h with exactly n closed fixed classes. These are its entire periodic part. Every closed term which can display arbitrarily many initial unary h's by β is fixed. To enumerate equations with this last coverage property the halting set is both sufficient and necessary.
* Requiring coverage instead on a computable list of programs, each either displaying infinitely many h's or reaching an anchor after finitely many h's, costs exactly binary diagonal avoidance in the worst case. One can even have a low equality diagram.
* With just the fixedness promise one gets a specific computable tree of finite decisions. A computable path is equivalent to an enumerable theory, even though a computable equality diagram is impossible in a consistent theory. In the version with fresh symbols, actual finite exhaustion in β would give such a path. The oracle lower bounds above do **not** apply to that tree.

The counts include zeros, i.e. terms with no abstraction reduct. In fact h itself has infinitely many β-fixed points by the [zero case](../formal/FrontierResearch/Address.lean#L321).

## 1. A family of protected tests

Write Ω = (λx.x x)(λx.x x). Pick pairwise different closed β-normal forms K,N₀,…,Nₙ₋₁. Use literal terms

    h = Ω K,                 bᵢ = Ω Nᵢ.

Each is unchanged by any β-reduction. The same is true of Ω. None reaches a binder. A prefix of length m means hᵐ u, with h⁰ u = u. An infinite display means that **for every** m the term has some β-reduct with this prefix length. All prefixes persist on reduction. A term cannot have a finite display ending at a binder, Ω, h or some bᵢ as well as a longer display. This follows by confluence, since none of the stated endings has a reduct of the form h v. Similarly finite displays with such endings agree in length and kind, distinguishing the different indices.

Test for a β-reduct hᵐ L, m ≥ 0, with one of the following endings.

| Ending L | Result |
| --- | --- |
| bᵢ for 0 < i < n | color i |
| any abstraction, Ω, or h | uncolored, with depth m |

Give **color 0** if no test ever succeeds. Thus b₀, all infinite displays, and many other terms have color 0. Classification, including depth when uncolored, is β-invariant by confluence and persistence. All colored terms are zeros. Prefixing any closed term by h preserves its color or increases its uncolored depth by one. Conversely the color of h u, when present, is that of u. Indeed h u cannot itself reduce to one of the endings at length zero.

At any position allow the extra rule

    c → bᵢ       when c is closed and has color i.                       (1)

Omit literal identity steps. In particular h bᵢ → bᵢ for **all** i. This is a rule about raw syntax using the β-only tests above.

### Replacement check

Consider a closed term with one marked closed colored subterm. Replace that occurrence by any closed term of the same color. Follow a reduction to a successful test with all residual marks, ignoring steps internal to them. The exterior steps replay with the new filling. No marked subterm ever supplies a binder. Copying and erasure need no special rule and an internal reduct retains its color.

No surviving mark can be inside an h of the prefix. Indeed the only closed subterms there not reaching a binder are h and Ω, both uncolored. The same inspection works inside Ω, h and strictly inside a bᵢ. Here closedness is essential. A normal tag can have an open variable-headed subterm. A mark in an abstraction body cannot invalidate the abstraction test.

It remains possible for a mark to occupy **a whole suffix**, including the ending. If so the suffix has its marked color. It cannot end in an uncolored test. In a positive color test i it has color i, so the replacement reaches some h-chain ending at bᵢ too. The length is allowed to change. Without such a mark the same successful test replays, preserving depth for the uncolored tests. Interchanging the fillings proves both directions and also invariance of color 0 by exclusion. In particular a newly visible h made by a surrounding context causes no problem.

This proves preservation in closed terms, including replacements made beneath binders. The rule also makes sense on open syntax, always with a closed redex. It is stable under substitution. Conversion in the combined system is therefore a λ-theory.

## 2. Joins and the count

The extra rule alone is strongly confluent. Disjoint steps commute. In a nested peak the inner step preserves the color of the closed outer redex, so it can still contract to the same answer. The same-site case is deterministic. For mixed peaks an internal β-step preserves the outer rule. An exterior β-step still fires after the replacement, and on the other side one can replace every surviving copy. This includes substitution in a body containing the closed redex. There is no overlap where a colored operator supplies a binder. Thus one β-step against one extra step rejoins by at most one β-step on the extra side and finitely many extra steps on the β side.

Iterating first over the extra steps and then over β gives commuting reflexive transitive closures. Each closure is confluent separately, so the union of the two closures has the diamond property. Its transitive closure is confluent. Thus equality has finite joins. This argument gives no computable test for (1).

Different bᵢ remain different by the tests. Every colored term is equal to its bᵢ. An uncolored term cannot be periodic since its depth increases with every h application. To use the test through conversion one can work at the closed common reduct, avoiding any issue about expanding to open terms.

Moreover h cancels. Each reduct of h x has the form h x′ with x →* x′, or is bᵢ with x →* bᵢ. Indeed h itself cannot change. At a first root replacement the then-current argument is closed and has the same color, and a bᵢ cannot change. The two shapes are disjoint. A join therefore gives a join of the arguments. This also works if an initially open argument becomes closed. We have proved the full periodic count and cancellation.

## 3. What it costs to cover infinite displays

A set is c.e. in an oracle U if one can enumerate it with U. The halting set 0′ allows decisions of all the tests in §1, hence enumeration of the rules and the whole theory. By settlement of x we mean that some hᵏ x is fixed, k ≥ 0. For injections this is equivalent to fixedness by cancellation.

Conversely, suppose equations are c.e. in U in **any** λ-theory on this syntax where h cancels and has exactly n distinct fixed classes, and every infinite display settles. Use n+1 different projections of arity n+1 as possible exits d. At least one is nonfixed since equating two projections equates any two closed terms.

Given a machine e, emit h at stage j and advance to j+1 if the machine has not halted within j steps. Otherwise return d. Use self-application with a numeral state and bounded simulation, with the test selecting the branch before the recursive call is needed. Equivalently use the [totalizer](../research/approaches/A019.md#a-general-waiting-argument) to return h applied to the next program's syntax or the chosen exit, on the code of e, d and j. The resulting β-equalities give literal prefixes by confluence and rigidity of h.

On nonhalting all n+1 starts have infinite displays. On halting the starts equal hᵐ d for some m, so at least one cannot settle. A search for settlement proofs for all starts using U therefore recognizes nonhalting. Ordinary simulation recognizes halting, proving 0′ ≤ₜ U. The same test works if coverage concerns only specializations of **open** productive programs. Use a free f in the emission instruction under λf, supplying it to the next program, and specialize to h. On divergence every open prefix is obtainable. No assumption about which answer receives an infinite display was used.

### Why the first version cost more to test

In the [first model](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7750562730) color 0 meant only an infinite display or a finite display ending at b₀. The remaining terms outside all colors have finite maximal h-prefix length. The same marked argument works. A mark occupying a suffix at any length forces a colored whole. Otherwise every prefix replays. At a terminal bᵢ suffix its color is preserved, and without any suffix hit all unbounded prefixes persist. Thus §§1–2 apply also with that alternative depth off the colors.

For that model, deciding equality with b₀ detects totality. On input e, run its computation at j before emitting layer j. Use a wait which returns λx y z.z on success and has no binder reduct on failure, applied to I, I, and h applied to the next call. This is ordinary simulation of partial computations by head reduction. On a first failure, the call at that position is a zero with at least three permanent arguments. It cannot be β-equal to Ω Nᵢ or Ω K v. Indeed a join would force the head of that zero, after stripping common arguments, to reach the binder on the left of Ω. Thus no further layer and no anchor is possible, even by internal reduction. On totality one gets an infinite display. Equality with b₀ in this first model is therefore Π⁰₂-complete, since the infinite display test is Π⁰₂ and reaching b₀ after some prefix is c.e. The alternative rule in §1 accepts the failed calls too.

## 4. What it costs to cover a computable list

Use the same literal h and anchors. Give a computable sequence of closed terms with the promise that each either has an infinite display or β-reaches hᵐ bᵢ for some m,i. In addition to the anchor equations, pairwise separation, cancellation and exactly n fixed classes, require every term in this list to settle. One may also require every periodic class to be fixed. The following conditions on an oracle U are equivalent.

1. For each such list there is a theory meeting the requirements with equations c.e. in U.
2. U computes a binary diagonally noncomputable function, meaning a total binary d with d(e) ≠ φₑ(e) whenever that value is defined. Here φ is a standard effective enumeration of partial computable functions.

**Necessity for one list.** In §3 replace the halt test by convergence of φₑ(e) and exit at b₀ or b₁ according to the output modulo 2. This gives a computable list satisfying the promise. Search for equality with some bᵢ. The search terminates by settlement, cancellation and exhaustion. Return 1 at index i = 0, and 0 otherwise. This works even if there are additional periodic classes. No computable d works by applying a program for d to its own index.

**Sufficiency.** Encode by one binary sequence the truth values of equations on all syntax. Impose the λ-theory rules including β, the closed cancellation rule, the anchor equations and inequations, and for every closed t require

    h t = t    implies    t = b₀ or … or t = bₙ₋₁.                      (2)

For the stronger variant also impose hᵏ t = t implies h t = t for k > 0. Impose fixedness of all list entries. Each violation has finite support and the violating patterns can be enumerated. This gives an effectively closed class, represented by a computable binary tree by testing at length s all forbidden patterns seen within s steps and entirely in the prefix. It is nonempty by §§1–2.

At any live prefix σ program an index e which returns the first bit whose child subtree is seen to have finite height. Finiteness of height is c.e. by checking successive finite levels. Thus choosing d(e) keeps a live child whether or not a failure is found. This computes an entire diagram, hence in particular an enumeration. The argument is uniform in the supplied list program on the promise. Nothing ensures confluent orientations for these diagrams.

One can even choose a **low** diagram D, meaning that the halting problem with oracle D is computable in 0′. Start with the nonempty effectively closed class above. At step e intersect the current class with the requirement that the e-th oracle program on e never halts. This is again effectively closed. Its emptiness is c.e. by the finite level test. Use 0′ to keep the intersection when nonempty and otherwise make no change. Then restrict to one still live prefix of length e+1 by the same test. The resulting D lies in all the retained classes and the construction records every jump bit. This directly proves the instance of the low basis argument used here. A low diagram can inherit the requirements of §4. The stronger coverage of §3 is impossible for a low diagram.

## 5. The smaller tree for actual fixedness proofs

Drop the list. Consider two languages separately.

* Use ordinary syntax with the terms of §1.
* Use fresh constants h,b₀,…,bₙ₋₁. The symbols are rigid under substitution, including h in an application. The preceding model works verbatim with the uncolored endings a binder or h, and no Ω test. There are now no proper subterms of the symbols.

In either case take the least λ-theory containing the anchor equations and closed under cancellation of h on closed inputs. Allow additional ground equations in this closure. There are effective finite proof codes. A proof may use cancellation after a congruence step and a congruence step after cancellation. The following computable finitely branching tree uses only **positive** proof searches.

1. Visit all candidate finite proofs infinitely often by a fixed effective schedule. At a node use just the additional ground equations previously entered on that branch.
2. Reject if the current proof shows an equality of different anchors. If it proves h t = t for any closed t, branch over the n possible equations t = bᵢ to add. Otherwise take a dummy step.
3. For the variant with no proper periods, include the Horn rule hᵏ t = t implies h t = t for each k > 0 in every proof system.

A path computable in U exists iff there is a theory with equations **c.e.** in U satisfying the indicated requirements of (2), separation, cancellation and the anchor equations. Given a path, enumerate the closure along it. Every proof using the union already occurs at some finite stage, and a later visit handles it. Conversely, stay within the given theory by searching its enumeration for a correct answer on each actual proof. This terminates by (2) and cannot cause a later rejection. This equivalence requires choices for proofs created by earlier decisions too. Just classifying fixedness in the initial closure would leave a gap.

There is a path by §§1–2. The complete diagram from §4 can compute one, but requiring a computable **diagram** would be too much even without (2). A decision for equality in a consistent theory would give a total computable test distinguishing two β-classes and invariant under β on all inputs, impossible by [precompleteness](marked-answers.md#2-what-a-classifier-can-see).

### The implication for pure β

Take the fresh-symbol tree **allowing other periods**. If there is any closed F with exactly n fixed classes in β, take a closed injection H with that same count by the [injection lift](../research/claims/C010.md). Interpret h by H and bᵢ by an exhaustive list of different H-fixed representatives. Compare the interpreted terms by pure β. This gives a c.e. theory satisfying every requirement. An arbitrary closed term of the enlarged language interprets to an ordinary closed term, so (2) holds for it. This is where **actual exhaustion** enters. Merely matching a family of named terms would not suffice.

Thus one way to exclude finite counts above one would be to prove that for each n ≥ 2 this particular tree has no computable path. A path need not interpret its symbols by ordinary closed programs. Equations true in the theory it enumerates need not be true after a proposed interpretation. Also, no substitution for an existing literal Ω K was made in this argument.

There is some automatic protection in the fresh-symbol tree. For **every** path the theory obtained by the forward construction agrees exactly with β on terms free of the new constants. Indeed interpret h by a closed injection with a unique fixed class and all bᵢ by its same solution. Such an injection is given by the [lift](../research/claims/C010.md) of a constant function. Inductively every chosen equation holds under that interpretation since the interpreted input is fixed, regardless of which i was chosen. All proof rules are sound there. This interpretation need not separate the anchors. The same lift of a constant has just one periodic class, so this proof includes the variant forbidding proper periods.

**Remaining question.** Can a program continue to choose a consistent color whenever the evolving proof system actually certifies a fixed input? A diagonal exit to a different answer works in §4 because a choice is owed even when no fixed proof has been obtained. In §5 a stream that waits forever can simply stay outside the obligation to choose. No decision about the existence of a computable path or a solution to Q001 follows here.
