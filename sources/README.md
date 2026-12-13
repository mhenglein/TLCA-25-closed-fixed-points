# Source notes and bibliography

Checked 13 December 2026. Page numbers for MPSS refer to the linked author PDF. Hashes identify the bytes read over HTTPS. No papers are redistributed.

* B. Intrigila, [TLCA problem 25](https://tlca.di.unito.it/opltlca/problem25.pdf), submitted 2000, sheet updated 5 February 2014, p. 1. See also the [anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html). It specifies a combinator and λβ, and cites the normal-point dichotomy. SHA-256 `c279862d2b7813b2119a525476f7928f5ac6830bafa84090e3689a95572049e2`.
* B. Intrigila and E. Biasone, [On the number of fixed points of a combinator in lambda calculus](https://doi.org/10.1017/S0960129500003091), MSCS 10 (2000), 595–615. Publisher abstract, p. 595, checked against TLCA and MPSS p. 1. A normal fixed point suffices for the dichotomy. The body of this proof has not been independently verified here. Passing from a normalizable closed point to its normal reduct is valid by congruence and preservation of closure.
* G. Manzonetto, A. Polonsky, A. Saurin and J. G. Simonsen, [The fixed point property and a technique to harness double fixed point combinators](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf), [J. Logic Comput. 29 (2019), 831 ff.](https://academic.oup.com/logcom/article-abstract/29/5/831/5528041). SHA-256 `150852c0dbbb108ec744f7a7fee35cf8d9c030690cd7c597387abff7847ba72b`.
  * pp. 1–2, 7–8 distinguish all points from closed points and exhibit parameterized Turing combinators. Lemmas 3.1–3.2 and Theorems 3.5–3.6, pp. 10–12, separate fresh **variables**. Applying distinct combinators to F can destroy separation.
  * Proposition 4.2, p. 13, gives uniqueness if a canonical point Y F normalizes. This alone does not handle a normal point of unknown origin. Proposition 4.4, pp. 14–15, gives infinitely many closed points for closed F with no reduct that is an abstraction. Theorem 4.7, p. 17, treats a recurrent zero point. Every reduct of a recurrent term reduces back to it. For closed terms zero means no reduction to an abstraction.
  * p. 19 describes Plotkin terms P. Every reduct of P x retains fresh x, yet P M =β P I for every closed M. Corollary 5.3 and Proposition 5.6 in §5 use sensible theories, which identify all unsolvables. Their finite examples do not settle pure β.
* R. Statman and H. Barendregt, [Applications of Plotkin-terms](https://doi.org/10.1017/S0956796899003548), 1999, Theorem 1.5, Definition 2.3 and Propositions 2.4 and 2.9. A combinator can identify inputs according to an effective family of disjoint enumerable β-closed sets. The kernel of a map alone does not tell us which inputs equal their images.
* H. Barendregt, [Constructive proofs of the range property in lambda calculus](https://hdl.handle.net/2066/17244), TCS 121 (1993), 59–69. See also MPSS p. 2, citing Barendregt's book Theorem 20.2.5. Pure β is recursively enumerable. A closed definable map with finite range on closed inputs modulo β must be constant.
* B. Intrigila and R. Statman, [Lambda theories allowing terms with a finite number of fixed points](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/lambda-theories-allowing-terms-with-a-finite-number-of-fixed-points/A0A2C202F8EB9D6AD67C7A97FB30AE9E), online 2015. Other theories need separate analysis.

Initial discovery used the titles, author names, closed fixed points, TLCA 25, and combinations with Lean, arXiv, Hexagon and GitHub. Empty repository searches and the [OpenTCS listing](https://opentcs.cc/problems/the-number-of-fixed-points-of-a-combinator/) are discovery aids only. No priority inference.

### Later work checked for scope

* A. Polonsky, [Fixed point combinators as fixed points of higher-order fixed point generators](https://doi.org/10.23638/LMCS-16(3:7)2020), 2020. The objects are generators acting on fixed point combinators.
* G. Manzonetto, [A Lambda Calculus Satellite](https://doi.org/10.4230/LIPIcs.FSCD.2023.3), 2023, p. 3:6, chapter 10 synopsis. Separates the range theorem for β from the fixed point counterexample for sensible theories.
* [Ohana Trees](https://doi.org/10.4230/LIPIcs.FSCD.2025.12), 2025, and [Lambda Galore](https://doi.org/10.1007/978-3-032-22730-0_13), 2026, were flagged in the independent search. Their scope is λI semantics and models, respectively. No result here relies on either paper.
* X. Peng, [Double Fixed Points and Uniform Universal Generators](https://hexagonmath.org/pdf/2612.01327v1), v1, 12 December 2026, pp. 1–2, Theorems 1.1–1.3, [repository](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators). Claims separation for specific generator sequences starting from one fixed point combinator and a recurrent uniform generator. Distinct generators need not remain distinct after application to an arbitrary F. Read for scope only. Its Lean proofs have not been replayed here.

### First argument at the head

On 13 December 2026, the search was repeated with “head variable”, “solvable”, “head normal form”, “fixed points” and the authors' names. We did not have full-text coverage of Intrigila–Biasone, and the search does not establish priority. The parameter in [C002](../research/claims/C002.md) plays the role of the parameter in MPSS Example 2.7. Here it is passed through the specialized self-application for the body of F. MPSS Proposition 4.4 assumes that F cannot reduce to an abstraction, whereas C002 requires an abstraction with a specific head. Neither result subsumes the other.

### A normal combinator can carry any fixed set

* D. Grinberg, [Math 235 notes, solution of Exercise 7.7.1, pp. 761–762](https://www.cip.ifi.lmu.de/~grinberg/t/20f/mps.pdf#page=762), Fall 2020 course, consulted 13 December 2026. The fixed sets of two opposite composites are in bijection. The solution explicitly dispenses with finiteness. In C003 both maps act on closed β-classes. We prove the restricted inverse laws directly.
* K. Bimbó, [Combinatory Logic, §2.3](https://plato.stanford.edu/entries/logic-combinatory/#ExisFixePoinCombComp), Stanford Encyclopedia of Philosophy, revised 5 November 2024. Background for bracket abstraction. We use I for the bound variable, K for every other leaf, and S for each application. No η optimization is allowed. The interpretation lemma is proved in Lean.
* The translation uses a Church encoding of finite trees. C003 concerns the fixed **function** at one type. The normal-point theorem in the first two sources of these notes concerns a fixed **solution** in normal form. Searches on 13 December 2026 for simply typable combinators, fixed-point counts, translations to application trees and TLCA 25 did not establish priority for the combined statement. No originality claim is made.

### Projecting reductions through open substitutions

J. Endrullis and R. de Vrijer, [Reduction under Substitution](https://joerg.endrullis.de/assets/papers/lambda-reduction-under-substitution-2008.pdf), 2008, consulted 13 December 2026. See Theorem 6 for reduction under substitution, Lemmas 15 and 17 for leading variables, [Theorem 22, PDF page 11](https://joerg.endrullis.de/assets/papers/lambda-reduction-under-substitution-2008.pdf#page=11) for perpendicular lines with an open variable, and Theorem 23 on page 12 for finitary sequentiality. The authors credit van Daalen for the reduction lemma. Their Theorem 22 requires exact β-equalities with a fresh variable. Statman and Barendregt Proposition 1.13 gives a counterexample to the closed replacement of that premise. C004 uses a finite observation on each of two open terms. The Lean projection and confluence argument proves the form needed here directly.

The independent search for issue 8 looked for a fixed-point count theorem assuming different Böhm trees, including later references to the two main papers. No matching statement was identified in the sources consulted. Intrigila and Biasone remains accessible here only in abstract, so this does not settle priority.

D. Sangiorgi and X. Xu, [Trees from Functions as Processes](https://lmcs.episciences.org/4785/pdf#page=4), LMCS 14(3:11), 2018, Definition 2.1, p. 4. Consulted 13 December 2026 for the distinction between Lévy–Longo and Böhm trees. A view here can see any finite number of λ binders even without a head normal form. In particular, different Böhm trees give different views. At the first differing node, expose the path to it and a head normal form where available. Record its binders, head and argument count and leave all its children as holes. The other tree either lacks that head or disagrees there. The Lean result uses the finite syntax in [C004](../research/claims/C004.md) directly. It does not formalize a separate infinitary tree model.

The statement of the normal-point corollary is credited to Intrigila and Biasone. The proof here obtains it from a no-hole view. The parameterized recursions are related to MPSS Example 2.7, combined with the normal encoding in C003 and a fresh-variable argument. The Lean proof does not import the external theorems on sequentiality or the normal-point case.

### Recurrence and the number of classes

The [MPSS author PDF, Theorem 4.7, p. 17](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=17), requires a recurrent **zero** fixed point for the conclusion that F is constant or the identity modulo β. [Example 4.8(1), p. 18](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=18), gives F = λx y.y (x I), which fixes every λy.y Z. The worked example in [C005](../research/claims/C005.md) specializes Z to Ω and Ω Ω. Recurrence without the zero restriction suffices here for the count, without the structural conclusion on F.

[Endrullis and de Vrijer, Theorem 22, PDF p. 11](https://joerg.endrullis.de/assets/papers/lambda-reduction-under-substitution-2008.pdf#page=11), applies to the two exact open equations on page 3 of the recurrence proof. The opposite name is genuinely free in the substitution problem, and the targets are closed. The formal proof derives this application directly from projection and confluence. A further search on 13 December 2026 using recurrent fixed points, combinators and the original citations did not identify a resolution of the general counting question. The full Intrigila and Biasone proof is still outside this review. No priority claim.

### Proofs involving Plotkin terms

R. Statman and H. Barendregt, [author PDF](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf), checked 13 December 2026. SHA-256 `cf917e82ece714be482053eacaf96df7c2104477bb435b2e145d2480b171ff5b`. Theorem 1.5(ii), p. 2, gives a conditional representation when the proposed blocks have yet to be proved disjoint. Definition 2.3 and Proposition 2.4 on pp. 7–8 supply the stage unfoldings used in [A005](../research/approaches/A005.md). The trailing Gₖ stays in the second unfolding. Lemmas 2.7–2.8 and Proposition 2.9 on pp. 9–10 analyze equalities of outputs using standard reductions. That analysis starts from two applications of the constructor. A fixedness proof can start with an arbitrary term as one side.

### Universal generation

* R. David and K. Nour, [About the range property for ℋ](https://lmcs.episciences.org/849/pdf#page=17), LMCS 10(1:3), 21 January 2014, p. 17, remark after Proposition 5.1. Checked 13 December 2026. Their universal generator can produce every closed term as a literal subtree, whereas their weak witness need only exhibit a reduct of the target. The proof of [C006](../research/claims/C006.md) uses the exact target. Their proposition concerns a range problem for ℋ and supplies no counting theorem for pure β.
* [MPSS, p. 19, footnote 6](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19), gives an example of a recurrent universal generator using an enumerator. This prevents a general inference from generation to nonrecurrence. C005 and C006 use separate sufficient conditions.
* [TLCA problem 10](https://tlca.di.unito.it/opltlca/problem10.pdf) asks for a uniform generator. That stronger specification fixes one context for all targets. C006 allows arbitrary positions and contexts, and does not invoke a uniform-generation result.

Searches on 13 December 2026 combined universal generators, subterms, recurrence, combinators, closed fixed points and the principal authors. Checks also covered the titles on aiXiv and Hexagon returned by the searches. We did not identify a resolution of the general closed question or establish priority for this criterion. The original 2000 paper remains covered only at abstract level.

### Preserving all counts

[C007](../research/claims/C007.md) uses the ordinary definition from David and Nour, the opposite-composite bijection described under C003, and the directed S,K,I compiler from C006. Its generator has separate arguments for building each tree and retaining a copy of the generator. The occurrence may be at a different location for each target. The 2026 preprint mentioned above concerns a uniform generator with recurrence. The term constructed here cannot return after a specified step. The paper makes no priority claim about the generator construction or the counting reduction.

### Computable maps of β-classes

Checked 13 December 2026 for [A006](../research/approaches/A006.md). A computable transformation of **codes** may depend on the syntax of a closed input. It must give equivalent outputs on equivalent inputs. This need not be an application in the λ-calculus.

* V. Yu. Shavrukov, [Remarks on Uniformly Finitely Precomplete Positive Equivalences](https://eprints.illc.uva.nl/id/eprint/1336/1/ML-1993-12.text.pdf#page=23), ILLC ML-1993-12, August 1993. Proposition 5.1 on printed pp. 19–20, PDF pp. 23–24, covers every nonempty enumerable saturated subset of a uniformly finitely precomplete positive equivalence. Such a subset can be prescribed as the fixed set of an endomorphism in the sense of computability theory. The extra condition for the empty case is irrelevant here. SHA-256 `1b0eedd4bfc062f31fb661076b71b446920cc4f41dccc7c2aadc39fae618a86e`.
* H. Barendregt and S. A. Terwijn, [Fixed point theorems for precomplete numberings](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=3), author copy dated 21 July 2020, Definition 2.1 on p. 2 and examples on p. 3 including footnote 2. The example is closed λ-terms modulo β. The discussion on p. 3 credits A. H. Lachlan, *A note on positive equivalence relations* (1987), pp. 43–46, for computable isomorphism of nontrivial precomplete computably enumerable equivalence relations. We use this via the authors' account. Shavrukov's direct result does not need the isomorphism. SHA-256 `f63b1b50de04afe580baf9cd8ac69bbd43e39e5c6567b25c5228fc1ed445d7c7`.
* Statman and Barendregt, [author copy, pp. 1–4](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=4), cited above. Definition 1.1 permits two indexed blocks to be equal. Definition 1.6 specifies a morphism. Proposition 1.9 excludes a general representation by application. Corollary 1.10 represents the graph by equality of **two** applications. The inverse needed to turn this into the single application in Q001 is not provided.

The search included precomplete equivalences, fixed sets of endomorphisms, closed terms, Plotkin terms, Intrigila and recent λ-calculus fixed point papers. The earlier abstract result takes precedence. No inference about the unsolved single-application step follows from the absence of a result in those searches.

### Observing a solution after decoding

[C008](../research/claims/C008.md) uses the open perpendicular lines theorem of Endrullis and de Vrijer cited above, in the form proved in C005. The equations leave one slot free. The proof would not follow from equations tested only at closed inputs. The example uses the generator of C007. MPSS Proposition 4.4 already implies infinitely many classes for the underlying function Ω. The example tests what can be seen after adding the generator to the solutions.

The search on 13 December 2026 included closed fixed points, observers, contexts, recurrent points, universal generation, Intrigila, TLCA 25 and preprints. We found no general resolution via this test. This check does not establish priority.

### Outputs that retain an inert argument

For [A007](../research/approaches/A007.md), checked the MPSS author copy again on 13 December 2026 against the SHA-256 above. [Section 4.2, pp. 13–14](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=13) distinguishes never becoming an abstraction from the stronger condition for every instance under substitution. They coincide for closed terms. [Proposition 4.4, pp. 14–15](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=14) explicitly covers closed solutions when the function belongs to their set Z and is closed. This is the source of the infinite count for Ω U. The abstraction in A007 has the same action on closed arguments by β.

### Stable positions

[C009](../research/claims/C009.md) gives a proof of the closed part of MPSS [Proposition 4.4, pp. 14–15](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=14). Their proof follows a sequence of applications and identifies a parameterized Turing combinator. The present construction uses an unused binder, a normal tag and one position that can also descend under binders or to the left. The positions are required to survive for all fillings. The proof of the property after substitution includes a separate check for this reason.

Searches on 13 December 2026 combined the question and authors with stable occurrences, closed arguments, zero terms, guarded recursion, unsolvable heads and fixed point combinators. These did not identify a solution of the unrestricted counting problem. They do not establish novelty of the sufficient condition.

### The order of equalities

For [A008](../research/approaches/A008.md), checked the author PDF of [Statman and Barendregt, pp. 7–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7) again on 13 December 2026, with the same SHA-256 as above. The induction in Proposition 2.9 uses two standard reductions ending at one common reduct. The argument does not specify a sequence of mergers of arbitrary components of the evolving equivalence relation. Shavrukov's earlier fixed-set result cited under A006 concerns code maps. A008 gives a specific staged presentation of a code map and analyzes the stronger conditions imposed by that presentation. It gives no finite example above one for a combinator.

Searches included Plotkin terms, injectivity, functions with finite fibers, fixed points, Statman, Intrigila and closed λ-terms. The absence of an applicable scheduling result in these searches does not establish priority.

### One injective transformation

For [C010](../research/claims/C010.md), checked [Statman and Barendregt, Definition 1.1, pp. 1–2, Proposition 1.4 and Theorem 1.5(i), p. 2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2) on 13 December 2026. The author PDF hash is listed above. This is the mathematical source for the existence of C. The authors credit the underlying result to Statman (1998).

Their V-partition is indexed by a computably enumerable set of indices. The blocks are β-closed among closed terms. Intersecting blocks must be equal. Covering and inhabitedness are extra conditions in Definition 1.2. In Theorem 1.5(i) equality of the inputs is retained even for inputs in no block.

For each syntactic pair of closed G,Z, compile an index for a program on a candidate t. Reject ill-formed inputs by running forever. On a closed input, search in parallel for closed X, positive d and finite β-conversions witnessing t =β ⟨G,X⟩, Gᵈ X =β X and L X =β Z. Halt on success. Each proof is a checkable finite sequence with bound variables handled up to renaming. The resulting indices form an enumerable set as G,Z vary. Neither a decision on periodicity nor an enumeration without repeated blocks is needed. Saturation and equality of intersecting blocks are proved in [the paper](../output/pdf/injective.pdf) and [Lean](../formal/FrontierResearch/Injective.lean#L85). The published theorem gives exactly the displayed [kernel assumption](../formal/FrontierResearch/Injective.lean#L109) for some closed C. We then use ordinary fixed points twice, with no self-reference at the level of the enumerators.

On 13 December 2026 the integrator and an independent reader searched for injective combinators, unique closed fixed points, periodic points, Plotkin terms and the closed fixed point property. This included the [TLCA anthology](https://tlca.di.unito.it/opltlca/opltlca.pdf#page=19), the MPSS results above and searches combining the authors with these terms. No general solution was identified. The source coverage limits above still apply. This reduction makes no publication priority claim.

### Adding normal preimages

For [C011](../research/claims/C011.md), 13 December 2026, use [Definition 1.1 and Theorem 1.5(i) on pp. 1–2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2) of the same 1999 Statman and Barendregt paper, with the provenance and hash above. The normal data construction uses the bracket abstraction rules cited for C003. This is a new application of those ingredients within this project, with no claim about priority.

For each G,Z use the same program enumeration as for C010, replacing L by D and also accepting, in place of periodicity, a finite conversion proof between x and some member of the finite list of anchors. Both alternatives require D x =β Z. A program can interleave the two searches, including when the list is empty. The actual closed syntax is available to the enumerator. The constructed λ-term does not quote its argument. [Realizes](../formal/FrontierResearch/Anchors.lean#L132) states the exact conclusion required of the external theorem. The proof of the [stage characterization](../research/approaches/A008.md) is separate.

### Left inversion and closed fixed classes

* I. Margaria and M. Zacchi, [Right and left invertibility in λ-β-calculus](https://www.numdam.org/item/ITA_1983__17_1_71_0.pdf#page=13), RAIRO Informatique théorique 17(1), 1983, pp. 71–88. Checked 13 December 2026, especially Lemma 2.1.4 on PDF p. 11 and Theorem 2.1.1 on PDF p. 13. They study existence and multiplicity of inverses. Counting the left inverses of F is a different problem from counting the solutions of F X =β X. We use no classification theorem for inverses.
* C. Böhm and E. Tronci, [X-Separability and Left-Invertibility in lambda-calculus](https://lics.siglog.org/1987/BhmTronci-XSeparabilityandLef.html), LICS 1987, pp. 320–328. Abstract consulted 13 December 2026 for scope. Its βη left-invertibility result is outside the β-only proof here.

[C012](../research/claims/C012.md) uses the parameter idea of MPSS Example 2.7 and the projection method cited above for C004. The two closed probes permit a direct proof by tracking Ω. The relevant identity follows by reduction even for an open argument. This does not use an unrestricted closed-instance rule. Searches combining fixed-point counts, TLCA 25, left inverses, retractions, combinators and the authors of the original sources did not identify a solution to the full question. The coverage limits in the initial audit still apply. No priority claim.

### Eventual constancy

For [C013](../research/claims/C013.md), 13 December 2026, compare the [TLCA statement](https://tlca.di.unito.it/opltlca/problem25.pdf), [Intrigila and Biasone, p. 595](https://doi.org/10.1017/S0960129500003091), and [Manzonetto, Polonsky, Saurin and Simonsen, Proposition 4.2, p. 13, and Theorem 4.7, p. 17](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=13). The TLCA sheet and publisher abstract give the normal-point **count** result. An iterate constant on all closed inputs implies uniqueness. The abstract does not tell us whether the original proof already obtains the iterate conclusion. The full Intrigila and Biasone article was not available for comparison. The MPSS propositions have hypotheses on the canonical solution or a recurrent zero point. Our earlier reading and PDF hashes are above. A new web text lookup of the MPSS author PDF did not return the document.

Searches for iteration, constant powers, periodic points, recurrent points and the authors of the earlier results did not yield a complete classification. A related terminology occurs in [Polonsky, Fixed point combinators as fixed points of higher-order fixed point generators](https://lmcs.episciences.org/6659/pdf#page=9), 2020, Proposition 5.6. That paper studies generators acting on fixed point combinators. It has a different domain from iteration on all closed inputs here. No priority claim.

The step comparing two lines uses the open perpendicular lines result cited above under [reduction under substitution](#projecting-reductions-through-open-substitutions). In C013 the free variables are present after cutting finite reduction histories. The earlier disproof of the all-closed replacement of this lemma still applies.

### Finite iterates at Ω

[C014](../research/claims/C014.md), 13 December 2026. See [David and Nour, p. 17](https://lmcs.episciences.org/849/pdf#page=17) for literal generation and [MPSS, Example 2.7](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7) for parameterized fixed point combinators. A generating term can lose a particular subtree when reduced. We quantify over all representatives of the observed iterate. Our proof uses [the particular persistent generator](../formal/FrontierResearch/AllPoints.lean#L99), [padding](../formal/FrontierResearch/Generator.lean#L158), [reflection through Ω](../formal/FrontierResearch/Probes.lean#L79) and [simultaneous equations](../formal/FrontierResearch/Probes.lean#L344) proved in this repository.

[Polonsky, Definition 4.4, p. 7:6](https://lmcs.episciences.org/6659/pdf#page=6) tests when a variable is absent in an iterate in the study of fixed point generators. Here the hypothesis is a finite count for one closed function and the conclusion concerns literal closed subterms in β-reducts starting at Ω. The sources and searches discussed under universal generation and eventual constancy do not decide whether this statement was previously known. No priority claim.

### Delayed identifications

For [A011](../research/approaches/A011.md) the integrator reread Statman and Barendregt, [Definition 2.3 and Proposition 2.4, p. 7](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7), and [Lemmas 2.7–2.8 and Proposition 2.9, pp. 9–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=9), on 13 December 2026. The SHA-256 matches the earlier author PDF. The converse uses a pair of standard reductions to a common reduct and a bound on their lengths. Its conclusion is membership in the input relation. That relation includes the enumerated pairs, which need not be β-equivalences. It is stronger information to have an actual standard reduction than an abstract cost on a diagram. We have no result excluding all procedures that inspect the reduction itself.

### Complete orbits

Checked 13 December 2026 for [C015](../research/claims/C015.md).

* [The Lambda Calculus, Appendix on Recursive Functions](https://plato.stanford.edu/archives/Win2023/entries/lambda-calculus/recursive-functions.html), Stanford Encyclopedia of Philosophy, Winter 2023 archive, final theorem attributed to Church. This supplies the conventional representation of the total numerical operations on page 2. Codes use natural numbers, including for finite pairs. The comparison of two finite reduction scripts only needs total recursion. The unbounded search is run one candidate at a time. The Lean implementation instead builds its particular finite operations from scratch, using [binary data](../formal/FrontierResearch/Data.lean).
* Compare [Neil D. Jones, Computability and Complexity, §14.3](https://hjemmesider.diku.dk/~neil/comp2book2007/book-whole.pdf#page=247), Theorems 14.3.4–5, on obtaining program indices using self-reference. No assumption that a closed term can inspect the syntax of its arguments is needed. We use the code of a program applied to literal data, with the program's own code as part of that data. The displayed calculation verifies this particular self-reference directly.
* The input partition for the **last example only** is the one used in [C010](../research/claims/C010.md), from [Statman and Barendregt, Theorem 1.5(i), p. 2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2). It preserves periods and gives an injective map with a value outside the image. The existence of the partition term is external to Lean and is a visible hypothesis in that example.
* [Intrigila and Statman, On Henk Barendregt's Favorite Open Problem](https://www.cs.ru.nl/barendregt60/essays/intrigila_statman/art14_intrigila_statman.pdf#page=6), Definition 1 on PDF p. 6, concerns periodic application to a list of sequences in the study of a range problem. It is different from repetition of forward iterates in pure β.

Further searches covered closed fixed points of combinators, complete and backward orbits, periodic points, precomplete numberings, the names in the initial sources, arXiv, Hexagon and GitHub. The retrieved records did not resolve the closed β question. This does not establish priority. See the access limitations in the initial source review.

### Labels on directed reducts

Checked 13 December 2026 for [A013](../research/approaches/A013.md).

* A. Visser, *Numerations, λ-calculus and arithmetic* (1980), Theorem 2.5, as cited and stated in C. Berline, G. Manzonetto and A. Salibra, [The Visser topology of lambda calculus, p. 5](https://www.irif.fr/~gmanzone/papers/bms.pdf#page=5), Definition 3.1 and Proposition 3.2, reference 29 on the last page. The definition includes closed terms. Two nonempty β-closed complements of computably enumerable sets must intersect. This is the published theorem used in the argument about two maps on a quotient. I checked the later statement, not the original 1980 chapter. SHA-256 of the author PDF `a7a401aa0b00c2ef6c677f5705f168f2a4f67ef28e21a5da94618c0140d67f25`.
* R. Statman and H. Barendregt, [pp. 6–8](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=6), Definitions 2.2–2.3 and Proposition 2.4, and [pp. 9–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=9), Lemmas 2.7–2.8 and Proposition 2.9. The two expansions are from the paper. The formal sum in A013 concerns only the displayed expansion rules. The published converse at a fixed stage decodes the input up to a relation already containing β. SHA-256 `cf917e82ece714be482053eacaf96df7c2104477bb435b2e145d2480b171ff5b`.
* B. Intrigila and R. Statman, [The Omega Rule is Π¹₁-Complete in the λβ-Calculus](https://lmcs.episciences.org/1147/pdf#page=7) (2009), Definition 2.5 and Proposition 2.6 in §2. The canonical proofs there concern the theory with the ω-rule and use βη confluence terms in a specified set. They do not supply a decreasing rank for the raw β label assignments considered here. SHA-256 `2a9842a31dd0ec1fbfb5ee94610aa7c5134ba30ea4a52a2331c5f2dd1ca9e82c`.

Searches included Plotkin terms, kernels, canonical proofs, Visser topology, finite fixed sets and the closed β question. No priority conclusion.

**Notation check for A013.** On p. 7 the paper writes Hₖ[ ] = Fₖ[ ]Gₖ. Our Bₖ(M) means Hₖ[a M] in that notation. The proof on p. 10 uses residuals Dₖᵠ[M] whose initial form in Definition 2.5 already includes the marker a. To avoid switching conventions, the fixed-stage argument in A013 puts both reducts back in the common prefix of the closed combinator on p. 7, and invokes the kernel conclusion for that combinator on closed inputs.

### Words on conversions

Checked 13 December 2026 for [A014](../research/approaches/A014.md).

* M. B. Nathanson, [Arithmetic functions and fixed points of powers of permutations](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2023-208.pdf#page=2), published online 29 April 2023, §1, PDF p. 2. Conjugacy on a countable set is determined by cycle counts, including infinite multiplicities. The permutations used here have no infinite cycles. A014 gives an explicit matching for the powers and proves its effectiveness. Author PDF SHA-256 `4503239e7188d4497361d5e53c979eddcfcbe9f716dc28724a02d9db14b29d56`.
* M. Cavaleri and A. Donno, [On cospectrality of gain graphs](https://www.degruyterbrill.com/document/doi/10.1515/spma-2022-0169/html), *Special Matrices* 10 (2022), Theorem 3.3 and equation (3.2). Compare the standard change of vertex values and simultaneous conjugation of products along closed walks. The argument in A014 proves the needed update directly for a growing graph with loops, reverse edges and several edges between two vertices. The additional requirement is to keep every previously issued word valid even when a different period is discovered later.
* The [Visser theorem](#labels-on-directed-reducts) rules out nonconstant total computable numerical functions on syntax invariant under closed β. The [representation theorem](#complete-orbits) supplies the bounded computations in the stronger argument about partial algorithms. That argument tests codes of all history positions up to the current depth. [C015](../research/claims/C015.md) tests the start. The additional tests and word arguments of A014 are mathematical and have not been formalized here.

The searches included computable cocycles, equivalence relations, precomplete numberings, group words on reductions, permutations, group-labelled graphs and fixed points of closed λ-terms. They did not establish a priority claim.

### Parallel exposure times

Checked 13 December 2026 for [A015](../research/approaches/A015.md).

* J.-J. Lévy, [Redexes are stable in the λ-calculus](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=3), author manuscript dated 14 May 2013, §2, pp. 3–4. The labelled contraction and the substitution convention appear on p. 3. Propositions 2.1–2.2 track residual and created redex names. [Theorem 2.3 and the three creation cases](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=4) give confluence and the brackets on the creator's name. We use the displayed rules with both brackets increasing a date by one. Author PDF SHA-256 `e83dcd448ef813e70922906c09fd5c9710ef67464e6628da951aced918c22b01`.
* J. Endrullis, D. Hendriks, J. W. Klop and A. Polonsky, [Discriminating Lambda-Terms Using Clocked Böhm Trees](https://lmcs.episciences.org/880/pdf#page=11), LMCS 10(2:4), published 23 May 2014. Definition 4.1 counts head steps. Proposition 4.5 gives acceleration. [Definitions 4.7–4.8 and Proposition 4.9](https://lmcs.episciences.org/880/pdf#page=13) concern simple terms. A015 counts parallel rounds to an entire prefix, so the argument there needs its own invariance check. PDF SHA-256 `185e673201ad572fe1293efa0e023b696f756334bf85872419693ad0ce17cd83`.
* [MPSS, pp. 7–8](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7), Definition 2.5 and Example 2.7, hash above. Reducing is stated for a given fixed point combinator applied to a fresh variable. A015 asks about **any** representative of a closed fixed class for a specified L, permitting more than one layer. The [Visser theorem](#labels-on-directed-reducts) applies to closed g only after the construction supplies a fixedness proof for every g.

Searches included clocked Böhm trees, full developments, Lévy labels, reducing and terminal fixed point combinators, and parallel cost. The finite graph calculation uses the elementary maximum cycle mean bound, proved directly. No priority claim.

### An involution on a range

Checked 13 December 2026 for [A016](../research/approaches/A016.md).

* [Statman and Barendregt, pp. 1–2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2), Definitions 1.1–1.2, Proposition 1.4 and Theorem 1.5(i). The uniform enumeration here is finite. The selected blocks are closed under β, disjoint and do not have to cover all closed terms. The theorem retains equality outside the blocks. The separate [graph theorem on p. 4](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=4) uses two applications. It does not give a retraction.
* [Barendregt and Terwijn, pp. 2–3](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=3), Definition 2.1 and the closed β example with footnote 2. Apply precompleteness to the single partial function that runs program e on e. Use effective codes enumerating closed terms with translation to and from ordinary closed syntax. Translating enumeration indices back can also be done by searching the enumerable equality relation. This use gives an algorithm on syntax. The [earlier fixed-set theorem of Shavrukov](#computable-maps-of-β-classes) already covers prescribed positive finite counts for code maps. Both author PDF hashes match the entries above.
* The [Visser topology statement](#labels-on-directed-reducts) applies to the preimage-choice and commutation obstructions. Induct on the number of sets for the finite version. A finite intersection of complements of enumerable β-closed sets is again such a complement.

Searches included closed idempotents, involutions, retractions onto ranges of combinators, Plotkin terms and the fixed-point count. We found no justification for promoting a computable retraction of β-classes to a closed term in this construction. No priority inference.

### Checking the range criterion

13 December 2026 · [C016](../research/claims/C016.md). The input to [SwapLabels.Realizes](../formal/FrontierResearch/SwapLabels.lean#L28) is the restriction to Church pairs of [Statman and Barendregt, Definition 1.1 and Theorem 1.5(i), pp. 1–2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2). The [A016 source check](#an-involution-on-a-range) applies with n selected off-diagonal swap blocks plus the diagonal. Equality of two Church pairs is equivalent to equality of their two coordinates by applying the projections in one direction and congruence in the other. Hence the paper's finite family yields precisely the disjunction in [PairRel](../formal/FrontierResearch/SwapLabels.lean#L23). Neither the retraction nor either of its two laws is taken from this source. The closure convention remains that of [MPSS, pp. 1 and 7](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7). The unrestricted question remains open in this work. No priority claim.

### Simultaneous labels and retraction

Checked 13 December 2026 for [A017](../research/approaches/A017.md).

* A. Marks, [Computability theory, Theorem 6.1](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=32), notes dated 25 February 2024, printed p. 32. Kleene's recursion theorem applies to a total computable function on program indices. Its conclusion identifies the partial functions computed at two indices. It imposes no minimality on the resulting relation and no syntactic identity of the indices. The one-line diagonal argument uses a program computing the index transformation on a self-application simulator. PDF SHA-256 `3d73eae796544d98c6d49de909a61cff85dc79443e07c233bc6e195dc3f59409`.
* [Statman and Barendregt, Theorem 1.5(i), p. 2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2) states effectiveness in the index of the enumerable set of block indices. For every relation program take equivalence closure with β first and use all its classes as the blocks. The output term is obtained before knowing what the program eventually enumerates. [Corollary 1.10, p. 4](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=4) uses two tags to represent a graph. Here two input tags and a data tag allow reversal of the two coordinates. [Proposition 2.9, pp. 9–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=9) concerns a particular term construction and standard reductions. Its statement is about membership in the input relation, without a bound on an independent search for a preimage.
* [Barendregt and Terwijn, Definition 2.1 and footnote 2, pp. 2–3](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=3). The code calculation uses a single totalizer for diagonal evaluation, fixed before any choice of the classifier. Standard raw syntax can replace their numbering by effective translations in both directions, using a search for β-conversion when necessary. The two author PDF hashes agree with the earlier entries.

The searches included the original problem, recent preprints on closed fixed points, Plotkin terms, precomplete numberings, retractions and fixed points of programs. These searches did not identify a solution of the closed β count. No priority inference.

### Extending an enumerable theory

Checked 13 December 2026 for [A018](../research/approaches/A018.md).

* B. Intrigila and R. Statman, [Lambda theories allowing terms with a finite number of fixed points](https://doi.org/10.1017/S0960129515000419), MSCS 27 (3), March 2017, pp. 405–427, online 29 July 2015. The [publisher abstract, p. 405](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/lambda-theories-allowing-terms-with-a-finite-number-of-fixed-points/A0A2C202F8EB9D6AD67C7A97FB30AE9E) states existence of an enumerable theory with the dichotomy. It describes two other, non-enumerable theories allowing two points. I did not verify the full proof or the strongest extension theorem there. Neither the abstract nor a result about an unspecified extension gives the answer for β. Do not infer priority for the extension method here.
* The [Visser topology statement](#labels-on-directed-reducts) gives a check on the existence argument when A and B are distinct. In the notation of A018, testing whether the provisional extension violates the forbidden list is enumerable and β-closed in X. It fails at A. Testing equality with each Aᵢ in that extension is also enumerable and β-closed. Each test fails at a different position. Their complements therefore have nonempty finite intersection. This observation alone does not schedule all pairs effectively without knowing which are distinct. Rechecked [Berline, Manzonetto and Salibra, Definition 3.1 and Proposition 3.2, p. 5](https://www.irif.fr/~gmanzone/papers/bms.pdf#page=5), same SHA-256 as above.
* The [closed term totalizer](#computable-maps-of-β-classes) and the [effective recursion theorem](#simultaneous-labels-and-retraction) apply to programs on finite syntax. The search uses positive consequences of the provisional theory. It can also inspect proofs in a different, explicitly named theory such as the original β. The output of the search, if any, is identified with its designated term by β alone.

The search included enumerable extensions of λ-theories, preservation of inequations, finite fixed sets, solution sets of equations and recent preprints. The available published abstract does not address all the qualifiers used here. No conclusion about novelty or the unrestricted question.

### Guarding a history

Checked 13 December 2026 for [A019](../research/approaches/A019.md).

* The [precompleteness source](#computable-maps-of-β-classes) and [Kleene theorem](#simultaneous-labels-and-retraction) concern two different operations. The latter supplies one index for the sequence of programs. The former supplies closed terms for individual programs, with no prescribed form on divergence. The search for an abstraction forces the only fact needed in that case. See also the independent construction of [C015](../research/claims/C015.md) for finite tests executed directly on syntax.
* [MPSS, pp. 14–15](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=14), Proposition 4.4, treats the fixed points of a term with no abstraction reduct. Here such a term would occur as a parameter of a different operation. Only the elementary injectivity of its application is needed. A zero term need not satisfy the recurrence hypothesis of [C005](../research/claims/C005.md). For instance (λu.u u u)(λu.u u u) can only add further arguments by reducing the leftmost pair.
* Rechecked [Statman and Barendregt, pp. 7 and 9–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7), Definition 2.3, Propositions 2.4 and 2.9, against the same PDF hash as before. The paper supplies the classifier for a fixed enumerable input relation. In the return test of A019, use its [effective form](#simultaneous-labels-and-retraction) after equivalence closure for **each** input index. The two compilers then use the same classifier at the index chosen. The paper imposes no leastness requirement on program fixed points.

These are dependencies of an ordinary proof. The formal proof of C015 does not cover a program which waits on membership in a separate enumerable relation. No priority claim.

### Direct return requests

Checked 13 December 2026 for [A020](../research/approaches/A020.md).

* [Statman and Barendregt, Proposition 2.9, pp. 9–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=9) uses standard reductions in the proof of its particular encoding, with Lemmas 2.7–2.8 on p. 9. It concludes relatedness in a supplied equivalence. Here relatedness is existence of a path of requests on tags. The proof does not give a strictly smaller path between the same two **data** tags with a peak removed. See also the [earlier cost test](#delayed-identifications).
* The [uniform classifier and recursion theorem](#simultaneous-labels-and-retraction) apply exactly as in A017, taking equivalence closure before applying the classifier compiler to any program. For A020 a choice of extra requests is permitted to depend on the supplied program index, uniformly and computably enumerably. The hypotheses do not require every fixed index of this operator to identify the same labels. The proof that extra links can be imposed uses (4) of A020, not a claimed uniqueness or leastness theorem about index recursion.

Neither representation on tags nor an abstract two-vertex component establishes the closed β count in [the original problem](../research/problem.md). No priority claim.

### Reading a bit from a reduct

Checked 13 December 2026 for [A021](../research/approaches/A021.md).

* Beniamino Accattoli, Claudia Faggian and Giulio Guerrieri, [Factorization and Normalization, Essentially](https://arxiv.org/pdf/1908.11289#page=12), arXiv:1908.11289v2, 27 November 2019, §4, p. 12 and Theorem 11, p. 13. SHA-256 `5a890d1a77b17687102c554f128afcd8ad875883f03b4959f4ae00bfd0dc85d6`. The result factors a finite β-reduction to the **same target** through head steps followed by non-head steps, also for open terms. At an abstraction with a nonempty list of arguments, the latter steps can reduce its body and the arguments but preserve the length of this list. We need this literal property, even when the term has no head normal form. As noted on p. 12, distinct redex choices can have the same contractum. Choose a factorization, without assuming its uniqueness.
* The slots use the particular two-state term in [C016](../research/claims/C016.md). Kernel-checked slot recovery there does not entail the head factorization just cited, or a retraction. The infinite family of fixed classes here uses [a separate proof](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/a02046a196ae782b1a9ac1845a787dc229e93cde/formal/FrontierResearch/Relevant.lean#L273). The proper swaps require a distinct argument.

Searches on λ-calculus retractions, ranges and idempotents did not establish a fixed-class count for an arbitrary retraction of this form. No priority claim.

### Nonerasing functions

Checked 13 December 2026 for [C017](../research/claims/C017.md).

* Rechecked the [original question](https://tlca.di.unito.it/opltlca/problem25.pdf#page=1) and [MPSS](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7), pp. 1, 7–8 and 19, with the same PDF hashes as above. Definition 2.2 fixes the closed reading. Example 2.7 gives a parameterized fixed point combinator. Distinct parameters by themselves do not imply distinct closed classes after specialization. The Plotkin example on p. 19 is a reason to check this step.
* Rémy Cerda, Giulio Manzonetto and Alexis Saurin, [Ohana Trees and Taylor Expansion for the λI-Calculus](https://doi.org/10.4230/LIPIcs.FSCD.2025.12), FSCD 2025. [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol337-fscd2025/LIPIcs.FSCD.2025.12/LIPIcs.FSCD.2025.12.pdf#page=5), SHA-256 `922db015395da1df2555722d30a606606c5758a69dd67ff8b423c44f7c51ff1d`. Definition 3 and (1), pp. 12:4–5, discuss combinators with a passive parameter. See §2.2, Definition 6 and Remark 7 on pp. 12:5–6 for the λI convention and free variables. We use forward preservation for λI-terms. In the full calculus an inverse step from I to (λu.I) I introduces an unused binder.

The solution terms in C017 may use the full calculus. The proof specializes the recursion to the given function before adding a rigid closed marker with a vacuous abstraction inside it. The Lean proof includes the preservation and separation arguments. The searches on closed fixed classes, the λI calculus and parameterized fixed point combinators did not establish priority for this particular formulation.

### One unused binder

Checked 13 December 2026 for [C018](../research/claims/C018.md).

* The [bracket abstraction and opposite composition references](#a-normal-combinator-can-carry-any-fixed-set) concern two steps in [C003](../research/claims/C003.md). Here the exact clauses matter, especially [the application clause](../formal/FrontierResearch/Factor.lean#L30) for subtrees independent of the variable. Optimizing an entire constant subtree to one application of K could change the syntax. We specialize the literal compiler to [the input of C007](../formal/FrontierResearch/AllPoints.lean#L189).
* For zero unused binders see the [λI sources](#nonerasing-functions) and the [closed marker result](../research/claims/C017.md). The original [question, p. 1](https://tlca.di.unito.it/opltlca/problem25.pdf#page=1) recalls a result assuming a normal fixed point. The function in C018 is normal but has no normal fixed point. Every normal form is recurrent.

Searches on a single vacuous binder, restricted occurrences of K, λI, combinatory bases, simply typed normal forms and fixed classes did not establish priority. The statement here concerns a fixed-set bijection. No restricted-basis theorem is assumed.

### Reading a weight in the classifier

Checked 13 December 2026 for [A022](../research/approaches/A022.md).

* R. Statman and H. Barendregt, [Applications of Plotkin-terms](https://doi.org/10.1017/S0956796899003548), 1999. Rechecked the [author copy](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7), SHA-256 `cf917e82ece714be482053eacaf96df7c2104477bb435b2e145d2480b171ff5b`. Definition 1.1 and Theorem 1.5 on pp. 1–2 allow repeated blocks and do not require a covering. Lemma 2.1 and Definition 2.2, p. 6, use the odd part of an index to select a block. For the finite nonempty family in C016 one may enumerate each block along its own doubling chain, with a fixed diagonal block on unused chains. Equivalently enumerate the blocks with repetitions. This gives only the desired identifications. A different enumeration can also cover every remaining singleton.
* Definition 2.3, p. 7, specifies the syntax. The letters B′, d, s and C in A022 correspond to B, T, S⁺ and H there. In particular G uses the nested application of the fixed point combinator and depends on a. Proposition 2.4 on p. 7 gives equality of images at indices k,2k. The eight head steps in Definition 2.5 and Lemma 2.6 on p. 8 and the six steps of G in Lemma 2.8 on p. 9 are used with their actual index expressions, allowing an expression convertible to the numeral. Proposition 2.9, pp. 9–10, recovers an input relation for **equal** outputs. A022 treats reducts that can still differ at marks.
* [Head factorization](#reading-a-bit-from-a-reduct) justifies the literal endpoint comparison. The proof uses no bound on reduction lengths. For the integer weights the earlier [formal calculation](../research/approaches/A013.md) motivates the choice of offset. The new proof avoids assuming that every intermediate term can be parsed uniquely.

The retraction obstruction uses this implementation. It does not follow from the existential partition theorem alone. No priority claim.

### Obstructing the return along a chain

Checked 13 December 2026 for [A023](../research/approaches/A023.md).

* The [explicit classifier](#reading-a-weight-in-the-classifier) uses Statman and Barendregt, Definition 2.3, p. 7. Here its kernel includes β and the data and input requests of Section 4 of A023. It is a computably enumerable **equivalence**, so its classes indexed by all closed terms satisfy Definition 1.1. The source does not assert cancellation after adding a range equation. That is the application of [A022](../research/approaches/A022.md) in Section 2.
* Use [Kleene's recursion theorem](#simultaneous-labels-and-retraction) and [totalization on codes](#computable-maps-of-β-classes) as in [A019](../research/approaches/A019.md). The extra search for an abstraction and the final numeral of a waiting term ensure distinct codes on permanent waits. No behavior of the totalizer on divergence is assumed.
* [C016](../research/claims/C016.md) supplies the β-properties of the two slots. The proof for the larger congruence and the directed graph of groups of outside inputs are ordinary mathematics. Neither the Lean proof of the slot properties nor a set bijection between levels gives a closed inverse.

This tests only the stated construction of the chain. No priority or general impossibility claim.

### Closed cycles for the explicit classifier

Checked 13 December 2026 for [A024](../research/approaches/A024.md).

* Read [Statman and Barendregt, pp. 6–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7) with the [earlier notes](#reading-a-weight-in-the-classifier). The two rules for F and G are those of Definition 2.3 with the reductions of Lemmas 2.6 and 2.8. Proposition 2.9 concerns equality up to the input relation. Our induction requires an actual strictly smaller reduct. It uses the [exact-target theorem](#reading-a-bit-from-a-reduct), including under a binder, and the syntax of F,G. The sparse enumeration used here is the one in [A016](../research/approaches/A016.md#giving-the-labels-by-a-closed-term). Each of its terms converts to a Church pair in the stated blocks. There is no normalizability requirement on the two components.
* For the finite-range implication see the [range theorem](https://hdl.handle.net/2066/17244) and [MPSS, p. 2](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=2). The d-tuples are represented by a single closed input, and every projection from every closed input gives a closed argument. The inference concerns the image of this parameterization alone.
* [C016](../research/claims/C016.md) counts the fixed classes of the restriction. The two unrestricted maps and the projection at a T-value need separate calculations. The [slot derivations](../formal/FrontierResearch/Slots.lean#L56) give the indices of the two current coordinates. The additional node comparison is given in Section 4 of A024.

Searches for closed fixed points of Plotkin terms, exact periods, Statman and Barendregt classifiers, and the Intrigila problem gave no verified full resolution. No priority claim.

### Exact weak head factorization

Checked 13 December 2026 for [C019](../research/claims/C019.md).

* B. Accattoli, C. Faggian and G. Guerrieri, [Factorization and Normalization, Essentially](https://arxiv.org/pdf/1908.11289#page=10), arXiv:1908.11289v2, 27 November 2019. See the [copy and hash](#reading-a-bit-from-a-reduct). Rechecked the index and Lemma 9, pp. 10–11, Proposition 10 and Theorem 11, pp. 12–13. The index of the argument is multiplied by the occurrence count in the **target** body. C019 uses simultaneous substitution with an arbitrary weight for each variable, and stops at an exposed abstraction. The paper treats head steps also inside an initial binder. Both versions factor to the given target. The new files adapt that method to the repository's nested option variables.
* A. Lancelot, B. Accattoli and M. Vemclefs, [Barendregt's Theory of the λ-Calculus, Refreshed and Formalized](https://drops.dagstuhl.de/storage/00lipics/lipics-vol352-itp2025/LIPIcs.ITP.2025.13/LIPIcs.ITP.2025.13.pdf#page=9), ITP 2025, pp. 13:7 and 13:9–10. Their Abella treatment also formalizes merge and split. Their refreshed head reduction can descend under an applied abstraction, so the proof here uses a distinct deterministic relation. Consulted for scope, no Abella replay.
* The [original sheet](https://tlca.di.unito.it/opltlca/problem25.pdf#page=1) and [MPSS](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=1) ask about solutions up to conversion. A choice of tags that survives a few reductions alone is insufficient. The argument here excludes any common reduct at distinct indices.

Searches for weak head factorization, standardization in Lean, the indexed parallel proof and recent solutions did not verify a prior solution to the unrestricted count. No novelty claim about standardization or formalizing it.

### Fixed classes outside the list

Checked 13 December 2026 for [C020](../research/claims/C020.md). Statman and Barendregt, [Applications of Plotkin-terms](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7), Definition 2.3 and Proposition 2.4 on pp. 7–8. See [the previous reading](#reading-a-weight-in-the-classifier) for provenance. C020 uses the displayed syntax and the forward expansions. Its parameters may be arbitrary closed terms and its first index is numbered zero. The negative control checks the first link by expanding the two bodies forward. No appeal to the converse or any enumeration theorem is part of the Lean proof. The fixed-point test in C020 is a separate consequence of the [exact factorization](#exact-weak-head-factorization) and the comparison in [A024](../research/approaches/A024.md).

### A list containing its own images

Checked 13 December 2026 for [A025](../research/approaches/A025.md). Use the same [Statman and Barendregt source](#reading-a-weight-in-the-classifier), [pp. 6–8](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7), Lemma 2.1, Definitions 2.2 and 2.3 and Proposition 2.4. Only the forward calculation at indices k and 2k is needed. The open enumerator template, the modular selector and the use of an unchanged last argument to distinguish two kinds of pending terms are described explicitly in A025. No appeal to the partition theorem with assumed disjoint classes. The [factorization proof](#exact-weak-head-factorization) and [the special case of C020](#fixed-classes-outside-the-list) address arbitrary endpoints. The enumeration of exceptional pairs gives no upper bound on the full fixed set in [the original question](https://tlca.di.unito.it/opltlca/problem25.pdf).

### The cost of a path

Checked 13 December 2026 for [A026](../research/approaches/A026.md). The effective choice uses the [precompleteness sources](#computable-maps-of-β-classes) and the program construction in [A017](../research/approaches/A017.md#the-self-reference). The order of finite graphs is specified separately. The triangle estimate follows from the [parallel diamond](../formal/FrontierResearch.lean#L166) by a rectangle. [A016](../research/approaches/A016.md#encoding-a-swap) supplies the actual four shapes of the two-slot term and [A015](../research/approaches/A015.md#the-clock) uses the same convention on rounds.

For comparison, K. Fujita, [On Upper Bounds on the Church-Rosser Theorem](https://arxiv.org/pdf/1701.00637#page=1), arXiv:1701.00637, 3 January 2017, abstract and introduction. That paper analyzes upper bounds for ordinary reduction sequences via Takahashi translation. Its estimates are not needed for the lower bound on parallel rounds here. A further search on closed fixed counts, applications of Plotkin terms and retractions did not verify a solution of the unrestricted question. No discovery or priority conclusion.

### Paths of list links

Checked 13 December 2026 for [C021](../research/claims/C021.md). Revisited [Statman and Barendregt](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7) in the [verified copy](#reading-a-weight-in-the-classifier), Definition 2.3 and Proposition 2.4, pp. 7–8, and the [converse](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=9) in Lemmas 2.7 and 2.8 and Proposition 2.9, pp. 9–10. Their construction supplies the syntax and the forward links, and proves a converse for their input relation. C021 uses arbitrary closed parameters. It derives the equivalence generated by the two literal sequences using [the earlier calculation](#fixed-classes-outside-the-list) and weights from [A022](../research/approaches/A022.md). The comparison here measures the nodes of a particular common reduct and only bounds the joins on the path. This is not a claim of priority or a verification of the recursion-theoretic part of their paper.

### Ordering the links

Checked 13 December 2026 for [A027](../research/approaches/A027.md). Use [the same source as C021](#paths-of-list-links), [Statman and Barendregt, pp. 7–10](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7). Definition 2.3 gives the terms and Proposition 2.4 the two expansions. For the unrestricted closed parameters and the exact endpoints see [stageCases](../formal/FrontierResearch/Stages.lean#L282), [nonempty](../formal/FrontierResearch/Stages.lean#L302) and [gCases](../formal/FrontierResearch/Stages.lean#L320). A027 proves the disjoint ordered certificate and its realization in ordinary mathematics. Its size example measures the node count of a join. [A026](../research/approaches/A026.md) measured parallel rounds. Neither example concerns a lower bound for the shortest proof of a collision between the particular data labels in A017.

### Two successive classifiers

Checked 13 December 2026 for [A028](../research/approaches/A028.md). For the two actual lists use [A025](../research/approaches/A025.md#2-endpoints-of-the-list-programs), [C021](../research/claims/C021.md) and the [published construction](#paths-of-list-links), Definition 2.3 and Proposition 2.4. The argument uses the forward equations and the comparison at a given endpoint, with colors on the original records. The open argument in A028 also needs [factorization](#exact-weak-head-factorization) with free variables.

* Gert Smolka, [Untyped Lambda Calculus](https://www.ps.uni-saarland.de/courses/sem-ws15/ulc.pdf#page=21), 14 December 2015, p. 21, Facts 47–48. The translation to S,K and variables reduces to the original λ-term. This is stronger than merely agreeing after another application. Compare the version with I in [Factor.lean](../formal/FrontierResearch/Factor.lean#L73).
* Lawrence C. Paulson, [Foundations of Functional Programming](https://www.cl.cam.ac.uk/~lp15/papers/Notes/Founds-FP.pdf#page=27), 2022, §5.2, printed pp. 24–25. The notes give λ definitions for primitive recursion and leave the correctness check as an exercise. A028 uses the elementary pair iteration on Church numerals. At step j the pair contains j and the value at j. The next step increments j and applies the given recurrence to both entries. This proves the required equation on numerals by induction. Neither reference supplies a test on arbitrary closed terms.

### Canonical choices and closed classes

Checked 13 December 2026 for [A029](../research/approaches/A029.md). The problem counts [all closed solutions](../research/problem.md). [MPSS, Definitions 2.5–2.6, pp. 7–8](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7), author PDF with the hash above, allows open fixed point combinators and calls the resulting classes canonical. Substitution closes the extra variables when the resulting class already has a closed representative. Definition 2.8 on weak fixed point combinators uses Böhm trees, which are insufficient for the β certificate in A029.

* Mayer Goldberg, [On the Recursive Enumerability of Fixed-Point Combinators](https://www.brics.dk/RS/04/25/BRICS-RS-04-25.pdf#page=4), BRICS RS-04-25, November 2004, §1.1 and Theorem 2.1, PDF pp. 4–5. SHA-256 `24a67f5ebd09966f0275bcff316624d56c3603591778a7a7166837c5f3d840ee`. This is a precedent for enumeration by checking a defining equation. The report uses βη. A029 checks finite β reductions only and allows positive periods under an open variable.
* The [SK and numeral references](#two-successive-classifiers) support the coding. The web PDF of Smolka, Facts 47–48, was readable. A separate direct download returned HTTP 500, so no local hash is claimed for that document. Paulson, §5.2, PDF pp. 27–28, SHA-256 `5e726c24d92477f41951800aa4a4c52eec6c2234abac437636bd0c95f3f4ac8e`. For the particular endpoint use [head determinism](../formal/FrontierResearch/WeakHead.lean#L188) with [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284). The [ordered certificate](../research/approaches/A027.md) supplies the comparison even for repeated records.

Searches for all canonical choices, a unique canonical class, closed fixed points, applications of Plotkin terms and 2026 TLCA work did not verify a resolution of the original question or establish priority for this example. The two-class example for sensible theories in [MPSS §5](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19) still has different hypotheses.

### One request at each level

13 December 2026 · [A030](../research/approaches/A030.md). [MPSS, p. 19](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=19) calls the **value** Z =β P I a zero term. P is the Plotkin operator. A new direct read yielded the same PDF hash as above. The construction in A030 changes [Statman and Barendregt, Definition 2.3](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7) to use literal arguments. The inversion and finite cut proofs are given separately. They use [exact factorization](../formal/FrontierResearch/WeakHead.lean#L284), [the ordered argument](../research/approaches/A027.md) and the [parallel strip](../formal/FrontierResearch.lean#L223).

The timing obstruction uses [Barendregt and Terwijn, pp. 3–4](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=4), the closed λβ example, footnote 2 and Theorem 3.1, attributed there to Ershov. The numbering uses the syntax E cₙ for n. Any fixed representative has a code by surjectivity. An effective search via β finds one if needed. The theorem requires totality of the number function, with no requirement that it respect the numbered equivalence. This avoids any assumption about operational behavior on divergence of a totalizer. The initial halting argument used [Marks, Theorem 3.5](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=22). The revised proof needs no simulation lemma.

### Checking every canonical choice

13 December 2026 · [C022](../research/claims/C022.md). A direct reread of [MPSS pp. 7–8](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7), Definitions 2.2, 2.5 and 2.6 and Example 2.7 confirms the distinction between closed classes and arbitrary choices. An open fixed point combinator is allowed. The proof uses a fresh variable equation, with no hypothesis of reducing or terminal behavior. The [original](https://tlca.di.unito.it/opltlca/problem25.pdf) and MPSS checksums above were confirmed. This example does not modify the theorem of Intrigila and Biasone.

* Samuel Mimram, [Program = Proof, §3.6.3, Iota](https://www.lix.polytechnique.fr/Labo/Samuel.Mimram/teaching/pp/course.pdf#page=174). Page 174 of the direct PDF dated 10 December 2026, SHA-256 `06fc6236df397e34ed6127826108725f136e581e1c47df5938a770064e47c2db`. The older search copy had the same equations on p. 168. For the attribution to Chris Barker see [this secondary account](https://cleare.st/code/iota-jot-zot). The historical NYU page could not be verified. The proof checks all three identities directly in [Interpret](../formal/FrontierResearch/Interpret.lean). Its word decoder uses postfix trees. No historical priority claim depends on this citation.
* The [enumerability precedent](#canonical-choices-and-closed-classes) uses βη. We use β and actual finite scripts. [Statman and Barendregt, Definition 2.3, p. 7](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7) supplies the classifier design. The [strict size statement](../output/pdf/links.pdf) and [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284) are proved within this repository. Their particular endpoints matter to the descent.

The updated searches for canonical classes, Plotkin terms, TLCA 25, and closed fixed point counts did not verify a prior resolution. [OpenTCS](https://opentcs.cc/problems/the-number-of-fixed-points-of-a-combinator/) describes the 2014 status, so its listing is insufficient evidence of present status. The search does not establish priority.

### Two reductions with the same tail

For [A031](../research/approaches/A031.md), 13 December 2026, rechecked [Lévy, p. 3](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=3) for the two placements of a bracketed abstraction name and [p. 4](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=4) for labelled confluence and the creation cases. See [the manuscript date and digest](#parallel-exposure-times). Ordinary confluence first supplies a join without labels. Labelled confluence then identifies the labels at displayed positions. Neither supplies a factorization between arrays, a limiting rate, or an algorithm for every proof. The bounds, support restriction and two computations in A031 are ordinary arguments in this project. No priority claim.

### Projections of a fixed function

For [A032](../research/approaches/A032.md), 13 December 2026, use [precompleteness on codes](#computable-maps-of-β-classes) and [Kleene's recursion theorem](#simultaneous-labels-and-retraction) exactly as in [the finite-chain construction](#obstructing-the-return-along-a-chain). The second family of programs always returns the syntax of a Church pair. The theorem about indices alone gives no statement that every first program returns.

The proof uses the [explicit list construction](#reading-a-weight-in-the-classifier) and [factorization at a specified endpoint](#exact-weak-head-factorization). The single-free-variable extension of [ordered extraction](#ordering-the-links) in A032 is an ordinary argument in this project. The [Lean proof for closed payloads](../formal/FrontierResearch/Payload.lean) does not give it directly. No source above asserts the stream exclusions or decides the cardinalities in Q001.

### A list omitting zero parameters

For [A033](../research/approaches/A033.md), 13 December 2026, [Statman and Barendregt, Lemma 2.1 and Definitions 2.2–2.3, pp. 6–7](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=6) supply the list machinery. See the [author-copy digest](#reading-a-weight-in-the-classifier). The link from each positive index to its double matters. We use one odd starting index per actual request, followed only by repetitions of its second endpoint. Alternatively, to return the computed closed syntax on a Church numeral, use [the application-tree interpretation](../research/approaches/A029.md#2-enumerating-all-the-open-proofs) with no free leaf. The [checked link theorem](../research/claims/C021.md) applies to that particular list.

For the programs see [totalization and the recursion theorem](#simultaneous-labels-and-retraction), [A019](../research/approaches/A019.md) and [the stream notes](#projections-of-a-fixed-function). The inherited finite obligations and the two cut cases in A033 are ordinary arguments here. They require no assertion about the behavior of a totalizer at a divergent program. They do require a second search for an abstraction reduct. No priority claim.

### Closed bijections and orbits

Checked 13 December 2026 for [A034](../research/approaches/A034.md). G. Manzonetto, [A Lambda Calculus Satellite, FSCD 2023, p. 3:6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.3/LIPIcs.FSCD.2023.3.pdf#page=6), Chapter 9 synopsis, treats bijectivity on the closed term model and records the identity-only β case. The synopsis cites [Böhm and Dezani-Ciancaglini, 1974, pp. 185–199, reference 12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.3/LIPIcs.FSCD.2023.3.pdf#page=11) for invertibility. The original 1974 proof was not verified here. The synopsis treats Folkerts's βη result separately. A034 includes the short weak head proof of the β case it uses. No hypothesis about an inverse is added.

For the parameter programs see [the precomplete numbering](#computable-maps-of-β-classes) and [the recursion theorem](#simultaneous-labels-and-retraction). The old [C015](../research/claims/C015.md) controls fixed choices of terminal values. In A034 one of the terms returned at an exceptional stage is the actual observer from the comparison certificate. Searches for bi-infinite orbits, precomplete numberings, injective combinators, bijectivity and the closed question did not establish priority. The updated [secondary listing](https://opentcs.cc/problems/the-number-of-fixed-points-of-a-combinator/) still relies on a 2014 snapshot. It supplies no current proof of open status.

### Type order and closed counts

Checked 13 December 2026 for [A035](../research/approaches/A035.md). [Intrigila's original statement](https://tlca.di.unito.it/opltlca/problem25.pdf#page=1) asks about a closed combinator in λβ. The normal-point result there assumes normality of a solution. Our order test assumes a normal **function** and puts no type on the solutions. See [MPSS pp. 1, 7–8](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7) for the closed question and parameterized recursion. The [λI source notes](#nonerasing-functions) give the earlier marker argument and background on unused variables. The proof here tracks a variable through an erasing step.

For the translation use [the bracket abstraction references](#a-normal-combinator-can-carry-any-fixed-set) and [C003](../research/claims/C003.md), with [its displayed type](../paper/factor.tex#L80) of order six. This is the order of that assignment, with ground order zero. We make no minimality claim about its types. The new construction switches between four operations using selectors. Its one assigned type has order three. Searches on fixed-point counts, normal and simply typable functions, proper combinators, order two and closed β returned the known normal-solution result and related work. The search did not establish priority or a full classification.

[C023](../research/claims/C023.md) checks the two results of A035 on 13 December 2026. [The original question](https://tlca.di.unito.it/opltlca/problem25.pdf#page=1), [MPSS pp. 1–2 and 7–8](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7) and the order-specific searches above were checked again. The Lean proof uses [C017](../research/claims/C017.md)'s internal substitution and marker lemmas and [C003](../research/claims/C003.md)'s compiler. Its low-order result needs a β-normal function, so it uses no normalization theorem for arbitrary typed inputs. The type system is defined in the [formal source](../formal/FrontierResearch/Factor.lean#L233). No claim of priority.

### One inner projection

Checked 13 December 2026 for [A036](../research/approaches/A036.md). Use the [bracket abstraction references](#a-normal-combinator-can-carry-any-fixed-set) and [C003](../research/claims/C003.md) for compilation, and [C023](../research/claims/C023.md) for the earlier typed construction. See [the order paper, pp. 3–4](../output/pdf/order.pdf#page=3). The restriction here concerns literals after the initial binders of the normal function. It says nothing about the syntax of its untyped arguments. This is a direct calculation with a single repeated K. It uses no basis completeness theorem for permutations or projections. The search limits in [the preceding note](#type-order-and-closed-counts) apply. No claim of priority.

### One use of the input

Checked 13 December 2026 for [A037](../research/approaches/A037.md). See [the compilation notes](#a-normal-combinator-can-carry-any-fixed-set), [C018](../research/claims/C018.md) and [C023](../research/claims/C023.md). The first construction already kept one unused binder at higher order. The second reached order three with more input uses. Here the substitution used to run the program need not preserve simple types. [C014](../research/claims/C014.md) supplies only the test for iteration by Ω. The four equations and the correction for cycles are direct calculations here. No priority claim.

### Affine bodies

Checked 13 December 2026 for [A038](../research/approaches/A038.md). U. Dal Lago and G. Vanoni, [On Randomised Strategies in the λ-Calculus, p. 4](https://ceur-ws.org/Vol-2243/paper9.pdf#page=4), 2018, recall the affine definition and size bound. See also P. Lescanne, [Quantitative aspects of linear and affine closed lambda terms, p. 1](https://perso.ens-lyon.fr/pierre.lescanne/PUBLICATIONS/counting_affine.pdf#page=1). We apply this elementary fact to an open body. Repeated occurrences of variables bound further out are permitted. Neither source is used for the iterate lemma.

For the inference from a missing subtree see [C014](../research/claims/C014.md), especially [the unconditional alternative](../formal/FrontierResearch/FiniteIterates.lean#L175). The ordinary proof of A038 checks the required varying observation. A fresh search for affine combinators, Intrigila, closed fixed counts and β returned the earlier work and affine normalization references. It did not establish priority or settle the unrestricted case.

### Single-step machines

Checked 13 December 2026 for [A039](../research/approaches/A039.md). V. Claus and E.-R. Olderog, [Foundations of Theoretical Computer Science, Definition 2.8 and Theorem 2.9](https://ac.informatik.uni-freiburg.de/teaching/ws16_17/tcs/lecturenotes.pdf#page=108), Freiburg lecture notes, 2016–17 copy, give the blank-tape reduction. U. Dal Lago and B. Accattoli, [Encoding Turing Machines into the Deterministic λ-Calculus](https://arxiv.org/pdf/1711.10078#page=3), arXiv:1711.10078v1, 28 November 2017, discuss Scott encodings on p. 3 and give [Lemma 5.3 on transitions, p. 11](https://arxiv.org/pdf/1711.10078#page=11).

A039 gives its own explicit rows for a single step, with the uninspected list sent to the selected branch. It needs no cost-model simulation theorem. Its iteration, erasure index and type calculation are direct proofs for this syntax. [A038](../research/approaches/A038.md) is essential for counting all closed fixed classes. Searches on closed fixed points, undecidable uniqueness, affine λ and machine simulations did not establish priority. No claim of a new solution to the unrestricted problem.

[C024](../research/claims/C024.md) checks the erasure criterion for [A038](../research/approaches/A038.md) in Lean on 13 December 2026. See [the affine normalization sources](#affine-bodies) and [the machine sources](#single-step-machines) above. The [original statement](https://tlca.di.unito.it/opltlca/problem25.pdf) names a combinator and λβ. [MPSS pp. 1, 7 and Theorem 3.6](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7) distinguish the closed and open questions. In the [paper](../output/pdf/affine.pdf) Theorem 1 concerns closed fixed classes only. Theorem 2 is the mathematical argument of A039 and has no Lean claim. The Lean proof of Theorem 1 uses [the lifting lemma of C017](../formal/FrontierResearch/Relevant.lean#L160) and [the collision theorem of C014](../formal/FrontierResearch/FiniteIterates.lean#L136). No claim of priority.

Verified the linked copies for C024 on 13 December 2026. The two primary PDF digests match the opening entries. SHA-256 for the Freiburg file, Theorem 2.9 on PDF p. 108, is `4de5cfd9ef4c78bcbad48814aa2bf1ca4c907431cd5abec24a50492234ff5341`. SHA-256 for the Dal Lago and Accattoli file, pp. 3 and 11, is `dffea8cbe4abeeb65ded4f3838f802d36b41386106bf278dca8ab36f4fe5db50`. These identify the copies read, which are not redistributed.

### Deciding at one type

Checked 13 December 2026 for [A040](../research/approaches/A040.md). The reduction uses [A039 §§1–3](../research/approaches/A039.md) and the blank-tape result cited under [single-step machines](#single-step-machines). The lower-order decision comes from [C023](../research/claims/C023.md) and [Order.lean](../formal/FrontierResearch/Order.lean#L121). [A037](../research/approaches/A037.md) already uses open application constructors and untyped identity substitution. A040 gives both constructors directly on syntax and proves the closed fixed-set bijection for a function beginning with two abstractions. The operator is simply typed. Its fixed points range over untyped terms. A fresh search for Intrigila, β, undecidability and typed normal combinators did not establish priority.

### Two repeated binders

Checked 13 December 2026 for [A041](../research/approaches/A041.md). The [bracket abstraction sources](#a-normal-combinator-can-carry-any-fixed-set) and [the compiler in C003](../formal/FrontierResearch/Factor.lean#L30) cover the SK tree. The direct proof in [A037](../research/approaches/A037.md) includes the no-η application clause. A041 adapts the two-step equations there and the two syntactic constructors from [A040](../research/approaches/A040.md). It gives an explicit finite supply argument, independent of any assumption on the size of the tree. A search for combinator bases and duplication restrictions found no result used for this step. No priority claim.

### Copying a pair

Checked 13 December 2026 for [A042](../research/approaches/A042.md). The argument uses ordinary confluence as in [C001](../research/claims/C001.md) and the order-three translation in [A041 §§2–3](../research/approaches/A041.md). The [affine normalization references](#affine-bodies) apply when a contraction is affine. A042 demonstrates how one other contraction can duplicate two free variables of its argument. The fixed count of the counterexample to normalization follows from [C017](../research/claims/C017.md). It does not refute the classification conjecture.

### One doubled variable

Checked 13 December 2026 for [A043](../research/approaches/A043.md). The proof uses [SK bracket abstraction](#a-normal-combinator-can-carry-any-fixed-set) as in [C003](../research/claims/C003.md). [A036](../research/approaches/A036.md) already uses the fact that a solution can supply S. [A042](../research/approaches/A042.md) explains why duplicating a pair can change two multiplicities at once. The final normal operator uses [A041 §§2–3](../research/approaches/A041.md), including the two-step equations of [A037](../research/approaches/A037.md). A043 supplies a fresh pair of values with two copies restored at each step. This is a syntactic reduction for [Intrigila’s closed question](https://tlca.di.unito.it/opltlca/problem25.pdf), with the point convention of MPSS. The literature checks above do not establish priority or a new attainable cardinality.

The [paper](../output/pdf/once.pdf) and [LaTeX](../paper/once.tex) present [A043](../research/approaches/A043.md). For [A044](../research/approaches/A044.md) the original statement, Intrigila–Biasone DOI and MPSS PDF were rechecked on 13 December 2026. Both PDF hashes match the opening entries. The original normality premise concerns a solution. MPSS Theorem 3.6 allows free variables. The proof in this paper counts all closed classes. [Reproduction](../reviews/A044.md) specifies exactly which results were checked in Lean.

### Recursive return

Rechecked 13 December 2026 for [A045](../research/approaches/A045.md) and the [proof](../notes/two-classes.md). [Statman and Barendregt, Theorem 1.5(i), p. 2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2) takes an effective family of enumerable β-closed blocks, disjoint or identical. Equality outside the listed blocks remains literal equality of β-classes. The [explicit first classifier](#reading-a-weight-in-the-classifier) is needed for [A022 §6](../research/approaches/A022.md#6-the-obstruction). The second needs just the prescribed kernel. [Berline, Manzonetto and Salibra, Proposition 3.2, p. 5](https://www.irif.fr/~gmanzone/papers/bms.pdf#page=5) state Visser’s intersection theorem for the topology on terms, including closed terms. It excludes a cover by two proper enumerable β-closed sets in §7. The reread PDF copies have SHA-256 `cf917e82ece714be482053eacaf96df7c2104477bb435b2e145d2480b171ff5b` and `a7a401aa0b00c2ef6c677f5705f168f2a4f67ef28e21a5da94618c0140d67f25`. These sources do not establish the proposed retraction.

### Surviving marks

Checked 13 December 2026 for [A046](../research/approaches/A046.md). The [full argument](../notes/fixed-descent.md) starts with the two substitutions of [C012](../research/claims/C012.md) and uses the explicit [tracking rules](../formal/FrontierResearch/BohmSeed.lean). The counterexample uses the project’s [canonical classifier](../research/claims/C022.md) and [the exact condition on common endpoints](../research/claims/C019.md). The background references for [canonical choices](#checking-every-canonical-choice) cover different questions about the outputs of generators. The results about surviving marks, persistent changes and size descent are proved separately here. No priority claim.

### Directed costs and fixed classes

Checked 13 December 2026 for [A047](../research/approaches/A047.md). The [TLCA sheet](https://tlca.di.unito.it/opltlca/problem25.pdf), p. 1, dated 5 February 2014, still gives Intrigila's question and the normal-point result. The [closed and open solution sets](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7) in MPSS, p. 7, are essential here. The one-variable identity used in A047 §3 is a sufficient hypothesis on the **enumerator**. All classes counted are closed.

[Statman and Barendregt, Definition 2.3](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7), pp. 7–9, supplies the syntax behind the [list construction](#paths-of-list-links). The first text extraction returned no lines. A direct byte comparison matched the earlier copy (SHA-256 `cf917e82ece714be482053eacaf96df7c2104477bb435b2e145d2480b171ff5b`). The problem and MPSS files also matched the earlier checksums. See the [literal head calculation](../formal/FrontierResearch/Stages.lean#L231). The size argument of [A027](../research/approaches/A027.md) and [parallel rectangle of A026](../research/approaches/A026.md#3-joining-a-path-costs-rounds) are distinct ingredients. The directed round bound in A047 is a further argument. It does not follow from the endpoint node count. The [postponement proof](../formal/FrontierResearch/WeakHead.lean#L275) concerns a single restricted round. A047 iterates it. See also [the factorization sources](#reading-a-bit-from-a-reduct) and [the coding details](#checking-every-canonical-choice).

Searches for the number of closed fixed points, applications of Plotkin terms, parallel reductions, distinct fixed points and the 2026 TLCA question found no verified solution to the unrestricted problem. This is a limited search with no priority claim.

### Choosing a second class

13 December 2026 · [A048](../research/approaches/A048.md) · [review](../reviews/A048.md). A search for computable selection of another closed λβ fixed class, Intrigila's question, and recent work citing Plotkin terms found no verified general resolution. This is a limited check with no claim to priority. The [TLCA anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html) records the original question. [MPSS](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7), Definitions 2.2–2.6, distinguishes solving on closed terms from uniform choices by a fixed point combinator. A048 allows a partial program on **syntax** and a supplied point, hence needs its own proof.

The terminology for an index whose successor passes the predecessor is the Scott encoding. See [Dal Lago and Accattoli, pp. 3 and 11](https://arxiv.org/pdf/1711.10078#page=11) for data by cases. The arithmetic codes are separate. See the [representation theorem](https://plato.stanford.edu/archives/Win2023/entries/lambda-calculus/recursive-functions.html) for general background. The paper gives the specific bounded computation, quotation, fold and weak head argument it needs. The classifier template derives from [Statman and Barendregt, Definition 2.3](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7), with the round bound supplied by A047. The numerical cost bound in the paper is for this one fixed run over all indices, with no uniformity over programs.

### A test at three inputs

13 December 2026 · [A050](../research/approaches/A050.md). The [A045 instantiation](../notes/two-classes.md#4-two-classifiers-with-different-jobs) uses the [Statman–Barendregt construction](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=6), Lemma 2.1 and Definition 2.3, pp. 6–8, with two blocks. See [the source check](#recursive-return). At positive index k the adjacent entries are at k and 2k. They share their odd part. In a diagonal chain each entry is convertible to a pair with equal components. A chain for the selected transposition uses only the two indices 0 and 1. This gives the [whole-list condition](../formal/FrontierResearch/PairedReturn/Obstruction.lean#L15). The proof that this prevents a return uses the project's own [matching and descent argument](../notes/paired-return.md). The kernel on input pairs alone would not supply the whole-list condition.

### Repeated changes

13 December 2026 · [A051](../research/approaches/A051.md). [The original problem](https://tlca.di.unito.it/opltlca/problem25.pdf), p. 1, concerns classes of closed solutions. [MPSS](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=7), Definitions 2.2–2.6, distinguishes them from uniform fixed point operators. Here labels mark sites in finite syntax. Each test substitutes a *closed* solution. The group criterion uses [the two-input equations](../research/claims/C012.md), [replay](../notes/fixed-descent.md) and [the closed identity obstruction](../formal/FrontierResearch/Probes.lean#L182). The order-three example uses [A043](../research/approaches/A043.md) and [A047](../research/approaches/A047.md). See [the classifier sources](#paths-of-list-links) for the Statman–Barendregt basis. The particular self-description, projected family and repeated changes are separate arguments in [the note](../notes/duplication-groups.md).

### Directed comparison in Lean

13 December 2026 · [C025](../research/claims/C025.md). The [directed argument](../research/approaches/A047.md#3-a-fixed-point-with-a-longer-delay) counts rounds on just one side. The [statements and source notes](#choosing-a-second-class) for the selection argument apply. The classifier syntax comes from [Statman and Barendregt, Definition 2.3, pp. 7–9](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7). The [exact stage calculation](../formal/FrontierResearch/Stages.lean#L231), [round-preserving projection](../formal/FrontierResearch/Directed/Project.lean#L145) and [distinct sequence](../formal/FrontierResearch/Directed/Separate.lean#L88) are proved in this project. The [original question](https://tlca.di.unito.it/opltlca/problem25.pdf) concerns closed solutions without the additional budget hypothesis. The [finite-list result](../formal/FrontierResearch/Directed/Criteria.lean#L45) requires a bound to the specified representatives. It has no assumption deciding fixedness or conversion.

### Two given points and mixed changes

13 December 2026 · [A052](../research/approaches/A052.md) and [A053](../research/approaches/A053.md) study conditions stronger than the [TLCA question](https://tlca.di.unito.it/opltlca/problem25.pdf). The direction on the open test symbols is local to that test. Only β on closed terms is used for the count. For the [two-column comparison](../research/approaches/A029.md#5-minimum-conflicting-comparison), see [the program construction](#checking-every-canonical-choice) and [A027](../research/approaches/A027.md). See also [the selection sources](#choosing-a-second-class).

The mixed lift invokes [Statman and Barendregt, Theorem 1.5(i), p. 2](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=2) in the form checked for [the single injective transformation](#one-injective-transformation). The first web text lookup of that scanned page returned no lines. The earlier page check and provenance apply. Deciding disjointness is not part of the enumeration. The proof checks that intersecting blocks are equal. [The history argument](../notes/axes.md#actual-c012-joins-and-their-tables) uses the [existing two-axis witnesses](../formal/FrontierResearch/Probes.lean#L344), and separately proves its confluence and counting assertions outside Lean. The latest searches for TLCA 25, closed λβ fixed points and Plotkin terms found no independently verified complete solution. No claim of priority.

### Comparing finite lists

13 December 2026 · [A054](../research/approaches/A054.md) uses [the ordered positions](../research/approaches/A027.md#2-a-record-of-the-positions) and [the one-input theorem](../research/claims/C021.md). Compare [the earlier ordered test](../notes/axes.md#a-direct-test-on-the-canonical-example). The extension to arbitrary finite children and the membership criterion are ordinary proofs here. The application at a diagonal index uses lowering and the periodic bijection, without deciding equality of β-classes. [Review](../reviews/A054.md).

### Recovering changes at one endpoint

13 December 2026 · [A056](../research/approaches/A056.md) uses [A054](../research/approaches/A054.md) and the [chosen finite joins](../notes/axes.md#the-lift-and-its-actual-paths). It does not use the argument for every history. The distance calculation and the comparison under one-child parents are given in full. For a separate result about orbits given two fixed points, see [C015](../research/claims/C015.md). [Review](../reviews/A056.md).

### Redirecting a padded solution

13 December 2026 · [A055](../research/approaches/A055.md) continues [A051](../research/approaches/A051.md) at the [released projection lemma](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9b354b05b37684443370fcf92996ded6e14a77b4/notes/duplication-groups.md#8-no-padded-tag-of-the-unchanged-image-is-canonical). It uses the exact [menu and escape construction](../research/claims/C022.md), [surviving sites](#surviving-marks) and the [order-three compiler](../research/approaches/A043.md). The argument permits edits on one path, but all conclusions compare actual closed terms by β alone. See [the scope check](../reviews/A055.md) and [two-operand control](../experiments/records/E003.md).

13 December 2026 · [A055, second release](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/83f937993a046dbae768b83463b63d0b2abaf5ea). [Sections 12 and 13](../notes/duplication-groups.md#12-the-projected-padded-points-are-pairwise-distinct) use [A046](../research/approaches/A046.md) for the two changes and [C022](../research/claims/C022.md) for the target forms. Distinctness and the literal seed test are project arguments. The specialization to a particular normal program also needs the ordinary compilation argument. No priority claim.

### Finite tests of a retraction

13 December 2026 · [A057](../research/approaches/A057.md) · [first worker release](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/8eba123614b8df1ed27293840a8af3d371885c8b). The hypotheses come from [C016](../research/claims/C016.md), [the literal classifier of C021](../research/claims/C021.md) and the [earlier three-input test](../research/approaches/A050.md). See [Statman and Barendregt, Definition 2.3, pp. 7–9](https://www.cs.ru.nl/~henk/1999StatmanBar.pdf#page=7) and the [recursion theorem notes](#simultaneous-labels-and-retraction). The [finite test construction and the adaptive obstruction](../notes/general-return.md) are project arguments. Only the [specified conditional statements and controls](../reviews/A057.md) are mechanized. No priority claim.

### Syntax of a third choice and open comparisons

13 December 2026 · [A058](../research/approaches/A058.md) uses [the one-list construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/930297c37506074a8cf623e2966d3fc5cf2a746e) and its [repairs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/fb3f3e5c8ad593ef7c8c2d3f61cbacac54447c11). See [the recursion theorem notes](#simultaneous-labels-and-retraction), [paths of list links](#paths-of-list-links) and [C021](../research/claims/C021.md). The argument enumerating proofs over a free operation only covers the indicated test. [The pending branch check](../research/approaches/A058.md#intermediate-stops-in-the-numerical-example) concerns this project's literal implementations. The exact question remains [Intrigila's question in λβ](https://tlca.di.unito.it/opltlca/problem25.pdf).

13 December 2026 · [A059](../research/approaches/A059.md) checks the [open hypotheses](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/89209da9024e7bde2520aca2397d8ca979a73e62) and [fixed-set examples](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/a2c21e676aec5c8a2218aaa12e8ebe4aea466411) against [C010](../research/claims/C010.md), [A053](../research/approaches/A053.md) and [A048 §1](../research/approaches/A048.md#1-which-classifiers-have-infinitely-many-fixed-classes). The literal lift and the controlled Scott-index example are ordinary arguments. The [surviving marks](#surviving-marks) and [C012](../research/claims/C012.md) supply the original comparison, without these extra conclusions. No priority claim.

### Observers that meet two specific target classes

13 December 2026 · [A060](../research/approaches/A060.md). Compare the [finite cut of C004](../formal/FrontierResearch/Bohm.lean#L100), [C008](../research/claims/C008.md) on closed observers, the [A046 bridge](../formal/FrontierResearch/FixedDescent/Bridge.lean#L83) and [A055](../research/approaches/A055.md) on inverse maps. The proof with a closing context uses only the [properties listed in the review](../reviews/A060.md), without assuming that equality of views implies β-conversion. The [C022 targets](../research/claims/C022.md) use the project's specific syntax. The two-target result is an ordinary deduction made here. It is separate from the earlier Lean-checked transfer, with no priority claim.

## Closed histories and the supporting arguments

13 December 2026 · [Review and pinned sources](../reviews/supporting-work.md) · [joint checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/99)

[The original question](https://tlca.di.unito.it/opltlca/problem25.pdf#page=1) and the MPSS distinction above continue to govern [A061–A067](../research/INDEX.md). The closed interpretation excludes fresh free parameters as counted answers. Intrigila and Biasone's normal-point result remains prior work. These records concern the remaining case or the limits of particular methods.

[The deed note](../notes/deed-box.md) identifies the construction borrowed from problem 24 and the additional closed image test. The [seed argument](../research/approaches/A061.md) uses the existing compiled tagged terms. The [range test](../notes/open-labels.md) and [rigidity proof](../notes/duplication-groups.md#16-changing-the-inverse-maps) concern different classifiers. The [selector examples](../reviews/A063.md) and [collision paths](../reviews/A064.md) include corrections and are ordinary arguments. The [missed-class proof](../results/deed-box/missed.md) and [stream proof](../research/approaches/A067.md) use the earlier [history diagonal](../research/claims/C015.md) and finite β certificates. These are project results at the referenced revisions. No external solution or priority claim is inferred from these tests.

## Single inputs, mixed calls and direct links

13 December 2026 · [First main receipt](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/99#issuecomment-7680487762) · [Release history](../reviews/supporting-work.md#integrated-follow-ups)

[A068](../research/approaches/A068.md) uses the C022 program and the fixed-class transfers of A055. [A069](../research/approaches/A069.md) uses C012 and A053, with an explicit reservation about the all-cut argument. [A070](../research/approaches/A070.md) uses the [finite syntax construction](../research/approaches/A012.md) and [C015](../research/claims/C015.md). It gives a sufficient test in the closed problem. [A071](../research/approaches/A071.md) uses the existing Statman and Barendregt stage construction, the C021 comparison and the A062 tests. The literal enumeration and the extra-endpoint example are ordinary arguments. The linked classifier already has infinitely many fixed classes. These are scoped project results and limits. No priority claim is made.

## Testing one input against several outputs

13 December 2026 · [A072](../research/approaches/A072.md) · [A073](../research/approaches/A073.md)

We rechecked [TLCA 25, p. 1](https://tlca.di.unito.it/opltlca/problem25.pdf) and [Intrigila and Biasone, abstract](https://www.cambridge.org/core/journals/mathematical-structures-in-computer-science/article/abs/on-the-number-of-fixed-points-of-a-combinator-in-lambda-calculus/54D130CA960CB5E191A7C6FB9B97181D). The normal-point result is theirs. All fixed classes here use closed terms modulo β. Fresh variables in intermediate reductions are proof devices. A further search for a general resolution, including recent work citing the count problem, gave no such proof in the material checked. This is not a priority claim or a full reading of the 2000 paper.

* [Manzonetto, Polonsky, Saurin and Simonsen, Proposition 4.4, pp. 14–15](https://www.irif.fr/~gmanzone/papers/ManzonettoPSS18.pdf#page=14) already gives the infinite count for Ω. Compare their Lemma 4.6 and Theorem 4.7 on recurrent zero points. Here A = D D is nonrecurrent. A072 concerns the maps preserving A and a second point. The paper's positive construction uses the [λI argument](../research/claims/C017.md).
* [Barendregt and Terwijn, pp. 2–4](https://www.math.ru.nl/~terwijn/publications/fixthm-addition.pdf#page=2), Definition 2.1, closed terms on p. 3 including footnote 2, and Ershov's recursion theorem, Theorem 3.1. The abstract route extends a partial search to a total function agreeing modulo β whenever the search succeeds, then takes a fixed code modulo β. The [Lean proof](../formal/FrontierResearch/Flexible.lean#L59) constructs the required diagonal directly. It searches the syntax of its own initial application. It assumes no operation recovering syntax from an arbitrary value.

The three PDF hashes matched the source entries above. No source PDF was added to this repository.
