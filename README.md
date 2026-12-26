# TLCA 25 · Closed fixed points

**Open.** How many closed solutions of `F X =β X` can a closed λ-term F have, counting each β-equivalence class once? The possible counts include **one** and **countably infinite**. Constants have one. The identity fixes every closed term. Every F has a solution and finite syntax gives a countable upper bound. **Can any finite number above one occur?** [Original question](https://tlca.di.unito.it/opltlca/problem25.pdf) · [Exact definitions](research/problem.md) · [Endpoint proof](research/claims/C001.md)

## Current work · 26 December 2026

[Research board](STATE.md) · [Guide to the arguments](notes/resolution/README.md) · [Issue map and archive](notes/resolution/integration/dec26.md) · [Claim registry](research/INDEX.md) · [Coordination](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/140)

| Direction | Result and next question |
| --- | --- |
| [Finite example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) | [Single-list comparison](notes/resolution/heights.md). If the two proposed answers merge, a trial must attain a particular minimum. The [cost test](notes/resolution/minimum-test.md) excludes left arms of four rounds or less. Can a more expensive trial pass the key test in the **same program**? Separation together with the exceptional tester and coverage away from its key would give [every positive finite count](research/claims/C027.md). This remains conditional. |
| [Infinitude](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) | Under the collision hypotheses, a missing root-active cover forces [a repeated copying call in every block of k full rounds](notes/resolution/prescribed.md). A [covered example](notes/resolution/rounds-test.md) has recurring candidates whose binder receives no argument. Can we exclude real calls for a full block? |
| [Small operators](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/153) | Lean proves infinitude for **40 size-15 terms** ([16 single-use](research/claims/C033.md) and [24 with two calls](research/claims/C035.md)) and [three size-13 terms](research/claims/C034.md). These are explicit operators. The census filters and their completeness are separate questions. |

Counting only the outputs of fixed-point combinators can [miss infinitely many solutions](notes/resolution/canonical-spectrum.md). Even [two tests of one program](notes/resolution/paired-spectrum.md) leave a gap to one equation on every closed input.

For reproduction see the [focused checks](notes/resolution/integration/dec26.md#recheck-the-additions) and [formal checks](#check-the-proof). The [exploration rules](AGENTS.md) allow checked Lean work and keep new publications and PDF builds on hold.

## Earlier results and working papers

[A cycle test for returns](research/approaches/A145.md) gives a restriction under the specified classifier and data hypotheses. If each tested input has only finitely many possible return values, no nontrivial selector cycle can occur. The general count remains open.

If the total is finite and greater than one, [every representative of every fixed class must expose exact copies of arbitrary closed terms](research/approaches/A144.md) in the specified developments. [The slot test](research/approaches/A142.md) relates collisions to erasure. These necessary conditions leave the total count open.

**[Read the four-page working paper (PDF)](output/pdf/canonical.pdf)** · [Editable LaTeX](paper/canonical.tex) · [Main Lean theorem](formal/FrontierResearch/Canonical.lean#L314) · [Independent checks](reviews/C022.md)

[A necessary condition for finite count](research/approaches/A139.md) now covers every closed fixed-point combinator applied to the specified classifier. Its value must agree with a listed entry. [Two tests on tagged solutions](research/approaches/A140.md) also suffice under the stated interpolation hypotheses. Neither result classifies every closed solution.

[Every positive finite count occurs on a restricted family of fixed points](research/approaches/A138.md). The same operators have infinitely many other fixed points. The [proof](notes/rotating-seeds.md) combines ordinary arguments with Lean lemmas. Related work gives [a limit on interpolation](research/approaches/A135.md), [bounds on delay after the first abstraction](research/approaches/A136.md) and [a necessary condition on surviving arguments](research/approaches/A137.md). The total count remains open.

[Two tests defeat the enlarged list](research/approaches/A134.md) even with separate anchors and the [returned arguments](research/approaches/A132.md) in place. Other results bound [the cost of joining delayed terms](research/approaches/A129.md) and characterize [Curry’s choice under a literal classifier](research/approaches/A133.md). The count for general operators remains open.

If there are finitely many fixed classes and one fixed point is unsolvable, [one depth gives the same Berarducci tree on every input](research/approaches/A131.md). This ordinary proof uses [bounds on projected histories](research/approaches/A130.md). Equal trees can still represent different β-classes. The [diagonal classifier](research/approaches/A127.md) also permits unequal pairs at every depth.

Under finite count, [one power suffices on the upper cone](research/approaches/A125.md) in the tree model. [Cyclic controls](research/approaches/A124.md) still yield the original count or infinitely many. [A bounded-answer criterion](research/approaches/A122.md) gives a sufficient condition for a closed retraction. The general finite count question remains open.

**Interim results · 14 December 2026.** [A117](research/approaches/A117.md) separates simultaneous equations from realization by one closed term. [Finite tests](research/approaches/A118.md) concern a sequence of maps. Even if a retraction exists, [a particular sequence can have no closed representative](research/approaches/A121.md). A separate [normalization bound](research/approaches/A119.md) covers a family of symmetric proofs. [Finite tests can miss a failure of closed realization](research/approaches/A123.md). A [separate construction](research/approaches/A120.md) preserves the fixed classes and periods of any operator while making every pair of distinct powers disagree on some closed input. The [two-input proof](supplements/proof.md) assumes both cutoff properties. Neither settles whether a finite count above one occurs.

**A count for two-sided composition.** For `G = λh x.F(h(R x))`, ask whether a power of either factor erases a free variable. If neither does, G has countably infinitely many closed fixed classes. If R erases, G has the same count as F. If F erases, G has one. An example shows why the infinite case need not transfer back to F. [Five-page PDF](output/pdf/composition.pdf) · [LaTeX](paper/composition.tex) · [Lean](formal/FrontierResearch/OpenProbe/Cases.lean#L12) · [Checks](reviews/A089.md)

**A condition for all finite sizes.** Suppose Q A fixes exactly A and B, and Q B fixes only B. A chain of length m then gives exactly m+1 classes. If Q B fixes only A instead, a [second construction](research/claims/C028.md) works under an extra condition. In this second case, a missing count would force a [third parameter](research/claims/C031.md) at which a reachable fixed point fails the three-value test. We have no example of either pair of rows. Testing only A and B can miss infinitely many solutions. [Working paper](output/pdf/spectrum.pdf) · [LaTeX](paper/spectrum.tex) · [Chain proof](formal/FrontierResearch/Spectrum.lean#L117) · [Binary count](formal/FrontierResearch/Forests.lean#L161) · [Third-row proof](formal/FrontierResearch/RowSeeds/Necessary.lean#L49) · [Reviews](reviews/A079.md) · [New checks](reviews/A086.md)

**Two simultaneous equations.** Two injective maps can have exactly two common fixed classes and infinitely many each. A single family realizes every finite common count, even zero. For some pairs of answers no finite fixed set of one map can recover both by a closed decoder. [One-link example](notes/two-images.md) · [General construction](notes/joint-images.md) · [Lean](formal/FrontierResearch/JointImages/Main.lean) · [Limits](formal/FrontierResearch/JointImages/Limits.lean)

**How much recursion can a finite observation see?** For a finite fixed set, an observation taking p parallel rounds on a periodic point already succeeds after a sublinear number of iterations from any input. There must also be a fixed class at least as fast as every other one up to a constant. If each of two answers falls arbitrarily far behind the other, [three explicit candidates](notes/fastest-point.md) include a third class. [Depth and rates](notes/visible-recursion.md) · [Lean](formal/FrontierResearch/FastestPoint/Main.lean) · [Checks](reviews/A107.md)

**Why the selected list fails.** Its search rule merges every pair of selected data, even when the whole list is selected. Any nonempty selection leaves exactly one closed fixed class. [Three-call proof](notes/restricted-feedback.md) · [Lean](formal/FrontierResearch/RestrictedFeedback/Main.lean) · [Scope](reviews/A103.md)

**Return times.** Start with finitely many periodic points, including two distinct classes. There are infinitely many disjoint orbits outside their components with predecessors at every depth. If any new orbit repeats, the time between repeats must return every listed point. For example, cycles of lengths two and three require a multiple of six. The new orbits may never repeat. [Paper, §§4–5](output/pdf/equations.pdf#page=4) · [LaTeX](paper/equations.tex) · [Lean](formal/FrontierResearch/PeriodicRows.lean#L339) · [Gap](research/claims/C029.md#what-remains)

**One array for every inequality.** The same array of histories can take arbitrary periodic assignments after enough initial rows are dropped. How many rows suffice depends on which two terms must stay distinct. [Theorem 7 and its limit](output/pdf/equations.pdf#page=6) · [Cutoff in Lean](formal/FrontierResearch/TailAssignments.lean#L266) · [Independent readers](reviews/C030.md) · [One array of programs for different operators](notes/choice-orbits.md)

**One input.** If F has finitely many fixed classes, there is one closed Z with this property. Whenever H Z and H W are fixed, they are β-equivalent. This holds for every closed H and W. Can two different fixed classes alone force a violation for each Z? [Four-page PDF](output/pdf/oneinput.pdf) · [LaTeX](paper/oneinput.tex) · [Lean](formal/FrontierResearch/Flexible.lean#L145) · [Review](reviews/oneinput.md)

**Why the choice of pair matters.** Fix two inequivalent solutions A and B. If for each closed T some H fixes A and B and makes H T a solution, F has infinitely many fixed classes. For Ω this fails for one pair on every nonfixed T, yet succeeds for infinitely many other pairs. [Earlier test](research/approaches/A070.md) · [Counterexample](research/approaches/A072.md) · [Lean](formal/FrontierResearch/Rigid.lean#L228) · [Previous reviews](reviews/supporting-work.md#integrated-follow-ups)

**Choosing a second solution.** Even with a promise of infinitely many classes and one solution in hand, no program can always halt with a finite list guaranteed to include a different fixed class. This is an ordinary proof. It leaves open what one can do with two inequivalent solutions. [Paper](output/pdf/selection.pdf) · [LaTeX](paper/selection.tex) · [Review](reviews/A048.md)

**Reduction to a smaller family.** Every attainable count occurs for a closed β-normal function in which one binder has two uses, one has none and every other binder has one. The function has a simple type of order three. This reduction is an ordinary proof. [Four-page PDF](output/pdf/once.pdf) · [LaTeX](paper/once.tex) · [Review](reviews/A044.md)

**Lean result.** For `F = λx y₁…yₘ.T`, suppose `x` occurs at most once in `T` and each binder inside `T` binds at most one occurrence. The other outer parameters may repeat. The count is **one** if some iterate erases a fresh input and **infinite** otherwise. Lean checks this criterion. A separate proof shows that no algorithm can always choose the case. [Paper](output/pdf/affine.pdf) · [LaTeX](paper/affine.tex) · [Lean](formal/FrontierResearch/AffineIterates.lean#L341) · [Checks](reviews/C024.md)

For a β-normal function of simple type of order at most two, its first variable decides the count. If it occurs in the body, the count is infinite. Otherwise it is one. A single type of order three already realizes every attainable count. All solutions remain untyped. [Paper](output/pdf/order.pdf) · [LaTeX](paper/order.tex) · [Lean test](formal/FrontierResearch/Order.lean#L121) · [Order-three theorem](formal/FrontierResearch/Dispatch.lean#L281) · [Checks](reviews/C023.md)

## What the paper proves

A fixed point combinator Y makes a uniform choice for each F, satisfying `Y f =β f (Y f)` at a fresh variable f. We construct one closed C where **all choices Y C agree, yet infinitely many other closed fixed classes exist**. Counting these choices alone can miss infinitely many solutions. [C022](research/claims/C022.md) checks all closed Y in Lean. The paper handles open Y with a closed output class by substitution.

**Two closed tests suffice for a related construction.** Suppose Y Ω and Y (Ω Ω) are each periodic under their respective inputs. All such Y agree at a single constructed operator C. Infinitely many other C-fixed classes remain out of reach even with arbitrarily long unary unfoldings. [Proof and strictness](notes/closed-choices.md) · [Lean](formal/FrontierResearch/ClosedChoices/Main.lean) · [Review](reviews/A108.md)

Given two distinct fixed points, [no finite list of programs](notes/finite-templates.md) applied to the operator and both points can guarantee a third, even when infinitely many exist. [Lean](formal/FrontierResearch/FiniteTemplates/Main.lean#L96)

Intrigila and Biasone proved the one-or-infinite alternative when a normal fixed point exists. Manzonetto, Polonsky, Saurin and Simonsen separated the open and closed questions. Their finite examples use sensible theories, which identify all unsolvable terms. They leave pure β open. Our construction uses a classifier based on Statman and Barendregt’s work on Plotkin terms. [Sources and scope](sources/README.md)

In a finite counterexample, [every solution would have to generate each closed term as a subterm of some reduct](research/claims/C006.md). The [stream](research/approaches/A033.md) and [orbit](research/approaches/A034.md) arguments explain why restricted counts and infinite orbits still leave the question open. These are reviewed mathematical arguments outside Lean. [Current state](STATE.md) · [Research index](research/INDEX.md) · [Open question](research/questions/Q001.md) · [Plan](research/PLAN.md)

A [two-class construction](research/approaches/A045.md) has exactly two fixed classes on its intended subset. The [full count](notes/two-classes.md#3-the-exact-kernel) is infinite. [Lean](formal/FrontierResearch/TwoClasses/Gate.lean#L123) checks the implication under explicit hypotheses. [Review](reviews/A045.md)

Even changing both return maps cannot retract all inputs onto that particular subset. [Three test inputs](notes/paired-return.md#1-three-inputs-suffice) already force a contradiction. [Lean bound](formal/FrontierResearch/PairedReturn/Obstruction.lean#L80) · [Exact scope](reviews/A050.md). Other realizations remain open. In fact, any finite test list chosen in advance can be passed by changing the construction. [Proof and limits](research/approaches/A057.md) · [Lean hypotheses](reviews/A057.md)

[Two variants](research/approaches/A076.md) show why one mixed input test cannot cover every classifier. The second passes all those tests and still fails elsewhere. Both fail a [test with two separate equations](research/approaches/A087.md). Each direct proposal fixes infinitely many classes outside its intended subset. [Proof](notes/suffix-return.md) · [Lean hypotheses and review](reviews/A076.md)

[Lean verifies a separation theorem](research/claims/C025.md) for list classifiers. A common bound on one side of the comparisons gives infinitely many fixed classes outside the list, even when every entry is fixed. [Exact statement](formal/FrontierResearch/Directed/Separate.lean#L88) · [Checks](reviews/C025.md)

A [directed comparison](research/approaches/A047.md) shows that the entire sequence of tagged solutions used for the test below can agree even when infinitely many other classes exist. [Proof checks](reviews/A047.md)

A [test using two solutions](research/approaches/A046.md) tracks selected occurrences through reduction. [Lean](formal/FrontierResearch/FixedDescent/Descent.lean#L77) also checks why generation and nonrecurrence alone cannot force smaller common reducts. [Review](reviews/A046.md)

Even when just one binder is used twice, one fixed class can support arbitrarily many separate changes, while infinitely many others permit none. [Criterion and examples](research/approaches/A051.md) · [Lean test on labelled terms](formal/FrontierResearch/DuplicationGroups/Width.lean#L199) · [Review](reviews/A051.md)

With two fixed points supplied, [one restricted family of guesses can still miss every third class](research/approaches/A052.md). A [second test](research/approaches/A053.md) gives a transformation preserving the count where two changes that work separately fail together on every comparison of colliding tags. Both arguments are ordinary proofs. The unrestricted selection question stays open.

For the original canonical example, [Lean proves the padded solutions are pairwise inequivalent and miss both previously displayed families](research/approaches/A055.md), even with arbitrary closed tags in the second family. The count was already infinite. [Combined theorem](formal/FrontierResearch/DuplicationGroups/Distinct.lean#L128) · [Scope](reviews/A055.md)

## Check the proof

From the repository root, use Python 3.12 with Lean 4.33.1, Lake and leanchecker. The command checks the formal results, audits theorem axioms and replays the kernel. No external Lean packages are required.

```sh
python3 scripts/check_formal.py
```

To include the [finite controls](experiments/records/E001.md) and the repository tests in a clean clone, use `python3 scripts/reproduce.py --formal --output ../TLCA-25-check` with a fresh output path.

[Formal guide](formal/README.md) · [Core definitions](formal/FrontierResearch.lean) · [Latest formal checks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/actions/workflows/formal.yml?query=branch%3Amain) · [Earlier range tests](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/94)

## Working papers

Each PDF is the reading copy. Its linked LaTeX file contains all definitions and references needed to compile it on its own. [Edition checks and hashes](reviews/A049.md). The result links give the precise assumptions and reviews. The injective, extra-preimage and invariant-range proofs use partition properties as explicit hypotheses in Lean. The count on the invariant range would extend to all inputs if the required retraction exists. That step remains open.

<details>
<summary>All 29 working papers, editable sources and Lean coverage</summary>

| Result and scope | Source | Read | Lean coverage |
| --- | --- | --- | --- |
| [Closed fixed points of two-sided composition](research/claims/C032.md) | [TeX](paper/composition.tex) | [PDF](output/pdf/composition.pdf) | [Three cases](formal/FrontierResearch/OpenProbe/Cases.lean#L12), [observer test](formal/FrontierResearch/OpenProbe/Observer.lean#L67) and [closed applications](formal/FrontierResearch/OpenProbe/Readout.lean#L96) |
| [A condition for all positive finite fixed-point counts](research/claims/C027.md) | [TeX](paper/spectrum.tex) | [PDF](output/pdf/spectrum.pdf) | [Exact conditional count](formal/FrontierResearch/Spectrum.lean#L117), [converse for three words](formal/FrontierResearch/Spectrum.lean#L142) and [checks](reviews/A078.md) |
| [Assigning cycles to complete orbits](research/claims/C029.md) | [TeX](paper/equations.tex) | [PDF](output/pdf/equations.pdf) | [All cycles](formal/FrontierResearch/PeriodicRows.lean#L229), [fixed assignments](research/claims/C026.md), [cutoffs](research/claims/C030.md), [first](reviews/A075.md), [second](reviews/A081.md) and [current checks](reviews/C030.md) |
| [Testing closed fixed classes at one input](research/approaches/A073.md) | [TeX](paper/oneinput.tex) | [PDF](output/pdf/oneinput.pdf) | [Finite obstruction](formal/FrontierResearch/Flexible.lean#L145) and [both tests for Ω](formal/FrontierResearch/Flexible.lean#L261) |
| [Choosing a second closed fixed point](research/approaches/A048.md) | [TeX](paper/selection.tex) | [PDF](output/pdf/selection.pdf) | [Directed separation](formal/FrontierResearch/Directed/Separate.lean#L88). The selection proof is outside Lean. |
| [One doubled variable suffices](research/approaches/A043.md) | [TeX](paper/once.tex) | [PDF](output/pdf/once.pdf) | [Background compiler](formal/FrontierResearch/Factor.lean#L82). The reduction is outside Lean. |
| [When an iterate forgets its input](research/claims/C024.md) | [TeX](paper/affine.tex) | [PDF](output/pdf/affine.pdf) | [Erasure criterion](formal/FrontierResearch/AffineIterates.lean). The undecidability proof is outside Lean. |
| [Counting closed fixed points at orders two and three](research/claims/C023.md) | [TeX](paper/order.tex) | [PDF](output/pdf/order.pdf) | [Decision](formal/FrontierResearch/Order.lean) and [bijection](formal/FrontierResearch/Dispatch.lean) |
| [One canonical class and infinitely many other fixed classes](research/claims/C022.md) | [TeX](paper/canonical.tex) | [PDF](output/pdf/canonical.pdf) | [All closed generators](formal/FrontierResearch/Canonical.lean) |
| [Which inputs does a Plotkin term identify?](research/claims/C021.md) | [TeX](paper/links.tex) | [PDF](output/pdf/links.pdf) | [Exact equivalence](formal/FrontierResearch/Links.lean) |
| [A Plotkin term with no fixed list entry](research/claims/C020.md) | [TeX](paper/payload.tex) | [PDF](output/pdf/payload.pdf) | [Descent and infinitude](formal/FrontierResearch/Payload.lean) |
| [A test using smaller common reducts](research/claims/C019.md) | [TeX](paper/shorten.tex) | [PDF](output/pdf/shorten.pdf) | [Descent criterion](formal/FrontierResearch/Shorten.lean) |
| [One unused binder preserves every attainable count](research/claims/C018.md) | [TeX](paper/oneerase.tex) | [PDF](output/pdf/oneerase.pdf) | [Representation](formal/FrontierResearch/OneErase.lean) |
| [Nonerasing combinators](research/claims/C017.md) | [TeX](paper/relevant.tex) | [PDF](output/pdf/relevant.pdf) | [Infinitude](formal/FrontierResearch/Relevant.lean) |
| [Finite counts on an invariant range](research/claims/C016.md) | [TeX](paper/slots.tex) | [PDF](output/pdf/slots.pdf) | [Conditional retraction criterion](formal/FrontierResearch/Projection.lean) |
| [Two fixed classes give infinitely many disjoint orbits](research/claims/C015.md) | [TeX](paper/histories.tex) | [PDF](output/pdf/histories.pdf) | [Complete orbits](formal/FrontierResearch/Histories.lean) |
| [What late iterates at Ω generate](research/claims/C014.md) | [TeX](paper/iterates.tex) | [PDF](output/pdf/iterates.pdf) | [Iterates and observers](formal/FrontierResearch/FiniteIterates.lean) |
| [When an iterate must be constant](research/claims/C013.md) | [TeX](paper/tail.tex) | [PDF](output/pdf/tail.pdf) | [Uniform bound](formal/FrontierResearch/Tail.lean) |
| [A closed left inverse, tested on two inputs](research/claims/C012.md) | [TeX](paper/probes.tex) | [PDF](output/pdf/probes.pdf) | [Two probes](formal/FrontierResearch/Probes.lean) |
| [An extra preimage at chosen fixed classes](research/claims/C011.md) | [TeX](paper/anchors.tex) | [PDF](output/pdf/anchors.pdf) | [Assumes `Realizes`](formal/FrontierResearch/Anchors.lean) |
| [An injective combinator with the same cycles](research/claims/C010.md) | [TeX](paper/injective.tex) | [PDF](output/pdf/injective.pdf) | [Conditional representation and dichotomyIff](formal/FrontierResearch/Injective.lean) |
| [A stable occurrence of the argument](research/claims/C009.md) | [TeX](paper/address.tex) | [PDF](output/pdf/address.pdf) | [infinite, applied and zeroFunction](formal/FrontierResearch/Address.lean) |
| [Closed observers and several arguments](research/claims/C008.md) | [TeX](paper/contexts.tex) | [PDF](output/pdf/contexts.pdf) | [observer, tupleConstant and strictExample](formal/FrontierResearch/Contexts.lean) |
| [All attainable counts with only nonrecurrent universal generators](research/claims/C007.md) | [TeX](paper/allpoints.tex) | [PDF](output/pdf/allpoints.pdf) | [representation and restrictedIff](formal/FrontierResearch/AllPoints.lean) |
| [Universal generation in every finite counterexample](research/claims/C006.md) | [TeX](paper/generator.tex) | [PDF](output/pdf/generator.pdf) | [missingPoint and universalReduct](formal/FrontierResearch/Generator.lean) |
| [Recurrent points and unavoidable subterms](research/claims/C005.md) | [TeX](paper/recurrence.tex) | [PDF](output/pdf/recurrence.pdf) | [recurrentPoint and exceptionalInjection](formal/FrontierResearch/Recurrence.lean) |
| [Finite observations and the normal-point theorem](research/claims/C004.md) | [TeX](paper/bohm.tex) | [PDF](output/pdf/bohm.pdf) | [distinctViews and normalizablePoint](formal/FrontierResearch/Bohm.lean) |
| [Later head, one fixed simple type](research/claims/C003.md) | [TeX](paper/factor.tex) | [PDF](output/pdf/factor.pdf) | [fixedIso and dichotomyIff](formal/FrontierResearch/Factor.lean) |
| [First argument at the head](research/claims/C002.md) | [TeX](paper/head.tex) | [PDF](output/pdf/head.pdf) | [firstArgument](formal/FrontierResearch/Head.lean) |

### How general is the construction?

Every attainable count occurs for a normal combinator of [one fixed simple type](research/claims/C003.md). The solutions are still untyped.

### What happens when the first variable is at the head?

For F = λx.x x and D = λu p.(u u p)(u u p), the term D D P reduces to (D D P)(D D P). The [proof for a first head variable](research/claims/C002.md) shows why the chosen normal tags give different classes.

</details>

### Archived build instructions

The commands below document past builds. The [publication freeze](AGENTS.md) is in effect.

Use Tectonic 0.17.0 from the repository root. Each source also gives the command for a standalone build. The first build may download standard packages. Build the main article with

```sh
mkdir -p work/TLCA-25-papers
SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode --outdir work/TLCA-25-papers paper/canonical.tex
```

To rebuild all 29 papers in sequence and compare the bytes with the reading copies, run

```sh
mkdir -p work/TLCA-25-papers
for source in paper/*.tex; do
  SOURCE_DATE_EPOCH=1797120000 tectonic -Z deterministic-mode --outdir work/TLCA-25-papers "$source" || exit 1
  stem=$(basename "$source" .tex)
  cmp "work/TLCA-25-papers/$stem.pdf" "output/pdf/$stem.pdf" || exit 1
done
```

[Previous edition of the first 21 papers](reviews/latex.md) · [Order paper](reviews/C023.md) · [Affine paper](reviews/C024.md) · [Single doubled variable](reviews/A044.md) · [Catalogue checks](reviews/catalog.md) · [One input](reviews/oneinput.md) · [Orbit assignments](reviews/A075.md) · [Dependent choices](reviews/A078.md) · [Reversed row](reviews/A079.md)

Codex produced the research drafts and Lean code. Separate Codex agents reviewed the proofs. See the [main paper’s review](reviews/C022.md) and the reviews linked from each result. These are working papers without external peer review.
