# TLCA 25 · Closed fixed points

[Latest paper (LaTeX)](paper/canonical.tex) · [Latest paper (PDF)](output/pdf/canonical.pdf) · [All working papers](#working-papers) · [Lean guide](formal/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem25.pdf) · [Status](STATE.md)

**TLCA 25 remains open. The verified sizes are 1 and ℵ₀.** Can the number of closed fixed classes under β be finite and greater than one? If so, **every reduct of every solution must generate every closed term**. Given any closed term D, some further reduction must produce D exactly as a subtree. See the [three-page proof](output/pdf/generator.pdf).

**All fixed point combinators can agree and still miss infinitely many solutions.** For a single closed C, every canonical choice Y C gives the same β-class. There are infinitely many pairwise inequivalent closed fixed points outside that class. See the [four-page proof](output/pdf/canonical.pdf) and [Lean theorem](formal/FrontierResearch/Canonical.lean#L314).

**If every binder is used, there are infinitely many closed fixed classes.** This also holds if the function has any such closed representative under β. The [two-page proof](output/pdf/relevant.pdf) builds a label that must survive even when reduction makes many copies.

**With one unused binder the whole counting problem remains.** Every attainable count occurs for a closed normal function of one fixed simple type with just one unused binder. The [two-page proof](output/pdf/oneerase.pdf) shows where that binder occurs and why the fixed classes correspond.

**Two fixed classes force infinitely many disjoint complete orbits.** Each has a predecessor at every step. If the fixed count is finite and greater than one, infinitely many of those orbits never reach a fixed class. The [four-page proof](output/pdf/histories.pdf) explains why the orbit count alone leaves the fixed count open.

**A finite counterexample would also restrict finite iterates.** Start at Ω = (λx.x x)(λx.x x). Every sufficiently late iterate, in every closed representative, must generate every closed term. The [four-page proof](output/pdf/iterates.pdf) gives the same bound for all observations that still distinguish inputs at every depth.

**If a fixed point is normal and there are only finitely many fixed classes, some iterate sends every closed input to that point.** The number of steps is the same for all inputs. A normal point on a longer cycle forces infinitely many fixed classes. The [four-page proof](output/pdf/tail.pdf) also treats recurrent points and terms missing a closed subterm in all their reducts.

**A closed left inverse gives infinitely many classes.** If one closed J satisfies J(F X) =β X, checking just Ω and I as inputs suffices. A collision between tagged solutions would make one context return the free input along two different lines. The [four-page proof](output/pdf/probes.pdf) rules this out.

**It suffices to solve the problem for injective combinators.** One closed transformation preserves all fixed classes and all longer cycles up to bijection. Applied to a constant it gives an injective function with exactly one periodic class. The [three-page proof](output/pdf/injective.pdf) uses Statman and Barendregt's partition theorem. [Lean](formal/FrontierResearch/Injective.lean#L109) checks the reduction with that theorem's conclusion as an explicit hypothesis.

**A chosen fixed class can have exactly one extra input.** The [construction](output/pdf/anchors.pdf) does this at any finite list of fixed classes and gives each one a normal extra input. It preserves all cycles. The existence of the partition realizer again uses the published theorem.

**A single surviving copy of the argument can give an infinite family.** In λx y.y x (x x), follow the first x after y. It stays in place however the last two copies interact. The [three-page proof](output/pdf/address.pdf) gives the exact condition and also recovers the closed case of Manzonetto, Polonsky, Saurin and Simonsen's Proposition 4.4.

**A closed term H can reveal a difference hidden in the solutions.** Suppose H X and H Y differ under β for two solutions X and Y. If H Z for any one solution Z has a recurrent representative or one missing a closed subterm from all reducts, there are countably infinitely many fixed classes. The [four-page proof](output/pdf/contexts.pdf) includes a case where the previous tests on the solutions themselves give no answer.

**Two closed fixed points that differ on a finite observation force countably infinitely many β-classes.** An observation may expose a binder, a variable with its arguments, or any finite part obtained by repeating those steps. It can stop at any point. The [five-page proof](output/pdf/bohm.pdf) gives an explicit sequence of pairwise inequivalent solutions. It also proves the published normal-point case.

**A recurrent solution also suffices for one or infinitely many classes.** Recurrent means every reduct can return to that solution. For example, Ω and Ω Ω reduce only to themselves and have identical finite observations. They still differ under β. The [three-page proof](output/pdf/recurrence.pdf) applies if either is fixed.

All solutions in a finite counterexample must agree on every finite observation and meet a [further condition on their subterms](research/claims/C005.md).

**The two conditions on generation and recurrence alone preserve every attainable count.** Given any F, we can add a universal generator to its solutions and then recover the originals by projection. The [three-page construction](output/pdf/allpoints.pdf) proves that every resulting solution generates every closed term and none is recurrent.

## How general is the construction?

**Every attainable count occurs for a function of the form λx y. y (x P Q).** Here P is fixed and Q encodes a finite application tree. The function is in β-normal form, uses x once and always has the same simple type. We count all closed solutions of the untyped equation F X =β X. The [two inverse maps](research/claims/C003.md) show exactly why this family still contains the whole problem.

## What happens when the first variable is at the head?

**A closed function has infinitely many closed fixed points if it has a head normal form beginning with its first argument**, as in λx y. x (y x). This includes arbitrary arguments, even ones that never normalize. We count β-equivalence classes throughout.

For example, take F = λx.x x and D = λu p.(u u p)(u u p). For every closed P,

```text
D D P  →  (λp.(D D p)(D D p)) P  →  (D D P)(D D P).
```

So D D P is fixed. Why are the answers different? For the tags λz.z, λz.z z, λz.z (z z), and so on, every reduct still identifies the original tag. By confluence no two solutions in this family are β-convertible.

Every closed F has a fixed point and at most countably many classes. Constants attain one and the identity attains countably many.

See the [endpoint proof](research/claims/C001.md) and [Lean definitions and examples](formal/FrontierResearch.lean).

## Working papers

These papers prove partial results for closed terms under β alone. Each result links to its exact statement, assumptions and review. The [source notes](sources/README.md) give attribution and page references, including the normal-point result of Intrigila and Biasone and the work of Manzonetto, Polonsky, Saurin and Simonsen.

The injective, extra-preimage and invariant-range proofs use the partition theorem of Statman and Barendregt. Lean takes the required partition properties as hypotheses in those proofs. A finite count on the invariant range would extend to all closed terms **if** the stated retraction exists. Its existence remains open. In the latest paper, extending the result to open generators with a closed output class uses an ordinary substitution argument.

| Result and scope | Source | Paper | Lean coverage |
| --- | --- | --- | --- |
| [One canonical class and infinitely many other fixed classes](research/claims/C022.md) | [LaTeX](paper/canonical.tex) | [PDF](output/pdf/canonical.pdf) | [All closed generators](formal/FrontierResearch/Canonical.lean) |
| [Which inputs does a Plotkin term identify?](research/claims/C021.md) | [LaTeX](paper/links.tex) | [PDF](output/pdf/links.pdf) | [Exact equivalence](formal/FrontierResearch/Links.lean) |
| [A Plotkin term with no fixed list entry](research/claims/C020.md) | [LaTeX](paper/payload.tex) | [PDF](output/pdf/payload.pdf) | [Descent and infinitude](formal/FrontierResearch/Payload.lean) |
| [A test using smaller common reducts](research/claims/C019.md) | [LaTeX](paper/shorten.tex) | [PDF](output/pdf/shorten.pdf) | [Descent criterion](formal/FrontierResearch/Shorten.lean) |
| [One unused binder preserves every attainable count](research/claims/C018.md) | [LaTeX](paper/oneerase.tex) | [PDF](output/pdf/oneerase.pdf) | [Representation](formal/FrontierResearch/OneErase.lean) |
| [Nonerasing combinators](research/claims/C017.md) | [LaTeX](paper/relevant.tex) | [PDF](output/pdf/relevant.pdf) | [Infinitude](formal/FrontierResearch/Relevant.lean) |
| [Finite counts on an invariant range](research/claims/C016.md) | [LaTeX](paper/slots.tex) | [PDF](output/pdf/slots.pdf) | [Conditional retraction criterion](formal/FrontierResearch/Projection.lean) |
| [Two fixed classes give infinitely many disjoint orbits](research/claims/C015.md) | [LaTeX](paper/histories.tex) | [PDF](output/pdf/histories.pdf) | [Complete orbits](formal/FrontierResearch/Histories.lean) |
| [What late iterates at Ω generate](research/claims/C014.md) | [LaTeX](paper/iterates.tex) | [PDF](output/pdf/iterates.pdf) | [Iterates and observers](formal/FrontierResearch/FiniteIterates.lean) |
| [When an iterate must be constant](research/claims/C013.md) | [LaTeX](paper/tail.tex) | [PDF](output/pdf/tail.pdf) | [Uniform bound](formal/FrontierResearch/Tail.lean) |
| [A closed left inverse, tested on two inputs](research/claims/C012.md) | [LaTeX](paper/probes.tex) | [PDF](output/pdf/probes.pdf) | [Two probes](formal/FrontierResearch/Probes.lean) |
| [An extra preimage at chosen fixed classes](research/claims/C011.md) | [LaTeX](paper/anchors.tex) | [PDF](output/pdf/anchors.pdf) | [Assumes `Realizes`](formal/FrontierResearch/Anchors.lean) |
| [An injective combinator with the same cycles](research/claims/C010.md) | [LaTeX](paper/injective.tex) | [PDF](output/pdf/injective.pdf) | [Conditional representation and dichotomyIff](formal/FrontierResearch/Injective.lean) |
| [A stable occurrence of the argument](research/claims/C009.md) | [LaTeX](paper/address.tex) | [PDF](output/pdf/address.pdf) | [infinite, applied and zeroFunction](formal/FrontierResearch/Address.lean) |
| [Closed observers and several arguments](research/claims/C008.md) | [LaTeX](paper/contexts.tex) | [PDF](output/pdf/contexts.pdf) | [observer, tupleConstant and strictExample](formal/FrontierResearch/Contexts.lean) |
| [All attainable counts with only nonrecurrent universal generators](research/claims/C007.md) | [LaTeX](paper/allpoints.tex) | [PDF](output/pdf/allpoints.pdf) | [representation and restrictedIff](formal/FrontierResearch/AllPoints.lean) |
| [Universal generation in every finite counterexample](research/claims/C006.md) | [LaTeX](paper/generator.tex) | [PDF](output/pdf/generator.pdf) | [missingPoint and universalReduct](formal/FrontierResearch/Generator.lean) |
| [Recurrent points and unavoidable subterms](research/claims/C005.md) | [LaTeX](paper/recurrence.tex) | [PDF](output/pdf/recurrence.pdf) | [recurrentPoint and exceptionalInjection](formal/FrontierResearch/Recurrence.lean) |
| [Finite observations and the normal-point theorem](research/claims/C004.md) | [LaTeX](paper/bohm.tex) | [PDF](output/pdf/bohm.pdf) | [distinctViews and normalizablePoint](formal/FrontierResearch/Bohm.lean) |
| [Later head, one fixed simple type](research/claims/C003.md) | [LaTeX](paper/factor.tex) | [PDF](output/pdf/factor.pdf) | [fixedIso and dichotomyIff](formal/FrontierResearch/Factor.lean) |
| [First argument at the head](research/claims/C002.md) | [LaTeX](paper/head.tex) | [PDF](output/pdf/head.pdf) | [firstArgument](formal/FrontierResearch/Head.lean) |

### Build the papers

Each source is a standalone article with its references in the text. From the repository root, use Tectonic 0.17.0. The first build may fetch standard TeX packages. This command writes fresh PDFs to a separate directory, one paper at a time.

```sh
mkdir -p work/TLCA-25-papers
for source in paper/*.tex; do
  tectonic --outdir work/TLCA-25-papers "$source" || exit 1
done
```

See the [collection check](reviews/latex.md) for the comparison with the published papers.

## Check the proof

Use Lean 4.33.1 with Lake and leanchecker, plus Python 3.12. No external Lean packages are needed.

```sh
python3 scripts/check_formal.py
```

[Reproduction guide](formal/README.md) · [Exact problem](research/problem.md) · [Sources](sources/README.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md)
