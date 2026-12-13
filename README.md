# TLCA 25 · Closed fixed points

[Canonical choices](output/pdf/canonical.pdf) · [One unused binder](output/pdf/oneerase.pdf) · [Nonerasing functions](output/pdf/relevant.pdf) · [Counts on an invariant range](output/pdf/slots.pdf) · [Complete orbits](output/pdf/histories.pdf) · [Finite iterates at Ω](output/pdf/iterates.pdf) · [Constant iterates](output/pdf/tail.pdf) · [Left inverses](output/pdf/probes.pdf) · [Injective combinators](output/pdf/injective.pdf) · [Normal preimages](output/pdf/anchors.pdf) · [Stable positions](output/pdf/address.pdf) · [Observer theorem](output/pdf/contexts.pdf) · [Limits of the criteria](output/pdf/allpoints.pdf) · [Universal generation](output/pdf/generator.pdf) · [Finite observations](output/pdf/bohm.pdf) · [Recurrent points](output/pdf/recurrence.pdf) · [Normal encoding](output/pdf/factor.pdf) · [First argument](output/pdf/head.pdf) · [Lean guide](formal/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem25.pdf) · [Status](STATE.md)

**The verified sizes are 1 and ℵ₀.** Can the number of closed fixed classes under β be finite and greater than one? If so, **every reduct of every solution must generate every closed term**. Given any closed term D, some further reduction must produce D exactly as a subtree. See the [three-page proof](output/pdf/generator.pdf).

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

| Result | Mathematics | Lean |
| --- | --- | --- |
| Existence, countability and examples | [Endpoint proof](research/claims/C001.md) | [endpoints](formal/FrontierResearch.lean) |
| First argument at the head | [Scope and proof](research/claims/C002.md) | [firstArgument](formal/FrontierResearch/Head.lean) |
| Later head, one fixed simple type | [Equivalence](research/claims/C003.md) | [fixedIso and dichotomyIff](formal/FrontierResearch/Factor.lean) |
| Finite observations and the normal-point theorem | [Proof and scope](research/claims/C004.md) | [distinctViews and normalizablePoint](formal/FrontierResearch/Bohm.lean) |
| Recurrent points and unavoidable subterms | [Proof and scope](research/claims/C005.md) | [recurrentPoint and exceptionalInjection](formal/FrontierResearch/Recurrence.lean) |
| Universal generation in every finite counterexample | [Proof and scope](research/claims/C006.md) | [missingPoint and universalReduct](formal/FrontierResearch/Generator.lean) |
| All attainable counts with only nonrecurrent universal generators | [Proof and scope](research/claims/C007.md) | [representation and restrictedIff](formal/FrontierResearch/AllPoints.lean) |
| Closed observers and several arguments | [Proof and scope](research/claims/C008.md) | [observer, tupleConstant and strictExample](formal/FrontierResearch/Contexts.lean) |
| A stable occurrence of the argument | [Proof and scope](research/claims/C009.md) | [infinite, applied and zeroFunction](formal/FrontierResearch/Address.lean) |
| An injective combinator with the same cycles | [Proof and scope](research/claims/C010.md) | [Conditional representation and dichotomyIff](formal/FrontierResearch/Injective.lean) |

## Check the proof

Use Lean 4.33.1 with Lake and leanchecker, plus Python 3.12. No external Lean packages are needed.

```sh
python3 scripts/check_formal.py
```

[Reproduction guide](formal/README.md) · [Injective construction source](paper/injective.tex) · [Stable position source](paper/address.tex) · [Observer source](paper/contexts.tex) · [Restriction source](paper/allpoints.tex) · [Generator source](paper/generator.tex) · [Observation source](paper/bohm.tex) · [Recurrence source](paper/recurrence.tex) · [Equivalence source](paper/factor.tex) · [Separation source](paper/head.tex) · [Exact problem](research/problem.md) · [Sources](sources/README.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md)

Build the universal generation paper with `tectonic -o output/pdf paper/generator.tex`. Use the same command with `paper/injective.tex`, `paper/address.tex`, `paper/contexts.tex`, `paper/allpoints.tex`, `paper/bohm.tex`, `paper/recurrence.tex`, `paper/factor.tex` and `paper/head.tex` for the companion proofs.
