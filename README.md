# TLCA 25 · Closed fixed points

[Two-page equivalence](output/pdf/factor.pdf) · [Four-page separation proof](output/pdf/head.pdf) · [Lean guide](formal/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem25.pdf) · [Status](STATE.md)

**Every attainable count occurs for a function of the form λx y. y (x P Q).** Here P is fixed and Q encodes a finite application tree. The function is in β-normal form, uses x once and always has the same simple type. We count all closed solutions of the untyped equation F X =β X. The [two inverse maps](research/claims/C003.md) show exactly why this family still contains the whole problem.

## What happens when the first variable is at the head?

**A closed function has infinitely many closed fixed points if it has a head normal form beginning with its first argument**, as in λx y. x (y x). This includes arbitrary arguments, even ones that never normalize. We count β-equivalence classes throughout.

For example, take F = λx.x x and D = λu p.(u u p)(u u p). For every closed P,

```text
D D P  →  (λp.(D D p)(D D p)) P  →  (D D P)(D D P).
```

So D D P is fixed. Why are the answers different? For the tags λz.z, λz.z z, λz.z (z z), and so on, every reduct still identifies the original tag. By confluence no two solutions in this family are β-convertible.

**The general problem remains open here.** Every closed F has a fixed point and at most countably many classes. Constants attain one and the identity attains countably many. Can a finite set have two or more classes?

| Result | Mathematics | Lean |
| --- | --- | --- |
| Existence, countability and examples | [Endpoint proof](research/claims/C001.md) | [endpoints](formal/FrontierResearch.lean) |
| First argument at the head | [Scope and proof](research/claims/C002.md) | [firstArgument](formal/FrontierResearch/Head.lean) |
| Later head, one fixed simple type | [Equivalence](research/claims/C003.md) | [fixedIso and dichotomyIff](formal/FrontierResearch/Factor.lean) |

## Check the proof

Use Lean 4.33.1 with Lake and leanchecker, plus Python 3.12. No external Lean packages are needed.

```sh
python3 scripts/check_formal.py
```

[Reproduction guide](formal/README.md) · [Equivalence source](paper/factor.tex) · [Separation source](paper/head.tex) · [Exact problem](research/problem.md) · [Sources](sources/README.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md)

Build the papers with `tectonic -o output/pdf paper/factor.tex` and `tectonic -o output/pdf paper/head.tex`.
