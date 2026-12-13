# TLCA 25 · Closed fixed points

[Three-page paper](output/pdf/head.pdf) · [Lean proof](formal/FrontierResearch/Head.lean) · [Original problem](https://tlca.di.unito.it/opltlca/problem25.pdf) · [Status](STATE.md)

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

## Check the proof

Use Lean 4.33.1 with Lake and leanchecker, plus Python 3.12. No external Lean packages are needed.

```sh
python3 scripts/check_formal.py
```

[Reproduction guide](formal/README.md) · [Paper source](paper/head.tex) · [Exact problem](research/problem.md) · [Sources](sources/README.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md)

Build the PDF with `tectonic -o output/pdf paper/head.tex`.
