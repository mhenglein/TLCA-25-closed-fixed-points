# TLCA 25 · Closed fixed points

How many different closed terms X can solve F X =β X for a given closed F?

The identity fixes every closed term. A constant function fixes just its value. **Can a combinator have exactly two fixed points?** This project counts β-equivalence classes. The unrestricted classification remains open here.

[Original question](https://tlca.di.unito.it/opltlca/problem25.pdf) · [Exact statement](research/problem.md) · [Sources](sources/README.md) · [Progress](STATE.md) · [Plan](research/PLAN.md) · [Index](research/INDEX.md)

[Lean proof](formal/FrontierResearch.lean) · [How to verify](formal/README.md) · [Endpoint argument](research/claims/C001.md)

Every closed F has a fixed point. The set of β-classes is at most countable. The proof covers both examples, including pairwise inequivalence. With Lean 4.33.1 and Python 3.12, run

```sh
python3 scripts/check_formal.py
```
