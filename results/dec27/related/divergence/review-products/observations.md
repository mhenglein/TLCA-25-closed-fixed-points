# Recorded observations

Historical outputs for related/divergence/review-products. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## ParentProducts.log

````text
'FrontierResearch.ListGuard.remove' depends on axioms: [propext, Quot.sound]
'FrontierResearch.ListGuard.result' depends on axioms: [propext, Quot.sound]
'FrontierResearch.ListGuard.different' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Boundary.log

````text
payload-only read at arity two, zero head on passive projection
28 two-way tests, short selects a and long selects b
2044 one-pass substitutions through shell depth eight, all enter literal loops
````

<a id="out-3"></a>
## DelayTest.log

````text
'FrontierResearch.ProductAudit.extract' depends on axioms: [propext, Quot.sound]
````

<a id="out-4"></a>
## Hostile.log

````text
short 0 long 1 hostile False beta 8 demand arities [3]
short 0 long 1 hostile True beta 14 demand arities [2, 3, 4, 2]
short 0 long 3 hostile False beta 8 demand arities [3]
short 0 long 3 hostile True beta 14 demand arities [2, 3, 4, 2]
short 1 long 2 hostile False beta 11 demand arities [3]
short 1 long 2 hostile True beta 19 demand arities [2, 5, 3, 4, 2]
short 2 long 5 hostile False beta 14 demand arities [3]
short 2 long 5 hostile True beta 24 demand arities [2, 6, 5, 3, 4, 2]
short 5 long 6 hostile False beta 23 demand arities [3]
short 5 long 6 hostile True beta 39 demand arities [2, 9, 8, 7, 6, 5, 3, 4, 2]
````
