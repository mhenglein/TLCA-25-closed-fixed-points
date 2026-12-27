# Recorded observations

Historical outputs for direct/schedule. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## attempt1.log

````text
<stdin>:36:38: error: Function expected at
  Nat.lt_two_pow_self
but this term has type
  ?m.118 < 2 ^ ?m.118

Note: Expected a function because this term is being applied to the argument
  a
<stdin>:39:12: error: Function expected at
  Nat.lt_two_pow_self
but this term has type
  ?m.161 < 2 ^ ?m.161

Note: Expected a function because this term is being applied to the argument
  (p + q)
'D26.paid' depends on axioms: [sorryAx]
'D26.switchLower' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## charge.log

````text
'D26.paid' depends on axioms: [propext, Classical.choice, Quot.sound]
'D26.switchLower' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-3"></a>
## controls.log

````text
Exhaustive binary application counts with chosen endpoint and right budgets 131056
p,q,last,first 0 0 0 0 bits r,H None
p,q,last,first 9 0 0 0 bits r,H (50, 37)
p,q,last,first 9 50000 1 1 bits r,H (200060, 150046)
p,q,last,first 50000 0 0 1 bits r,H (200004, 150014)
p,q,last,first 9 0 50000 1 bits r,H (250055, 200057)
p,q,last,first 10 1 0 50000 bits r,H (250057, 78)
````

<a id="out-4"></a>
## opening.log

````text
'D26.exactPrice' depends on axioms: [propext, Classical.choice, Quot.sound]
'D26.growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'D26.lineage' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-5"></a>
## selector.log

````text
7 False [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
7 True [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
8 False [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
8 True [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
9 False [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
9 True [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
10 False [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
10 True [(1, 5, 69), (5, 5, 73), (29, 5, 97)]
````
