# Recorded observations

Historical outputs for hourly/20261226-2316/phase. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Join.log

````text
'Phase.size' depends on axioms: [propext, Quot.sound]
'Phase.branch' depends on axioms: [propext, Quot.sound]
'Phase.exclude' depends on axioms: [propext, Quot.sound]
'Phase.budget' depends on axioms: [propext, Quot.sound]
'Phase.fits' depends on axioms: [propext, Quot.sound]
'Phase.peel' does not depend on any axioms
'Phase.charge' depends on axioms: [propext, Quot.sound]
'Phase.noSwitch' depends on axioms: [propext, Quot.sound]
'Phase.graphToWord' depends on axioms: [propext]
'Phase.prefixClosed' depends on axioms: [propext, Quot.sound]
'Phase.outer' does not depend on any axioms
'Phase.depth' does not depend on any axioms
'Phase.inherited' does not depend on any axioms
'Phase.graphExcludes' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Phase.log

````text
'Phase.size' depends on axioms: [propext, Quot.sound]
'Phase.branch' depends on axioms: [propext, Quot.sound]
'Phase.exclude' depends on axioms: [propext, Quot.sound]
'Phase.budget' depends on axioms: [propext, Quot.sound]
'Phase.fits' depends on axioms: [propext, Quot.sound]
'Phase.peel' does not depend on any axioms
'Phase.charge' depends on axioms: [propext, Quot.sound]
'Phase.noSwitch' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## arithmetic-attempt.log

````text
<stdin>:85:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  c ≥ 0
  11*c + d ≥ 0
  b ≥ 0
  8*b - 361*c - 16*d ≥ 2036
  16*b - 9*c - 16*e ≤ 108
  a ≥ 11
where
 a := ↑n
 b := ↑2 ^ (11 + k)
 c := ↑k
 d := ↑k * ↑k
 e := ↑(11 + k).succ * ↑(11 + k).succ
<stdin>:84:41: error: This simp argument is unused:
  Nat.mul_one

Hint: Omit it from the simp argument list.
  [apply] simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:84:54: error: This simp argument is unused:
  Nat.one_mul

Hint: Omit it from the simp argument list.
  [apply] simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'Phase.budget' depends on axioms: [propext, sorryAx]
'Phase.fits' depends on axioms: [propext, sorryAx, Quot.sound]
'Phase.peel' does not depend on any axioms
'Phase.charge' depends on axioms: [propext, Quot.sound]
'Phase.noSwitch' depends on axioms: [propext, Quot.sound]
````

<a id="out-4"></a>
## controls-v1.log

````text
relay 1 rounds 8 nodes 7163 max_mass 39 depth 5
   ARRRRRAA edges 57524 max_match 4 ('CERT', 0)
   ARRARRAA edges 57528 max_match 4 ('CERT', 0)
   ARRRRRAAARRARRAA edges 115052 max_match 4 ('CERT', 0)
relay 2 rounds 12 nodes 7211 max_mass 209 depth 8
   ARRRRRAA edges 58186 max_match 6 ('CERT', 0)
   ARRARRAA edges 58184 max_match 7 ('CERT', 0)
   ARRRRRAAARRARRAA edges 116370 max_match 7 ('CERT', 0)
relay 3 rounds 16 nodes 7307 max_mass 1059 depth 11
   ARRRRRAA edges 59408 max_match 8 ('CERT', 0)
   ARRARRAA edges 59392 max_match 9 ('CERT', 1)
   ARRRRRAAARRARRAA edges 118800 max_match 9 ('CERT', 1)
relay 4 rounds 20 nodes 7499 max_mass 5309 depth 14
   ARRRRRAA edges 61750 max_match 10 ('CERT', 3)
````

<a id="out-5"></a>
## controls.log

````text
relay 1 rounds 8 nodes 7163 max_mass 39 depth 5
   ARRRRRAA edges 57524 max_match 4 ('CERT', 0)
   ARRARRAA edges 57528 max_match 4 ('CERT', 0)
   ARRRRRAAARRARRAA edges 115052 max_match 4 ('CERT', 0)
relay 2 rounds 12 nodes 7211 max_mass 209 depth 8
   ARRRRRAA edges 58186 max_match 6 ('CERT', 0)
   ARRARRAA edges 58184 max_match 7 ('CERT', 0)
   ARRRRRAAARRARRAA edges 116370 max_match 7 ('CERT', 0)
relay 3 rounds 16 nodes 7307 max_mass 1059 depth 11
   ARRRRRAA edges 59408 max_match 8 ('CERT', 0)
   ARRARRAA edges 59392 max_match 9 ('CERT', 1)
   ARRRRRAAARRARRAA edges 118800 max_match 9 ('CERT', 1)
relay 4 rounds 20 nodes 7499 max_mass 5309 depth 14
   ARRRRRAA edges 61750 max_match 10 ('CERT', 3)
   ARRARRAA edges 61704 max_match 12 ('UNKNOWN', (3, 8))
   ARRRRRAAARRARRAA edges 123454 max_match 12 ('UNKNOWN', (5, 8))
synthetic ARRRRRAA [('CERT', 0), ('CERT', 0)]
synthetic ARRRRRAAARRRRRAA [('UNKNOWN', (1, 8)), ('CERT', 0)]
synthetic RRRRRRRRRRRRRRRRRRRRR [('CERT', 0), ('CERT', 0)]
synthetic AAAAAAAAAAAAAAAAAAAAA [('CERT', 0), ('CERT', 0)]
````

<a id="out-6"></a>
## demand.log

````text
0 blocks 1 required, 1 seen for origin 1 max length 0
1 blocks 2 required, 4 seen for origin 1 max length 8
2 blocks 4 required, 29 seen for origin 1 max length 16
3 blocks 8 required, 192 seen for origin 1 max length 24
4 blocks 16 required, 1258 seen for origin 1 max length 32
````

<a id="out-7"></a>
## induction-attempt.log

````text
<stdin>:77:24: error(lean.unknownIdentifier): Unknown constant `Nat.le_induction`
'Phase.budget' depends on axioms: [sorryAx]
'Phase.fits' depends on axioms: [propext, sorryAx, Quot.sound]
'Phase.peel' does not depend on any axioms
'Phase.charge' depends on axioms: [propext, Quot.sound]
'Phase.noSwitch' depends on axioms: [propext, Quot.sound]
````

<a id="out-8"></a>
## layer-attempt.log

````text
'Phase.size' depends on axioms: [propext, Quot.sound]
'Phase.branch' depends on axioms: [propext, Quot.sound]
'Phase.exclude' depends on axioms: [propext, Quot.sound]
'Phase.budget' depends on axioms: [propext, Quot.sound]
'Phase.fits' depends on axioms: [propext, Quot.sound]
'Phase.peel' does not depend on any axioms
'Phase.charge' depends on axioms: [propext, Quot.sound]
'Phase.noSwitch' depends on axioms: [propext, Quot.sound]
'Phase.graphToWord' depends on axioms: [propext]
'Phase.prefixClosed' depends on axioms: [propext, Quot.sound]
<stdin>:217:3: error: unexpected token 'prefix'; expected '_' or identifier
<stdin>:217:2: error: Missing alternative name: Expected `prefix`
<stdin>:214:2: error: Alternative `prefix` has not been provided
<stdin>:217:10: error: unexpected token '_'; expected ':'
<stdin>:226:3: error: unexpected token 'prefix'; expected '_' or identifier
<stdin>:226:2: error: Missing alternative name: Expected `prefix`
<stdin>:223:2: error: Alternative `prefix` has not been provided
<stdin>:226:10: error: unexpected token '_'; expected ':'
'Phase.outer' depends on axioms: [sorryAx]
'Phase.depth' depends on axioms: [sorryAx]
````

<a id="out-9"></a>
## lint.log

````text
<stdin>:84:54: error: This simp argument is unused:
  Nat.one_mul

Hint: Omit it from the simp argument list.
  [apply] simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at *

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'Phase.budget' depends on axioms: [propext, Quot.sound]
'Phase.fits' depends on axioms: [propext, Quot.sound]
'Phase.peel' does not depend on any axioms
'Phase.charge' depends on axioms: [propext, Quot.sound]
'Phase.noSwitch' depends on axioms: [propext, Quot.sound]
````

<a id="out-10"></a>
## pending.log

````text
A 1 2 9
A 2 4 17
A 3 8 25
A 4 16 33
R 1 2 9
R 2 4 17
R 3 8 25
R 4 16 33
ARR 1 2 11
ARR 2 4 19
ARR 3 8 27
ARR 4 16 35
````
