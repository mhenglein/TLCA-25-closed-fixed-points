# Recorded observations

Historical outputs for coordinator/actual-charge. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Fields.lean.log

````text
'Actual.ListData.protectedCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Actual.ListData.finiteLoss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Actual.ListData.everySpelling' depends on axioms: [propext, Classical.choice, Quot.sound]
'Actual.ListData.reflect' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Shield.lean.log

````text
'Shield.exactJoin' depends on axioms: [propext, Quot.sound]
'Shield.collapsed' depends on axioms: [propext, Quot.sound]
'Shield.sequential' depends on axioms: [propext, Quot.sound]
'Shield.operand' does not depend on any axioms
````

<a id="out-3"></a>
## check.log

````text
Sun Dec 27 07:36:01 UTC 2026
2d6fe3160a8816a06a16f183d0a870122a509a89
2d6fe3160a8816a06a16f183d0a870122a509a89
8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7
Python 3.12.5
closed terms 2..9 2622 selections 4519 at least two 170
deepest nested simultaneous test 22
handler controls 18 normal operands with two initial binders, S would pass a broad two-lambda test
96 guarded front controls with repeated S and three early-work variants
````
