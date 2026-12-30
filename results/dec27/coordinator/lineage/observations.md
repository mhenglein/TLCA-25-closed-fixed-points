# Recorded observations

Historical outputs for coordinator/lineage. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## control-1.log

````text
<stdin>:19:24: error(lean.unknownIdentifier): Unknown identifier `pow_add`
<stdin>:29:54: error(lean.unknownIdentifier): Unknown identifier `pow_add`
<stdin>:34:21: error(lean.unknownIdentifier): Unknown identifier `pow_succ`
<stdin>:41:8: error(lean.unknownIdentifier): Unknown identifier `pow_succ`
<stdin>:45:8: error(lean.unknownIdentifier): Unknown identifier `pow_add`
<stdin>:38:23: error: unsolved goals
xs : List Nat
a p q n i m j : Nat
len : 5 * xs.sum + 5 * a + p + q + 5 ≤ n
idx : 2 ^ n ≤ i + 1
width : m ≤ product xs ^ 2 * a
cost : j ≤ (m + 1) * (2 * p + q) + 1
endp : a ≤ 2 ^ (5 * a)
bill : 2 * p + q ≤ 2 ^ (p + q + 1)
pay : m * (2 * p + q) ≤ 2 ^ (5 * xs.sum) * 2 ^ (5 * a) * 2 ^ (p + q + 1)
⊢ ¬j > i + 2 * p + q + 1
'FrontierResearch.Lineage.copies' does not depend on any axioms
'FrontierResearch.Lineage.gate' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-2"></a>
## control.log

````text
'FrontierResearch.Lineage.copies' does not depend on any axioms
'FrontierResearch.Lineage.gate' depends on axioms: [propext, Classical.choice, Quot.sound]
````
