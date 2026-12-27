# Recorded observations

Historical outputs for coordinator/two-audit. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## lean.log

````text
TwoAudit.freshApp {A : Type} (m : T A) (v : T (Option A)) (h : Red ((ren some m).app (var none)) v) :
  Red m v.lam ∨ ∃ n, Red m n ∧ v = (ren some n).app (var none)
'TwoAudit.freshApp' depends on axioms: [propext, Quot.sound]
````
