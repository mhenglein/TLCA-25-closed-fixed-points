# Recorded observations

Historical outputs for coordinator/target-price. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Cut.lean.log

````text
'PaidMarker.Last.forbid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.finish' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.varEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.lambdaEnd' depends on axioms: [propext, Quot.sound]
'PaidMarker.Last.replay' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.computed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidMarker.Last.stored' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## clip.log

````text
32 genuine clips ending at P, 32 missing outer supplies rejected
````

<a id="out-3"></a>
## controls.log

````text
32 lengths, all literal last-whole endpoints agree
63 finite five/three exteriors, arbitrary marker depth is proved separately
````
