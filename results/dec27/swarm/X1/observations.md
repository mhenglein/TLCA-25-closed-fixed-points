# Recorded observations

Historical outputs for swarm/X1. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## first-lean.log

````text
<stdin>:14:21: error(lean.unknownIdentifier): Unknown identifier `renInj`
<stdin>:15:21: error(lean.unknownIdentifier): Unknown identifier `renInj`
'X1.test' depends on axioms: [propext, sorryAx, Quot.sound]
'X1.apartTags' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## lean.log

````text
'X1.test' depends on axioms: [propext, Quot.sound]
'X1.apartTags' depends on axioms: [propext, Classical.choice, Quot.sound]
````
