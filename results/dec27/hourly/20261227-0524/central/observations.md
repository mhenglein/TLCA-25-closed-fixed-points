# Recorded observations

Historical outputs for hourly/20261227-0524/central. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Tail-recheck.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## arity.log

````text
Nine selections. Next binder emissions ['A', 'A', 'R', 'R', 'RA', 'R', 'R', 'A'] last old P location 000001001101
Later-round false inference rejected. Selected inner work accepted.
Four extra disjoint mixed alternatives [[('ARRAAARRR', 2), ('RRRAAARRA', 2)], [('RRAAARRAR', 3), ('RRAAARRRR', 0)], [('RAAARRARR', 4), ('RAAARRRRR', 1)], [('AAARRARRA', 5), ('AAARRRRRA', 2)]]
Periodic offsets 28688 lengths 1..8, arity/window pairs [('AAARRARRA', 2), ('AAARRARRA', 5), ('AAARRRRRA', 2), ('AAARRRRRA', 5), ('AARRARRAA', 0), ('AARRRRRAA', 0), ('ARRAAARRA', 2), ('ARRAAARRR', 2), ('ARRARRAAA', 0), ('ARRRRRAAA', 0), ('RAAARRARR', 1), ('RAAARRARR', 4), ('RAAARRRRR', 1), ('RAAARRRRR', 4), ('RARRAAARR', 1), ('RRAAARRAR', 0), ('RRAAARRAR', 3), ('RRAAARRRR', 0), ('RRAAARRRR', 3), ('RRARRAAAR', 0), ('RRRAAARRA', 2), ('RRRAAARRR', 2), ('RRRRAAARR', 1), ('RRRRRAAAR', 0)]
````

<a id="out-3"></a>
## certified-cut.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
'Supply.exposed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible8' depends on axioms: [propext, Quot.sound]
'Nine.frequency8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.compulsory' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-4"></a>
## certified-expanded.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
'Supply.exposed' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-5"></a>
## certified.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
````

<a id="out-6"></a>
## controls.log

````text
P I has 1 legal redex, 0 free. Two positive controls.
tail and split 1801960 straddles 422454 pairs on both sides 493200
ordered code block checks 325 synthetic headers only
````

<a id="out-7"></a>
## cut-validation.log

````text
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
'Supply.exposed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible8' depends on axioms: [propext, Quot.sound]
'Nine.frequency8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.compulsory' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
c9bbca99bc29fa6b46a2c95485b288eea46e401be7bd5609c7bec2695de39699  stdin.lean
Lean input/log and all Python outputs match
````

<a id="out-8"></a>
## expanded-validation.log

````text
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
'Supply.exposed' depends on axioms: [propext, Classical.choice, Quot.sound]
76f09952edfcddea76cb8ffbb9f82c26271f2421749a8117def6d0316c4fccda  stdin.lean
Lean input/log and all Python outputs match
````

<a id="out-9"></a>
## final-validation.log

````text
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
499743471dcdd385faf70fd40e9dbda7e94db98c97c537e4414c8d9b2c619d21  stdin.lean
Lean input/log and all Python outputs match
````

<a id="out-10"></a>
## first-Arity.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:1994:32: error: Application type mismatch: The argument
  Eq.symm e.left
has type
  true = k
but is expected to have type
  k = true
in the application
  top (Eq.symm e.left)
<stdin>:2047:51: error: Application type mismatch: The argument
  fun x => True
has type
  ?m.94 → Prop
but is expected to have type
  Word
in the application
  Red.beta fun x => True
'Supply.traceAll' depends on axioms: [propext, sorryAx, Quot.sound]
'Supply.required' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
````

<a id="out-11"></a>
## first-Firing.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:1890:3: error: unknown tactic
<stdin>:1889:67: error: unsolved goals
z : Nat
s x y : Tree
r : Star (fun x => True) x y
h : Tracked z s x
init : All (Flat z) x
found : ¬All (Flat z) y
⊢ ∃ src b, FrontierResearch.Red (DirectMeaning.read src s) b.lam
'Reset.nestedNeedsLambda' depends on axioms: [sorryAx]
````

<a id="out-12"></a>
## first-LiveBinder.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
<stdin>:1771:49: error: Application type mismatch: The argument
  arg
has type
  d ≤ j → Miss (j - d) x
but is expected to have type
  0 + d ≤ j → Miss (j - d) x
in the application
  missLift x d 0 j (fun a => Classical.byContradiction fun a_1 => missSub._proof_1_5 i d j a) arg
'Reset.vacuous' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-13"></a>
## first-Meaning.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
<stdin>:2192:8: error: Invalid rewrite argument: Expected an equality or iff proof or definition name, but `DirectMeaning.read ?env
  ?a✝` is a value of type
  T ?m.24
<stdin>:2195:8: error: Ambiguous term
  read
Possible interpretations:
  DirectMeaning.read : (Nat → T ?m.32) → Tree → T ?m.32

  MonadReader.read : ?m.33 ?m.32
<stdin>:2200:8: error: Ambiguous term
  read
Possible interpretations:
  DirectMeaning.read : (Nat → T ?m.41) → Tree → T ?m.41

  MonadReader.read : ?m.42 ?m.41
'Supply.exposed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-14"></a>
## first-SameRound.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:1700:46: error: Application type mismatch: The argument
  h
has type
  noA z (root a)
but is expected to have type
  Via (root b✝) [true] z
in the application
  ih h
<stdin>:1701:49: error: Application type mismatch: The argument
  h
has type
  noA z (root a)
but is expected to have type
  Via (root b✝) [true] z
in the application
  ih h
<stdin>:1702:54: error: Application type mismatch: The argument
  h
has type
  noA z (root a)
but is expected to have type
  Via (root b✝) [true] z
in the application
  ih h
'Reset.identitySupply' depends on axioms: [sorryAx]
'Reset.appMoved' does not depend on any axioms
````

<a id="out-15"></a>
## first-arity-check.log

````text
Nine selections. Next binder emissions ['A', 'A', 'R', 'R', 'RA', 'R', 'R', 'A'] last old P location 000001001101
Later-round false inference rejected. Selected inner work accepted.
Traceback (most recent call last):
  File "hourly/20261227-0524/central/arity.py", line 71, in <module>
    if __name__=='__main__':test9();phases()
                                    ^^^^^^^^
  File "hourly/20261227-0524/central/arity.py", line 69, in phases
    assert len(pure)==16 and seen-pure=={('RRRAAARRA',2),('ARRAAARRR',2)}
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
AssertionError
````

<a id="out-16"></a>
## first-direct.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
<stdin>:1448:44: error: Function expected at
  ih
but this term has type
  Trace source b✝

Note: Expected a function because this term is being applied to the argument
  a
<stdin>:1449:48: error: Function expected at
  ih
but this term has type
  Trace source b✝

Note: Expected a function because this term is being applied to the argument
  a
<stdin>:1450:48: error: Function expected at
  ih
but this term has type
  Trace source b✝

Note: Expected a function because this term is being applied to the argument
  a
<stdin>:1451:40: error: Function expected at
  ih
but this term has type
  Trace source b✝

Note: Expected a function because this term is being applied to the argument
  a
'Reset.directSource' depends on axioms: [propext, sorryAx]
````

<a id="out-17"></a>
## first-sound.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
<stdin>:1548:27: error: Application type mismatch: The argument
  push env
has type
  Nat → T (Option A)
but is expected to have type
  Nat → T A
in the application
  read (push env)
<stdin>:1555:32: error: declaration uses `sorry`
<stdin>:1555:32: error: declaration uses `sorry`
<stdin>:1551:8: error: declaration uses `sorry`
<stdin>:1568:32: error: declaration uses `sorry`
<stdin>:1568:32: error: declaration uses `sorry`
<stdin>:1564:8: error: declaration uses `sorry`
<stdin>:1583:43: error: declaration uses `sorry`
<stdin>:1583:43: error: declaration uses `sorry`
<stdin>:1579:8: error: declaration uses `sorry`
<stdin>:1606:25: error: declaration uses `sorry`
<stdin>:1606:25: error: declaration uses `sorry`
<stdin>:1602:8: error: declaration uses `sorry`
<stdin>:1634:35: error: declaration uses `sorry`
<stdin>:1634:35: error: declaration uses `sorry`
<stdin>:1630:8: error: declaration uses `sorry`
<stdin>:1654:43: error: Function expected at
  ih
but this term has type
  ∃ src, Red (read src x) (read env b✝)

Note: Expected a function because this term is being applied to the argument
  _
<stdin>:1655:44: error: Function expected at
  ih
but this term has type
  ∃ src, Red (read src x) (read env b✝)

Note: Expected a function because this term is being applied to the argument
  _
<stdin>:1656:44: error: Function expected at
  ih
but this term has type
  ∃ src, Red (read src x) (read env b✝)

Note: Expected a function because this term is being applied to the argument
  _
<stdin>:1658:24: error: Function expected at
  ih
but this term has type
  ∃ src, Red (read src x) (read env b✝)

Note: Expected a function because this term is being applied to the argument
  env
<stdin>:1658:11: error: Tactic `rcases` failed: `x✝ : ?m.60` is not an inductive datatype
'DirectMeaning.interpret' depends on axioms: [sorryAx]
'DirectMeaning.directInstance' depends on axioms: [propext, sorryAx]
````

<a id="out-18"></a>
## firstTail.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:1273:5: error: Variable name `first` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _first

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-19"></a>
## fourth-sound.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
<stdin>:1595:26: error: No goals to be solved
'DirectMeaning.interpret' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-20"></a>
## pre-Windows.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-21"></a>
## pre-allowance.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
````

<a id="out-22"></a>
## pre-arity.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-23"></a>
## pre-firing.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-24"></a>
## pre-sound.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
````

<a id="out-25"></a>
## second-sound.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
<stdin>:1593:8: error: Tactic `rfl` failed: The left-hand side
  push env (i + 1)
is not definitionally equal to the right-hand side
  push (skip env n d) (i + 1)

case lam.e_env.succ.isTrue
n : Nat
w✝ : Reset.Word
body✝ : Reset.Tree
ih : ∀ {A : Type} (env : Nat → T A) (d : Nat), read env (Reset.lift n d body✝) = read (skip env n d) body✝
A : Type
env : Nat → T A
d i : Nat
h✝ : i < d
⊢ push env (i + 1) = push (skip env n d) (i + 1)
<stdin>:1594:26: error: Tactic `rfl` failed: The left-hand side
  push env (i + n).succ
is not definitionally equal to the right-hand side
  push (skip env n d) (i + 1)

case lam.e_env.succ.isFalse
n : Nat
w✝ : Reset.Word
body✝ : Reset.Tree
ih : ∀ {A : Type} (env : Nat → T A) (d : Nat), read env (Reset.lift n d body✝) = read (skip env n d) body✝
A : Type
env : Nat → T A
d i : Nat
h✝ : ¬i < d
⊢ push env (i + n).succ = push (skip env n d) (i + 1)
<stdin>:1621:8: error: No goals to be solved
<stdin>:1625:10: error: Tactic `rfl` failed: The left-hand side
  T.var none
is not definitionally equal to the right-hand side
  ren some (env (if i < d then i else i - 1))

case h_1
x : Reset.Tree
b w✝ : Reset.Word
body✝ : Reset.Tree
ih : ∀ {A : Type} (env : Nat → T A) (d : Nat), read env (Reset.sub x b d body✝) = read (splice env d x) body✝
A : Type
env : Nat → T A
d i : Nat
h : ¬i = d
x✝ : Nat
heq✝ : (if i < d then i + 1 else i + 1 - 1) = 0
⊢ T.var none = ren some (env (if i < d then i else i - 1))
<stdin>:1627:49: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≥ 1
  a ≥ 0
where
 a := ↑l✝
 c := ↑d
<stdin>:1628:10: error: Tactic `rfl` failed: The left-hand side
  ren some (env l✝)
is not definitionally equal to the right-hand side
  ren some (env (if j + 1 < d then j + 1 else j + 1 - 1))

case h_2
x : Reset.Tree
b w✝ : Reset.Word
body✝ : Reset.Tree
ih : ∀ {A : Type} (env : Nat → T A) (d : Nat), read env (Reset.sub x b d body✝) = read (splice env d x) body✝
A : Type
env : Nat → T A
d x✝ l✝ j : Nat
h : ¬j + 1 = d
h' : (if j + 1 < d then j + 1 + 1 else j + 1 + 1 - 1) = l✝.succ
⊢ ren some (env l✝) = ren some (env (if j + 1 < d then j + 1 else j + 1 - 1))
'DirectMeaning.interpret' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-26"></a>
## stdin.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
'DirectMeaning.interpret' depends on axioms: [propext, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.identitySupply' does not depend on any axioms
'Reset.appMoved' does not depend on any axioms
'Reset.vacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.activeSupply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nestedNeedsLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.traceAll' depends on axioms: [propext, Quot.sound]
'Supply.required' depends on axioms: [propext, Classical.choice, Quot.sound]
'Supply.windowRoom' depends on axioms: [propext, Quot.sound]
'Supply.freshAll' depends on axioms: [propext]
'RepeatExit.spineAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Needs.twenty' depends on axioms: [propext, Quot.sound]
'Supply.exposed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible8' depends on axioms: [propext, Quot.sound]
'Nine.frequency8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.compulsory' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-27"></a>
## tagged.log

````text
Y blocks 0 J duplicates, full endpoint and operator words PASS; tagged roots 4, U direct 2, sibling rejected 2
Y blocks 1 J duplicates, full endpoint and operator words PASS; tagged roots 4, U direct 2, sibling rejected 2
Y blocks 2 J duplicates, full endpoint and operator words PASS; tagged roots 4, U direct 2, sibling rejected 2
````

<a id="out-28"></a>
## third-sound.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
'Origin.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Origin.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Transfer.transfer' depends on axioms: [propext, Quot.sound]
'Transfer.hostBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.oneRoute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Branch.transferCount' depends on axioms: [propext, Quot.sound]
'Branch.localCost' depends on axioms: [propext, Quot.sound]
'Branch.chain' depends on axioms: [propext, Quot.sound]
'Branch.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Vertical.telescoping' depends on axioms: [propext, Quot.sound]
'Vertical.noBound' depends on axioms: [propext, Quot.sound]
'Vertical.room' depends on axioms: [propext, Quot.sound]
'Nine.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Nine.frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.factor' depends on axioms: [propext]
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
'Reset.supportStar' does not depend on any axioms
'Reset.valid' does not depend on any axioms
'Reset.actualStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.depthAllowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PaidTail.descend' depends on axioms: [propext, Quot.sound]
'PaidTail.counted' depends on axioms: [propext, Quot.sound]
'PaidTail.repeated' depends on axioms: [propext, Quot.sound]
'PaidTail.oneSplit' depends on axioms: [propext, Quot.sound]
'PaidTail.fit' depends on axioms: [propext, Quot.sound]
'PaidTail.capNine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.nonfree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.markedOrigin' depends on axioms: [propext]
'PaidTail.separated' depends on axioms: [propext, Quot.sound]
'PaidTail.preload' depends on axioms: [propext, Quot.sound]
'PaidTail.earlier' depends on axioms: [propext, Quot.sound]
'PaidTail.later' depends on axioms: [propext, Quot.sound]
'Reset.directSource' depends on axioms: [propext]
'Reset.lambdaKept' does not depend on any axioms
<stdin>:1593:8: error: Tactic `rfl` failed: The left-hand side
  T.var none
is not definitionally equal to the right-hand side
  ren some (env (if i < d then i else i + n))

case h_1
n : Nat
w✝ : Reset.Word
body✝ : Reset.Tree
ih : ∀ {A : Type} (env : Nat → T A) (d : Nat), read env (Reset.lift n d body✝) = read (skip env n d) body✝
A : Type
env : Nat → T A
d i x✝ : Nat
heq✝ : (if i < d then i + 1 else i + 1 + n) = 0
⊢ T.var none = ren some (env (if i < d then i else i + n))
<stdin>:1594:12: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  Nat.succ ?n + ?m
in the target expression
  ren some (env l✝) = ren some (env (if i < d then i else i + n))

case h_2
n : Nat
w✝ : Reset.Word
body✝ : Reset.Tree
ih : ∀ {A : Type} (env : Nat → T A) (d : Nat), read env (Reset.lift n d body✝) = read (skip env n d) body✝
A : Type
env : Nat → T A
d i x✝ l✝ : Nat
heq✝ : (if i < d then i + 1 else i + 1 + n) = l✝.succ
⊢ ren some (env l✝) = ren some (env (if i < d then i else i + n))
<stdin>:1623:31: error: This simp argument is unused:
  push

Hint: Omit it from the simp argument list.
  [apply] simp only [c, if_true]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1625:54: error: This simp argument is unused:
  push

Hint: Omit it from the simp argument list.
  [apply] simp only [c, if_false, Nat.add_sub_cancel]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'DirectMeaning.interpret' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'DirectMeaning.directInstance' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-29"></a>
## version.log

````text
2d6fe3160a8816a06a16f183d0a870122a509a89
2d6fe3160a8816a06a16f183d0a870122a509a89
8f4d48b91f4da5365a2565f2001fdf5f5ab30ab7
Python 3.12.5
Lean (version 4.33.1, arm64-apple-darwin24.6.0, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
a77a58aabd23240c46b5fd21b8e5623cf2569e659958fdc7a14211c36368291f  experiments/resolution/padded_minimum.py
e960aecd3e8a470d93540e165fd72a734681ea1028d59122d812647dcdbd71e1  experiments/resolution/payments.py
0864138174a7c479f716323ef2435d75529ece6334324e6a4dc8bedd830d6b32  experiments/resolution/heights.py
9ac905ab4da5df572c4a480262a5e92109e8bf88f9695736a008bd387a15d281  experiments/resolution/walk_words.py
5dd6f4bbe4ba102aae63e49152a19d4776608077fe38c7b25740e4dc4d9bf886  notes/resolution/heights.md
cbd6388fc1398c3cf3ba5d1ee2867dc064ff227270d8e57bb450217d084f9e33  notes/resolution/padded-minimum.md
2fcb964b427fbabac48e33e365dac4a2ac2d7f7e4e748d1f5c17468695055f84  notes/resolution/retained-key.md
6cf6c770872bc9bb2c26a50e4c98dc6cb329b2088f9c045bab0328f99719ec84  notes/resolution/ordered-histories.md
7c1fb9bb27714d08e006796d345c8acbd4b51fa22e254ca4fd729401ad86043c  TLCA-25-swarm-live/LB/candidate-v2.md
b86066c847e2b6b2c89378a18b33eda2551b98c910f06123a0f696f87312aed8  TLCA-25-swarm-live/B2/report.md
bc3b2da701a0b325271dc77719ee63bf45b3ce8eaaa0e3d8dafa33a77f7a1c0a  TLCA-25-swarm-live/C0/lineage/report.md
0b8af34af0d6f628b9e536da68be2e3b214df8a08f2389e8649a0f950058ae52  TLCA-25-swarm-live/lean-slot.py
7d63012e2af664453b7c273d5cb107978dac7f3d42101c4457c8aa07896b4f19  TLCA-25-swarm-live-direct/schedule/report.md
1ba45509cd29f0adf6b9cdf212175693350dccf26fad29a1cbcf97cb1a3b883e  TLCA-25-hourly/20261227-0017/joint/report.md
3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c  formal/FrontierResearch.lean
eae48f7f7fec05ecd980c58c3d57f12dffdefbb8e4b3e17bd293943a984320cf  formal/.lake/build/lib/lean/FrontierResearch.olean
5d70189ff6a7003902dd9f64812d2a4eeca329fcedf55e923ebe3c73c708c0fa  ../../20261227-0423/central/stdin.lean
54b2bccb84bf623e3bde4e36409cbbd85f46e56dafc5999554ec3f3e907ac0fb  ../../20261227-0423/delay/variant3.py
ff5895111adb79231a7291c134b2d2607a3231fe333f959b0817efd74b0a37ba  ../../20261227-0324/central/deposit.py
````
