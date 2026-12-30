# Recorded observations

Historical outputs for coordinator/printed-half. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Factor.lean.log

````text
'PaidMarker.Restricted.factor' depends on axioms: [propext, Quot.sound]
'PaidMarker.Restricted.Inner.arg' does not depend on any axioms
'PaidMarker.Restricted.Inner.binder' does not depend on any axioms
````

<a id="out-2"></a>
## Locks.lean.log

````text
'PaidMarker.paid' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.avoid' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.count' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.price' depends on axioms: [propext, Quot.sound]
'PaidMarker.Row.attain' does not depend on any axioms
````

<a id="out-3"></a>
## cases.log

````text
B tag 2 pending 4 ready 1 specialization 14
B tag 4 pending 4 ready 1 specialization 14
B unreduced 8 ready 2
pair tag 2 pending 4 ready 1 specialization 27
pair tag 4 pending 4 ready 1 specialization 27
pair unreduced 8 ready 2
opened tag 2 pending 4 ready 1 specialization 5
opened tag 4 pending 4 ready 1 specialization 5
opened unreduced 8 ready 2
All finite-control specializations and literal recoveries passed.
````
