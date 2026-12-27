# Recorded observations

Historical outputs for coordinator/numeric. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Lean-Exact.log

````text
'ExactCost.Yp' does not depend on any axioms
'ExactCost.pdiff' depends on axioms: [propext, Quot.sound]
'ExactCost.finalBill' depends on axioms: [propext, Quot.sound]
'ExactCost.realCharge' does not depend on any axioms
'ExactCost.zeroBill' depends on axioms: [propext, Quot.sound]
'ExactCost.positiveBill' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Python-exact.log

````text
frame e8f37e35888695fef05c444daabfe4f1044eb2d9c88acc9e35f3dde4b2825259 4 2057
H 0cd15d2a42fbc6bbcc8104dede7c6b356c85f17fccae0f94100968c8f7398faf 0 21596
K 1106dd93d7d162df2faa890e10169672a4590cf74461cc813af4cba1b835a378 0 104944
raw Scott checks 114
compressed checks 114
cost 1 0 1 charge 0 cost 0
cost 15 0 1 charge 1341951190980960 cost 1341951190980960
cost 17 0 0 charge 4110386995429120 cost 0
cost 23 1 0 charge 61553999063154400 cost 123107998126308800
cost 71 8 7 charge 1523445507390638671840 cost 35039246669984689452320
cost 82 9 10 charge 5559326830939762219680 cost 0
cost 120 8 1 charge 170481625147957484618880 cost 2898187627515277238520960
ok failed artificial test, arithmetic compressed
ok first positive price, parser callback
ok gap below first positive price
ok no fuel at previous rank
ok next rank malformed
ok positive price, closed shape
ok gap below closed shape
ok floor above zero at closed shape
ok floor forces gap
PASS selected states. Callback only checks parsing, no approval or coverage.
````
