# Recorded observations

Historical outputs for hourly/20261227-0017/joint. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Combined.log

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
'Joint.trim' does not depend on any axioms
'Joint.oldBlock' does not depend on any axioms
'Joint.price' depends on axioms: [propext, Quot.sound]
'Joint.needed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Joint.safeRelay' does not depend on any axioms
'Joint.newNeed' depends on axioms: [propext, Quot.sound]
'Joint.subPay' depends on axioms: [propext, Quot.sound]
'Joint.paymentChain' depends on axioms: [propext, Quot.sound]
'Joint.violation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Joint.nine' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Head.log

````text
'Guard27.sameField' depends on axioms: [propext, Quot.sound]
'Guard27.absorb' depends on axioms: [propext, Quot.sound]
'Guard27.commonField' depends on axioms: [propext, Quot.sound]
'Guard27.fields' depends on axioms: [propext, Quot.sound]
'Guard27.preserve' depends on axioms: [propext, Quot.sound]
'Guard27.middle' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## failed-atom.log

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
'Joint.trim' does not depend on any axioms
'Joint.oldBlock' does not depend on any axioms
'Joint.price' depends on axioms: [propext, Quot.sound]
'Joint.needed' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:552:2: error: Insufficient number of fields for `⟨...⟩` constructor: Constructor `Joint.Profile.mk` has 3 explicit field, but only 1 was provided
<stdin>:552:65: error: Tactic `cases` failed: major premise type is not an inductive type
  ?m.26 x✝

Explanation: the `cases` tactic is for constructor-based reasoning as well as for applying custom cases principles with a 'using' clause or a registered '@[cases_eliminator]' theorem. The above type neither is an inductive type nor has a registered theorem.

X : Type
x : X
x✝³ : Bool
x✝² : W X
h✝¹ : Entry x✝³ x✝² (W.leaf x)
x✝¹ : ?m.14
h✝ : ?m.18 x✝¹
x✝ : ?m.22
h : ?m.26 x✝
⊢ ?m.27 x✝ h
<stdin>:552:42: error: Missing eliminator: An eliminator must be provided when multiple induction targets are specified and no default eliminator has been registered

Hint: Write `using <eliminator-name>` to specify an eliminator, or register a default eliminator with the attribute `[cases_eliminator]`
<stdin>:552:19: error: Missing eliminator: An eliminator must be provided when multiple induction targets are specified and no default eliminator has been registered

Hint: Write `using <eliminator-name>` to specify an eliminator, or register a default eliminator with the attribute `[cases_eliminator]`
'Joint.safeRelay' depends on axioms: [sorryAx]
````

<a id="out-4"></a>
## failed.log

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
'Joint.trim' does not depend on any axioms
<stdin>:479:3: error: unknown tactic
<stdin>:478:51: error: unsolved goals
X U : Type
a b : U → W X
history old : Nat → W X
j r t p i d : Nat
start : Hist p (history 0)
links : ∀ (k : Nat), k < j → ∃ w, history (k + 1) = sub a w ∧ history k = sub b w
steps : (k : Nat) → k < t - 1 → Supply (old k) (old (k + 1))
endpoint : old (t - 1) = history j
cut : j < r
floor : r + i + 1 ≤ d + t
delay : p < 8 * (i + 1 - d)
⊢ ∃ u, ¬Safe (a u)
'Joint.oldBlock' does not depend on any axioms
'Joint.price' depends on axioms: [propext, Quot.sound]
'Joint.needed' depends on axioms: [sorryAx]
````

<a id="out-5"></a>
## relaycheck.log

````text
period rotations and 5-token cuts 1022
relay 0 right-origin paths 1 depth 0
relay 1 right-origin paths 5 depth 3
relay 2 right-origin paths 21 depth 6
relay 3 right-origin paths 85 depth 9
````

<a id="out-6"></a>
## two.log

````text
closed nodes 3630 old L origin 1 slot 01001101
openings 1 selected depths [0, 1, 2, 3, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] exact paths 4 max 16 identical d branches True
checked every pure or mixed period of one to three blocks
openings 2 selected depths [16, 18, 19, 20, 21, 22, 23, 24, 25, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] exact paths 16 max 33 identical d branches True
openings 3 selected depths [33, 35, 36, 37, 38, 39, 40, 41, 42, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51] exact paths 64 max 50 identical d branches True
````
