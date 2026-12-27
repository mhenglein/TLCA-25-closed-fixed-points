# Recorded observations

Historical outputs for coordinator/tied-key. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Bound-0.log

````text
<stdin>:81:7: error: unknown tactic
<stdin>:80:35: error: unsolved goals
s : Setup
a x : Closed
r : At s a
l : Fixed (s.g ◃ a) x
⊢ Beta (s.q a x) s.k
<stdin>:79:2: error: unsolved goals
case mp
s : Setup
a x : Closed
r : At s a
l : Fixed (s.g ◃ a) x
e : Beta (s.q a x) s.k
⊢ Beta a s.p ∧ Beta x s.p ∨ Beta x s.b
<stdin>:77:66: error: unsolved goals
case mpr
s : Setup
a x : Closed
r : At s a
⊢ Beta a s.p ∧ Beta x s.p ∨ Beta x s.b → Fixed (s.g ◃ a) x
'Tied.forced' does not depend on any axioms
'Tied.atP' depends on axioms: [propext, sorryAx]
'Tied.atB' depends on axioms: [propext, sorryAx]
'Tied.spectrum' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-2"></a>
## Bound-1.log

````text
'Tied.forced' does not depend on any axioms
'Tied.atP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.atB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-3"></a>
## Bound-2.log

````text
'Tied.forced' does not depend on any axioms
'Tied.atP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.atB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spend' depends on axioms: [propext, Quot.sound]
'Tied.price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.keyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.forcedMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-4"></a>
## Bound-3.log

````text
'Tied.forced' does not depend on any axioms
'Tied.atP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.atB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spend' depends on axioms: [propext, Quot.sound]
'Tied.price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.keyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.forcedMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:270:42: error: Application type mismatch: The argument
  ih
has type
  respects (word h n) → word h (n + 1) s.p = word h n (h ◃ s.p)
but is expected to have type
  it (app h) (n + 1) s.p = it (app h) n (h ◃ s.p)
in the application
  congrArg (app h) ih
'Tied.forcedCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.allTogether' does not depend on any axioms
'Tied.ladder' depends on axioms: [sorryAx]
````

<a id="out-5"></a>
## Bound-4.log

````text
'Tied.forced' does not depend on any axioms
'Tied.atP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.atB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spend' depends on axioms: [propext, Quot.sound]
'Tied.price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.keyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.forcedMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.forcedCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.allTogether' does not depend on any axioms
'Tied.ladder' does not depend on any axioms
````

<a id="out-6"></a>
## bound-final.log

````text
'Tied.forced' does not depend on any axioms
'Tied.atP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.atB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.spend' depends on axioms: [propext, Quot.sound]
'Tied.price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.keyCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.forcedMerge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.forcedCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Tied.allTogether' does not depend on any axioms
'Tied.ladder' does not depend on any axioms
````

<a id="out-7"></a>
## direct-0.log

````text
opening 11 (20819, 100704, 0) guarded body correct, closed and normal halves
````

<a id="out-8"></a>
## direct-1.log

````text
opening 11 (20819, 100704, 0) guarded body correct, closed and normal halves
two-key opposed join 18 3 (144085, 694740, 0)
full bit lengths {1: 41208664, 2: 71442260, 3: 101675856, 4: 131909452, 5: 162143048, 8: 252843836, 13: 404011816, 16: 494712604, 24: 736581372, 32: 978450140, 55: 1673822848, 89: 2701765112, 144: 4364612892}
PASS | checks 13 step 30233596 intercept 10975068
````

<a id="out-9"></a>
## direct-final.log

````text
opening 11 (20819, 100704, 0) guarded body correct, closed and normal halves
two-key opposed join 18 3 (144085, 694740, 0)
full bit lengths {1: 41208664, 2: 71442260, 3: 101675856, 4: 131909452, 5: 162143048, 8: 252843836, 13: 404011816, 16: 494712604, 24: 736581372, 32: 978450140, 55: 1673822848, 89: 2701765112, 144: 4364612892}
PASS | checks 13 step 30233596 intercept 10975068
````
