# Recorded observations

Historical outputs for coordinator/birth-round. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## all.txt

````text
1 cuts 1 initial 2731 written roots containing first R 1 distinct second labels 1 ops 259
2 cuts 2 initial 4100 written roots containing first R 1 distinct second labels 2 ops 259
3 cuts 3 initial 5471 written roots containing first R 1 distinct second labels 3 ops 259
8 cuts 8 initial 12356 written roots containing first R 1 distinct second labels 8 ops 259
9 cuts 9 initial 13739 written roots containing first R 1 distinct second labels 9 ops 259
12 cuts 12 initial 17900 written roots containing first R 1 distinct second labels 12 ops 259
````

<a id="out-2"></a>
## c0.log

````text
<stdin>:39:7: error: unexpected token 'prefix'; expected identifier
<stdin>:39:66: error: unsolved goals
case var
n w : Nat
hw : w ≤ n
w✝ i✝ : Nat
ha : w✝ ≤ n
⊢ max w w✝ ≤ n

case abs
n w : Nat
hw : w ≤ n
w✝ : Nat
a✝ : T
ha : w✝ ≤ n ∧ Good n a✝
⊢ max w w✝ ≤ n

case app
n w : Nat
hw : w ≤ n
w✝ : Nat
a✝ b✝ : T
ha : w✝ ≤ n ∧ Good n a✝ ∧ Good n b✝
⊢ max w w✝ ≤ n
<stdin>:49:11: error: unexpected token 'prefix'; expected term
<stdin>:46:12: error: unsolved goals
case var.isFalse
a x : T
n w : Nat
hw : w + 1 ≤ n
hx : Good n x
v k d : Nat
h : v ≤ n
h✝ : ¬k = d
⊢ Good n (var v (if k < d then k else k - 1))
<stdin>:45:2: error: Alternative `abs` has not been provided
<stdin>:45:2: error: Alternative `app` has not been provided
<stdin>:49:18: error: unexpected token '('; expected ':'
<stdin>:86:12: error: unexpected token 'prefix'; expected '⟩'
<stdin>:86:11: error: Insufficient number of fields for `⟨...⟩` constructor: Constructor `And.intro` has 2 explicit field, but none were provided
<stdin>:86:18: error: unexpected token '('; expected ':'
````

<a id="out-3"></a>
## c1.log

````text
[No output recorded]
````

<a id="out-4"></a>
## c2.log

````text
<stdin>:191:19: error(lean.unknownIdentifier): Unknown identifier `le_rfl`
'BirthRound.layer' depends on axioms: [propext, Quot.sound]
'BirthRound.issued' depends on axioms: [propext, Quot.sound]
'BirthRound.reversed' depends on axioms: [propext, Classical.choice, Quot.sound]
'BirthRound.earliest' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'BirthRound.exponential' depends on axioms: [propext, Quot.sound]
````

<a id="out-5"></a>
## c3.log

````text
'BirthRound.layer' depends on axioms: [propext, Quot.sound]
'BirthRound.issued' depends on axioms: [propext, Quot.sound]
'BirthRound.reversed' depends on axioms: [propext, Classical.choice, Quot.sound]
'BirthRound.earliest' depends on axioms: [propext, Classical.choice, Quot.sound]
'BirthRound.exponential' depends on axioms: [propext, Quot.sound]
````

<a id="out-6"></a>
## clock-check.txt

````text
basic heights [0, 1, 2, 3, 4, 5, 6, 7, 8]
deferred guards and parallel t checked
depth 14 at 10 => [0, 1, 2, 3, 4, 5, 6, 14, 15]
depth 14 at 100010000010011101 => [0, 1, 2, 3, 4, 5, 6, 7, 8]
actual Z-label depth 14 paid depth 8
binder identities of inner calls [3, 11, 11]
````

<a id="out-7"></a>
## decoded.txt

````text
synthetic high labels: 32 literal P terms, independent de Bruijn check, 160 decodings
literal dates: eight independent offsets through nine starts, all backward readings agree
````

<a id="out-8"></a>
## trial.txt

````text
1 cuts 1 initial 2731 written roots containing first R 1 distinct second labels 1 ops 259
2 cuts 2 initial 4100 written roots containing first R 1 distinct second labels 2 ops 259
````

<a id="out-9"></a>
## w1.log

````text
[No output recorded]
````

<a id="out-10"></a>
## w2.log

````text
[No output recorded]
````

<a id="out-11"></a>
## w3.log

````text
<stdin>:191:37: error(lean.unknownIdentifier): Unknown identifier `date`
'ReadDate.Parts.decoded' depends on axioms: [propext, Quot.sound]
'ReadDate.disjoint' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-12"></a>
## w4.log

````text
'ReadDate.Parts.decoded' depends on axioms: [propext, Quot.sound]
'ReadDate.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
````
