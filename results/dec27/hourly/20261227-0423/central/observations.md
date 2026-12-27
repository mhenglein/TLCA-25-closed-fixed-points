# Recorded observations

Historical outputs for hourly/20261227-0423/central. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Supported-input.log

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
````

<a id="out-2"></a>
## delay-local.log

````text
square 0 whole ordered endpoints equal, omission test retained
Traceback (most recent call last):
  File "hourly/20261227-0423/central/../delay/variant3.py", line 117, in <module>
    if __name__=='__main__': inspect()
                             ^^^^^^^^^
  File "hourly/20261227-0423/central/../delay/variant3.py", line 109, in inspect
    for w in product(pats,repeat=m): assert has(wordA,''.join(w))
                                            ^^^^^^^^^^^^^^^^^^^^^
AssertionError
````

<a id="out-3"></a>
## delayed.log

````text
square 0 whole ordered endpoints equal, omission test retained
seed 41158 site 0100101001101010011010 beta (41158,) 16-step paths at same seed 4 outside height 1
next square copy addresses 1020 all confined to D
full zero potential? (False, ('0100101001101010011010', 0, 'ARRRRRAAA', 41158, 9, 0)) after call omission? (True, (43879, 26919, 215374))
````

<a id="out-4"></a>
## depth_control.log

````text
open syntax cases 200 occurrences 272 replayed steps 3128
erased 4 multiple copies 60 lambda/quantifier controls PASS
````

<a id="out-5"></a>
## failed-variant3.log

````text
square 0 whole ordered endpoints equal, omission test retained
Traceback (most recent call last):
  File "hourly/20261227-0423/central/../delay/variant3.py", line 117, in <module>
    if __name__=='__main__': inspect()
                             ^^^^^^^^^
  File "hourly/20261227-0423/central/../delay/variant3.py", line 109, in inspect
    for w in product(pats,repeat=m): assert has(wordA,''.join(w))
                                            ^^^^^^^^^^^^^^^^^^^^^
AssertionError
````

<a id="out-6"></a>
## final1.log

````text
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
<stdin>:1030:25: error: This simp argument is unused:
  List.count_cons

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1031:19: error: This simp argument is unused:
  List.count_cons

Hint: Omit it from the simp argument list.
  [apply] simp [hx]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1042:2: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  -7 ≤ 8*f - g ≤ 0
  e ≥ 0
  e - f ≥ 0
  d ≥ 0
  c ≥ 0
  2*c + d + 9*e - g ≤ -1
  a ≥ 0
  8*a - g ≥ 9
where
 a := ↑b
 c := ↑(n ^ 3)
 d := ↑(n * B) * ↑(2 * n ^ 3)
 e := ↑n * ↑B
 f := ↑(8 * b - (9 + q)) / 8
 g := ↑(8 * b - (9 + q))
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [sorryAx]
````

<a id="out-7"></a>
## final2.log

````text
'Reset.predecessor' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [propext, Quot.sound]
e2f279e183ca508740d0e0b4a7cb144104979130afa5c59e7c18a730b9bd24df  stdin.lean
````

<a id="out-8"></a>
## first-depth-control.log

````text
Traceback (most recent call last):
  File "hourly/20261227-0423/central/depth_control.py", line 71, in <module>
    if __name__=='__main__':run()
                            ^^^^^
  File "hourly/20261227-0423/central/depth_control.py", line 68, in run
    assert min(depths((power(30,v),v)))==0
           ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
AssertionError
````

<a id="out-9"></a>
## first-depths.log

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
<stdin>:1171:2: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  b_1 ≥ 0
  a_1 - b_1 ≥ 0
  z ≥ 0
  y ≥ 0
  x ≥ 0
  x - y ≤ 0
  w ≥ 0
  -1 ≤ 2*v - w ≤ 0
  u ≥ 1
  t ≥ 0
  t - 47*z ≥ 0
  s ≥ 0
  r ≥ 0
  r - 47*s ≥ 0
  o ≥ 0
  m ≥ 0
  m - w ≥ 0
  m ≥ 0
  m - 2*y ≥ 0
  l ≥ 0
  k ≥ 0
  k + l + 2*m + x + 2*z - 8*a_1 + 8*b_1 ≥ 0
  j - m ≥ 0
  h ≥ 0
  h - j ≥ -1
  0 ≤ h - 2*a_1 ≤ 1
  b ≥ 47
  b - j + z ≤ -2
  b - k - l ≥ 0
  b - v + 2*z ≤ 0
  8*b - j ≤ 0
  47*b - o ≤ 0
where
 b := ↑n
 h := ↑i
 j := ↑2 ^ n
 k := ↑p
 l := ↑q
 m := ↑(n ^ 4) * ↑(2 ^ (n / 2))
 o := ↑n * ↑n
 r := ↑(n ^ 2) * ↑n
 s := ↑(n ^ 2)
 t := ↑(n ^ 3) * ↑n
 u := ↑2 ^ (n / 2)
 v := ↑(n ^ 4) / 2
 w := ↑(n ^ 4)
 x := ↑(n * 2 ^ (n / 2)) * ↑p
 y := ↑(n * 2 ^ (n / 2)) * ↑n
 z := ↑(n * n) * ↑n
 a_1 := ↑i / 2
 b_1 := ↑(2 * n) * ↑(2 ^ (n / 2))
<stdin>:1193:3: error: unknown tactic
<stdin>:1192:32: error: unsolved goals
w : Nat
L : List Nat
short : L.length ≤ w
⊢ ∃ a, a ≤ w ∧ ¬a ∈ L
'RepeatExit.depthAllowance' depends on axioms: [propext, sorryAx, Quot.sound]
'RepeatExit.locate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.escapes' depends on axioms: [propext, Quot.sound]
'RepeatExit.absent' depends on axioms: [sorryAx]
````

<a id="out-10"></a>
## first-freq.log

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
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
<stdin>:952:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  c ≥ 0
  6561*c - 4096*d ≥ 0
  b - c ≥ 0
  2*b - e ≤ -1
  a ≥ 46
where
 a := ↑k
 b := ↑2 ^ (k - k / 2)
 c := ↑(k ^ 4)
 d := ↑((k + 2) ^ 4)
 e := ↑((k + 2) ^ 3) * ↑(k + 2)
<stdin>:962:13: error: Function expected at
  Nat.lt_two_pow_self
but this term has type
  ?m.187 < 2 ^ ?m.187

Note: Expected a function because this term is being applied to the argument
  n
<stdin>:958:53: error: unsolved goals
n i p q : Nat
large : 47 ≤ n
idx : 2 ^ n ≤ i + 1
bits : p + q ≤ n
h4 : n ^ 4 * 2 ^ (n / 2) ≤ 2 ^ n
⊢ 2 * n ^ 3 + p + q + n * 2 ^ (n / 2) * (2 * n ^ 3 + p) < 8 * (i / 2) ∧ i / 2 + 2 * p + q + 4 < i
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-11"></a>
## first-tally.log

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
<stdin>:1030:25: error: This simp argument is unused:
  List.count_cons

Hint: Omit it from the simp argument list.
  [apply] simp

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1031:19: error: This simp argument is unused:
  List.count_cons

Hint: Omit it from the simp argument list.
  [apply] simp [hx]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
<stdin>:1042:2: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  g ≥ 0
  -7 ≤ 8*f - g ≤ 0
  e ≥ 0
  e - f ≥ 0
  d ≥ 0
  c ≥ 0
  2*c + d + 9*e - g ≤ -1
  a ≥ 0
  8*a - g ≥ 9
where
 a := ↑b
 c := ↑(n ^ 3)
 d := ↑(n * B) * ↑(2 * n ^ 3)
 e := ↑n * ↑B
 f := ↑(8 * b - (9 + q)) / 8
 g := ↑(8 * b - (9 + q))
'RepeatExit.discarded' depends on axioms: [propext, Quot.sound]
'RepeatExit.window' depends on axioms: [sorryAx]
````

<a id="out-12"></a>
## freq2.log

````text
  w - x ≤ 0
  -1 ≤ 2*v - y ≤ 0
  u ≥ 1
  t ≥ 0
  t - 47*z ≥ 0
  s ≥ 0
  r ≥ 0
  r - 47*s ≥ 0
  o ≥ 0
  m ≥ 0
  m ≥ 0
  m - 2*x ≥ 0
  m - y ≥ 0
  l ≥ 0
  k ≥ 0
  j - m ≥ 0
  h ≥ 0
  h - j ≥ -1
  h - 2*k - l - a_1 ≤ 4
  0 ≤ h - 2*a_1 ≤ 1
  b ≥ 47
  b - j + z ≤ -2
  b - k - l ≥ 0
  b - v + 2*z ≤ 0
  47*b - o ≤ 0
where
 b := ↑n
 h := ↑i
 j := ↑2 ^ n
 k := ↑p
 l := ↑q
 m := ↑(n ^ 4) * ↑(2 ^ (n / 2))
 o := ↑n * ↑n
 r := ↑(n ^ 2) * ↑n
 s := ↑(n ^ 2)
 t := ↑(n ^ 3) * ↑n
 u := ↑2 ^ (n / 2)
 v := ↑(n ^ 4) / 2
 w := ↑(n * 2 ^ (n / 2)) * ↑p
 x := ↑(n * 2 ^ (n / 2)) * ↑n
 y := ↑(n * n * n) * ↑n
 z := ↑(n * n) * ↑n
 a_1 := ↑i / 2
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-13"></a>
## freq3.log

````text
'Reset.replace' depends on axioms: [propext, Quot.sound]
'Reset.preserve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.replay' depends on axioms: [propext]
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
4ecb693a9eac49fb5adc82d9286c7d7ce460efacf86ed2152b9b37986bf5d463  stdin.lean
````

<a id="out-14"></a>
## freqfirst.log

````text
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
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
<stdin>:952:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  e ≥ 0
  d ≥ 0
  c ≥ 0
  6561*c - 4096*d ≥ 0
  b - c ≥ 0
  2*b - e ≤ -1
  a ≥ 46
where
 a := ↑k
 b := ↑2 ^ (k - k / 2)
 c := ↑(k ^ 4)
 d := ↑((k + 2) ^ 4)
 e := ↑((k + 2) ^ 3) * ↑(k + 2)
<stdin>:962:13: error: Function expected at
  Nat.lt_two_pow_self
but this term has type
  ?m.187 < 2 ^ ?m.187

Note: Expected a function because this term is being applied to the argument
  n
<stdin>:958:53: error: unsolved goals
n i p q : Nat
large : 47 ≤ n
idx : 2 ^ n ≤ i + 1
bits : p + q ≤ n
h4 : n ^ 4 * 2 ^ (n / 2) ≤ 2 ^ n
⊢ 2 * n ^ 3 + p + q + n * 2 ^ (n / 2) * (2 * n ^ 3 + p) < 8 * (i / 2) ∧ i / 2 + 2 * p + q + 4 < i
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-15"></a>
## second-freq.log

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
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
<stdin>:985:2: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  z ≥ 0
  y ≥ 0
  x ≥ 0
  w ≥ 0
  w - x ≤ 0
  -1 ≤ 2*v - y ≤ 0
  u ≥ 1
  t ≥ 0
  t - 47*z ≥ 0
  s ≥ 0
  r ≥ 0
  r - 47*s ≥ 0
  o ≥ 0
  m ≥ 0
  m ≥ 0
  m - 2*x ≥ 0
  m - y ≥ 0
  l ≥ 0
  k ≥ 0
  j - m ≥ 0
  h ≥ 0
  h - j ≥ -1
  h - 2*k - l - a_1 ≤ 4
  0 ≤ h - 2*a_1 ≤ 1
  b ≥ 47
  b - j + z ≤ -2
  b - k - l ≥ 0
  b - v + 2*z ≤ 0
  47*b - o ≤ 0
where
 b := ↑n
 h := ↑i
 j := ↑2 ^ n
 k := ↑p
 l := ↑q
 m := ↑(n ^ 4) * ↑(2 ^ (n / 2))
 o := ↑n * ↑n
 r := ↑(n ^ 2) * ↑n
 s := ↑(n ^ 2)
 t := ↑(n ^ 3) * ↑n
 u := ↑2 ^ (n / 2)
 v := ↑(n ^ 4) / 2
 w := ↑(n * 2 ^ (n / 2)) * ↑p
 x := ↑(n * 2 ^ (n / 2)) * ↑n
 y := ↑(n * n * n) * ↑n
 z := ↑(n * n) * ↑n
 a_1 := ↑i / 2
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-16"></a>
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
````

<a id="out-17"></a>
## suffix.log

````text
layer 1 masked words 31207 matched, swapped labeling rejected
layer 2 masked words 31207 matched, swapped labeling rejected
disjoint extension in both orders, identical labeled outputs
````

<a id="out-18"></a>
## tree-first.log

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
'Reset.freshStar' does not depend on any axioms
'Reset.liveStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Reset.directFlow' depends on axioms: [propext]
'RepeatExit.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RepeatExit.impossible' depends on axioms: [propext, Quot.sound]
'RepeatExit.allowance' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-19"></a>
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
````
