# Recorded observations

Historical outputs for hourly/20261227-0220/central. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Cost.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## Marker.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## Origin.log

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
````

<a id="out-4"></a>
## Transfer.log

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
````

<a id="out-5"></a>
## birth.log

````text
alter 0 W charge, then (left,s,next left) (0, [(0, 14, 16), (16, 110, 144), (144, 878, 1168), (1168, 7022, 9360), (9360, 56174, 74896)])
alter 1 W charge, then (left,s,next left) (82, [(0, 150, 170), (170, 1116, 1458), (1458, 8844, 11762), (11762, 70668, 94194), (94194, 565260, 753650)])
8 traces, 5 openings each. PASS
````

<a id="out-6"></a>
## first-Cost.log

````text
<stdin>:25:2: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  o ≥ 0
  m ≥ 0
  l ≥ 0
  l - m ≥ 0
  k ≥ 0
  k - o ≥ 0
  j ≥ 1
  h ≥ 0
  g ≥ 0
  f - 4*k ≥ 0
  e ≥ 0
  e - f ≥ -1
  e - g - m - q ≤ -1
  c ≥ 0
  c - g ≥ 0
  c - h ≥ 0
  c - o ≤ -1
  -7 ≤ c - 8*q ≤ 0
  b ≥ 0
  a ≥ 0
  a - 5*b - 4*c ≥ 11
where
 a := ↑n
 b := ↑S
 c := ↑p
 e := ↑i
 f := ↑2 ^ n
 g := ↑d
 h := ↑(step p)
 j := ↑(slots S n)
 k := ↑(slots S n) * ↑(2 ^ p)
 l := ↑(slots S n) * ↑p
 m := ↑(slots S n) * ↑(step p)
 o := ↑(slots S n) * ↑(p + 1)
 q := ↑(p + 7) / 8
'H0220.under' depends on axioms: [propext, sorryAx, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-7"></a>
## first-Marker.log

````text
'H0220.under' depends on axioms: [propext, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
<stdin>:185:26: error(lean.unknownIdentifier): Unknown constant `Nat.le_induction`
'Marker.decode' depends on axioms: [propext, Quot.sound]
'Marker.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'Marker.far' depends on axioms: [propext, Quot.sound]
'Marker.window' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-8"></a>
## first-Transfer.log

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
<stdin>:383:36: error: Function expected at
  ih
but this term has type
  OK H b✝

Note: Expected a function because this term is being applied to the argument
  h
'Transfer.transfer' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-9"></a>
## fresh.log

````text
one host, 0 literal surviving marked R copies
one host, 1 literal surviving marked R copies
one host, 2 literal surviving marked R copies
one host, 5 literal surviving marked R copies
one host, 1 literal surviving marked R copies
one host, 1 literal surviving marked R copies
one host, 1 literal surviving marked R copies
````

<a id="out-10"></a>
## memo.log

````text
alter 0 W charge, then (left,s,next left) (0, [(0, 14, 16), (16, 110, 144), (144, 878, 1168), (1168, 7022, 9360), (9360, 56174, 74896)])
alter 1 W charge, then (left,s,next left) (82, [(0, 150, 170), (170, 1116, 1458), (1458, 8844, 11762), (11762, 70668, 94194), (94194, 565260, 753650)])
8 traces, 5 openings each. PASS
````

<a id="out-11"></a>
## raw-birth.log

````text
alter 0 W charge, then (left,s,next left) (0, [(0, 14, 16), (16, 110, 144), (144, 878, 1168), (1168, 7022, 9360), (9360, 56174, 74896)])
````

<a id="out-12"></a>
## repeat.log

````text
alter 0 W charge, then (left,s,next left) (0, [(0, 14, 16), (16, 110, 144), (144, 878, 1168), (1168, 7022, 9360), (9360, 56174, 74896)])
alter 1 W charge, then (left,s,next left) (82, [(0, 150, 170), (170, 1116, 1458), (1458, 8844, 11762), (11762, 70668, 94194), (94194, 565260, 753650)])
8 traces, 5 openings each. PASS
````

<a id="out-13"></a>
## replay.log

````text
chain ['', '0000', '00000000', '0000000', '000000', '00000', '0000', '000', '0000010011101']
gate 0 canonical outer spine reached on round 2
gate 1 canonical outer spine reached on round 3
gate 8 canonical outer spine reached on round 10
gate 19 canonical outer spine reached on round 21
gate 32 canonical outer spine reached on round 34
1 exposures, 2 disjoint payments times 9, all ordered endpoints equal
2 exposures, 3 disjoint payments times 9, all ordered endpoints equal
4 exposures, 5 disjoint payments times 9, all ordered endpoints equal
8 exposures, 9 disjoint payments times 9, all ordered endpoints equal
16 exposures, 17 disjoint payments times 9, all ordered endpoints equal
````

<a id="out-14"></a>
## rerun.log

````text
PASS joint Lean stdout comparison
PASS selected binder transfer
PASS old roots with weighted perturbations
PASS full reference versus memoized replay
PASS updated Lean joint output
````

<a id="out-15"></a>
## second-Cost.log

````text
<stdin>:26:2: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  q ≥ 0
  o ≥ 0
  m ≥ 0
  l ≥ 0
  l - m ≥ 0
  l - q ≤ 0
  k ≥ 0
  k - o ≥ 0
  j ≥ 1
  h ≥ 0
  g ≥ 0
  f - 4*k ≥ 0
  e ≥ 0
  e - f ≥ -1
  e - g - m - r ≤ -1
  c ≥ 0
  c - g ≥ 0
  c - h ≥ 0
  c - o ≤ -1
  -7 ≤ c - 8*r ≤ 0
  b ≥ 0
  a ≥ 0
  a - 5*b - 4*c ≥ 11
where
 a := ↑n
 b := ↑S
 c := ↑p
 e := ↑i
 f := ↑2 ^ n
 g := ↑d
 h := ↑(step p)
 j := ↑(slots S n)
 k := ↑(slots S n) * ↑(2 ^ p)
 l := ↑(slots S n) * ↑p
 m := ↑(slots S n) * ↑(step p)
 o := ↑(slots S n) * ↑(p + 1)
 q := ↑(slots S n) * ↑p.succ
 r := ↑(p + 7) / 8
'H0220.under' depends on axioms: [propext, sorryAx, Quot.sound]
'H0220.pressure' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'H0220.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-16"></a>
## second-Transfer.log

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
<stdin>:386:0: error: (kernel) invalid occurrence of datatype 'Transfer.Has.below' being declared: it must be applied to the parameters and universe levels of the mutual declaration
<stdin>:396:3: error: unexpected token 'variable'; expected '_' or identifier
<stdin>:396:2: error: Missing alternative name: Expected `variable`, `binder`, `application`, `below`, `lhs`, or `rhs`
<stdin>:395:2: error: Alternative `variable` has not been provided
<stdin>:395:2: error: Alternative `binder` has not been provided
<stdin>:395:2: error: Alternative `application` has not been provided
<stdin>:395:2: error: Alternative `below` has not been provided
<stdin>:395:2: error: Alternative `lhs` has not been provided
<stdin>:395:2: error: Alternative `rhs` has not been provided
<stdin>:396:12: error: unexpected token '=>'; expected '(', '[', '{' or '⦃'
'Transfer.hostBound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-17"></a>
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
