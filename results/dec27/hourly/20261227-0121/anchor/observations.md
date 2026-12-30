# Recorded observations

Historical outputs for hourly/20261227-0121/anchor. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## Clock.log

````text
'H27Clock.grid' depends on axioms: [propext, Quot.sound]
'H27Clock.serial' depends on axioms: [propext, Quot.sound]
'H27Clock.fullFloor' depends on axioms: [propext, Classical.choice, Quot.sound]
'H27Clock.diagonal' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## Prefix.log

````text
'H27Prefix.earliest' depends on axioms: [propext, Quot.sound]
'H27Prefix.nine' depends on axioms: [propext, Quot.sound]
'H27Prefix.noIdle' depends on axioms: [propext, Quot.sound]
````

<a id="out-3"></a>
## Price.log

````text
'H27.terminal' depends on axioms: [propext, Quot.sound]
'H27.indexPay' depends on axioms: [propext, Classical.choice, Quot.sound]
'H27.bill' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-4"></a>
## Visible.log

````text
'Visible.early' depends on axioms: [propext, Quot.sound]
'Visible.nine' depends on axioms: [propext, Quot.sound]
````

<a id="out-5"></a>
## first-prefix.log

````text
<stdin>:44:58: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  0 ≤ b ≤ 9
  a ≥ 10
where
 a := ↑(List.filter id steps).length
 b := ↑(List.filter (fun b => b) steps).length
'H27Prefix.earliest' depends on axioms: [propext, Quot.sound]
'H27Prefix.nine' depends on axioms: [propext, Quot.sound]
'H27Prefix.noIdle' depends on axioms: [propext, sorryAx]
````

<a id="out-6"></a>
## first-price.log

````text
<stdin>:16:14: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  k ≥ 0
  j ≥ 0
  i ≥ 0
  i + j ≥ 0
  h ≥ 0
  h - 4*i - 4*j - k ≥ 0
  g ≥ 0
  f ≥ 0
  e ≥ 0
  e - g + h - 4*i - 4*j - k ≥ 0
  d ≥ 0
  c ≥ 0
  a ≥ 0
  a - c - d ≥ 0
  a - 2*e + g - h + 4*i + 4*j + k ≥ 0
  a - f ≥ 0
  a + i - j ≤ -1
where
 a := ↑C
 c := ↑(L 0)
 d := ↑(R 0)
 e := ↑(R 1)
 f := ↑(L 2)
 g := ↑w
 h := ↑(L (0 + 2))
 i := ↑(L (0 + 1))
 j := ↑(R (0 + 1))
 k := ↑u
<stdin>:20:6: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  q ≥ 0
  p ≥ 0
  o ≥ 0
  n ≥ 0
  m ≥ 0
  m + n ≥ 0
  j ≥ 0
  i ≥ 0
  i - j + 4*m + 4*n ≤ 0
  i + 4*m + 4*n - o ≤ 0
  h ≥ 0
  g ≥ 0
  g + h ≥ 0
  4*g + 4*h + j - 4*m - 4*n ≥ 0
  f ≥ 0
  e ≥ 0
  e + j - o ≥ 0
  d ≥ 0
  c ≥ 0
  a ≥ 0
  a - c - d ≥ 0
  a - 2*e - j + o ≥ 0
  a - f ≥ 0
  a - p + q ≤ -1
where
 a := ↑C
 c := ↑(L 0)
 d := ↑(R 0)
 e := ↑(R 1)
 f := ↑(L 2)
 g := ↑(L (0 + 1))
 h := ↑(R (0 + 1))
 i := ↑u
 j := ↑(L (k + 2))
 m := ↑(L (k + 1))
 n := ↑(R (k + 1))
 o := ↑(R (k + 2))
 p := ↑(R (k + 1 + 1))
 q := ↑(L (k + 1 + 1))
<stdin>:29:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  o ≥ 0
  n ≥ 0
  m ≥ 0
  j ≥ 0
  j + m ≥ 0
  i ≥ 0
  i + 4*j + 4*m - n ≤ 0
  i + 4*j + 4*m - o ≤ 0
  h ≥ 0
  g ≥ 0
  g + h ≥ 0
  4*g + 4*h - 4*j - 4*m + n ≥ 0
  f ≥ 0
  e ≥ 0
  e + n - o ≥ 0
  d ≥ 0
  c ≥ 0
  a ≥ 0
  a - c - d ≥ 0
  a - 2*e - n + o ≥ 0
  a - f ≥ 0
  a - j ≥ 0
  a + j - m ≥ 0
  27*a - n - o ≤ -1
where
 a := ↑C
 c := ↑(L 0)
 d := ↑(R 0)
 e := ↑(R 1)
 f := ↑(L 2)
 g := ↑(L (0 + 1))
 h := ↑(R (0 + 1))
 i := ↑u
 j := ↑(L (k + 1))
 m := ↑(R (k + 1))
 n := ↑(L (k + 2))
 o := ↑(R (k + 2))
<stdin>:43:9: error: Type mismatch
  this
has type
  4 * (a + 1 + 1) + 1 ≤ (4 * (a + 1) + 1) * 2
but is expected to have type
  3 ≤ ?m.88
<stdin>:72:10: error(lean.unknownIdentifier): Unknown identifier `max_le`
<stdin>:73:4: error: No goals to be solved
'H27.terminal' depends on axioms: [propext, sorryAx, Quot.sound]
'H27.indexPay' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'H27.bill' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-7"></a>
## replay.log

````text
PASS: 16 traces, 4 levels each. Basis vectors cover 2719 independent input sites.
Differences at {'1000100000100111011': 1, '1000100000100111010': -1}
Initial mass and BM triples [[1, 1, 3], [33, 33, 67], [289, 289, 579], [2337, 2337, 4675]]
All offsets, by position
0 {'1000100000100111010': 1, '000000': 1, '0000000': 3, '10': 1, '100': 1, '1000': 1, '10000': 2, '100000': 2, '1000000': 2, '0000001': 2, '00000010': 2, '000000100': 2, '0000001000': 1, '10001': 1, '100010': 1, '1000100': 1, '000001': 1}
0 {'1000100000100111011': 1, '000000': 1, '0000000': 3, '10': 1, '100': 1, '1000': 1, '10000': 2, '100000': 2, '1000000': 2, '0000001': 2, '00000010': 2, '000000100': 2, '0000001000': 1, '10001': 1, '100010': 1, '1000100': 1, '000001': 1}
1 {'1000100000100111010': 1, '100000': 3, '1000000': 5, '10': 1, '100': 1, '1000': 1, '10000': 2, '10001': 1, '100010': 1, '1000100': 1, '1000001': 2, '10000010': 2, '100000100': 2, '1000001000': 1, '100001': 1}
1 {'1000100000100111011': 1, '100000': 3, '1000000': 5, '10': 1, '100': 1, '1000': 1, '10000': 2, '10001': 1, '100010': 1, '1000100': 1, '1000001': 2, '10000010': 2, '100000100': 2, '1000001000': 1, '100001': 1}
Previously invisible contribution [('1000001', 2), ('10000010', 2), ('100000100', 2), ('1000001000', 1), ('100001', 1)]
````

<a id="out-8"></a>
## rerun.log

````text
PASS Price
PASS Clock
PASS Prefix
PASS tiles
PASS replay
PASS Visible
````

<a id="out-9"></a>
## tiles.log

````text
PASS 32 marked two-round rectangles across eight successive phases under pending t,u.
````

<a id="out-10"></a>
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
