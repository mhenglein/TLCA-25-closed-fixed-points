# Recorded observations

Historical outputs for coordinator/extra-site. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## fifth.log

````text
'FrontierResearch.Defer.postpone' depends on axioms: [propext, Quot.sound]
````

<a id="out-2"></a>
## first.log

````text
<stdin>:74:19: error: Application type mismatch: The argument
  upHole s
has type
  Option A → Option (Option B)
but is expected to have type
  A → Option B
in the application
  holes (upHole s)
<stdin>:87:14: error: `simp` made no progress
<stdin>:88:18: error: Type mismatch
  ih
has type
  0 < holes (upHole s✝) u✝
but is expected to have type
  0 < holes s✝ u✝.lam
<stdin>:89:38: error: Invalid rewrite argument: Expected an equality or iff proof or definition name, but `holes ?s ?a✝` is a value of type
  Nat
<stdin>:89:38: error: Invalid rewrite argument: Expected an equality or iff proof or definition name, but `holes ?s ?a✝` is a value of type
  Nat
<stdin>:105:11: error: unsolved goals
case some.none.e_r
A B : Type
s : A → Option B
X : T Empty
i : A
⊢ (fun x => some x.elim) = Empty.elim
<stdin>:114:14: error: `simp` made no progress
<stdin>:117:35: error: Application type mismatch: The argument
  h
has type
  holes s a✝.lam = 0
but is expected to have type
  holes (upHole s) a✝ = 0
in the application
  ih h
<stdin>:119:8: error: Invalid rewrite argument: Expected an equality or iff proof or definition name, but `holes ?s ?a✝` is a value of type
  Nat
````

<a id="out-3"></a>
## first.txt

````text
2700 [250, 250] 266 0000010011101 0101001101 [0, 6, 33, 77, 90, 112, 181, 230] 258
2701 [0, 0] 266 0000010011101 0101001101 [0, 3, 6, 56, 77, 114, 156, 206] 258
2702 [1, 249] 266 0000010011101 0101001101 [0, 21, 61, 93, 98, 100, 157, 191] 258
2703 [90, 175] 266 0000010011101 0101001101 [0, 6, 105, 125, 129, 162, 225, 239] 258
2704 [125, 125] 266 0000010011101 0101001101 [0, 24, 34, 68, 139, 143, 167, 182] 258
2705 [3, 181] 266 0000010011101 0101001101 [0, 12, 78, 167, 171, 177, 230, 244] 258
real 0.94
user 0.81
sys 0.02
````

<a id="out-4"></a>
## fourth.log

````text
<stdin>:206:28: error: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.
<stdin>:272:45: error(lean.invalidField): Invalid field `le`: The environment does not contain `Eq.le`, so it is not possible to project the field `le` from an expression
  lin a Red.refl
of type `holes s a = 1`
'FrontierResearch.Defer.postpone' depends on axioms: [propext, sorryAx, Quot.sound]
````

<a id="out-5"></a>
## readback-r3.log

````text
theorem R3.reach : ∀ {m C L a l r T : Nat},
  C + 2 ≤ L →
    m + 1 ≤ C →
      a ≤ 8 * (C - m - 1) → l ≤ m + 1 → r + L ≤ l + T + 1 → 8 * T ≤ 9 * r + 7 → l + (a + 7) / 8 ≤ C ∧ a + 1 ≤ r :=
fun {m C L a l r T} cap low cut initial floor clock =>
  Decidable.byContradiction fun a_1 => reach._proof_1_1 cap low cut initial floor clock a_1
R3.space {C L a l r T : Nat} (cap : C + 2 ≤ L) (depth : l ≤ C) (floor : r + L ≤ l + T + 1)
  (clock : 8 * T ≤ 9 * r - a + 7) : a + 1 + 8 * (L - 2 - C) ≤ r ∧ a ≤ 9 * (r - 1) ∧ a + 9 ≤ 9 * r
R3.force {C L a l r T b : Nat} (cap : C + 2 ≤ L) (depth : l ≤ C) (floor : r + L ≤ l + T + 1)
  (clock : 8 * T ≤ 9 * r - a + 7) (firstNine : b ≤ 2) (sameEnd : a + 9 = 9 * r → T = b)
  (restart : 1 < r → a ≤ 9 * (r - 1) → l + b - 1 ≤ C → False) : l = C ∧ b = 2
'R3.reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'R3.space' depends on axioms: [propext, Classical.choice, Quot.sound]
'R3.force' depends on axioms: [propext, Classical.choice, Quot.sound]
````

<a id="out-6"></a>
## second.log

````text
[No output recorded]
````

<a id="out-7"></a>
## tested.txt

````text
2700 [250, 250] 266 0000010011101 0101001101 [0, 0, 0, 0, 0, 0, 0, 0] 258
2701 [0, 0] 266 0000010011101 0101001101 [0, 0, 0, 266, 266, 266, 266, 266] 258
2702 [1, 249] 266 0000010011101 0101001101 [0, 21, 61, 93, 98, 100, 157, 191] 258
2703 [90, 175] 266 0000010011101 0101001101 [0, 6, 105, 125, 129, 162, 225, 239] 258
2704 [125, 125] 266 0000010011101 0101001101 [0, 24, 34, 68, 139, 143, 167, 182] 258
2705 [3, 181] 266 0000010011101 0101001101 [0, 12, 78, 167, 171, 177, 230, 244] 258
2710 [140, 189] 266 0000010011101 0101001101 [0, 0, 0, 0, 0, 0, 0, 0] 258
2711 [5, 240] 266 0000010011101 0101001101 [0, 0, 0, 266, 266, 266, 266, 266] 258
2712 [71, 202] 266 0000010011101 0101001101 [0, 15, 57, 60, 109, 111, 131, 178] 258
2713 [13, 93] 266 0000010011101 0101001101 [0, 37, 38, 90, 117, 134, 187, 217] 258
2714 [14, 68] 266 0000010011101 0101001101 [0, 16, 42, 61, 71, 143, 156, 202] 258
2715 [138, 202] 266 0000010011101 0101001101 [0, 43, 120, 133, 163, 167, 192, 230] 258
2716 [160, 240] 266 0000010011101 0101001101 [0, 25, 34, 103, 163, 217, 223, 242] 258
2717 [167, 243] 266 0000010011101 0101001101 [0, 2, 3, 30, 60, 153, 194, 263] 258
2718 [29, 161] 266 0000010011101 0101001101 [0, 93, 107, 131, 161, 217, 233, 243] 258
2719 [92, 128] 266 0000010011101 0101001101 [0, 4, 49, 103, 104, 196, 236, 252] 258
2720 [188, 230] 266 0000010011101 0101001101 [0, 0, 0, 0, 0, 0, 0, 0] 258
2721 [9, 104] 266 0000010011101 0101001101 [0, 0, 0, 266, 266, 266, 266, 266] 258
2722 [177, 229] 266 0000010011101 0101001101 [0, 6, 18, 21, 69, 111, 197, 252] 258
2723 [14, 190] 266 0000010011101 0101001101 [0, 90, 123, 173, 185, 204, 226, 265] 258
2724 [164, 167] 266 0000010011101 0101001101 [0, 2, 29, 32, 107, 149, 194, 264] 258
2725 [236, 250] 266 0000010011101 0101001101 [0, 15, 79, 103, 121, 188, 193, 259] 258
2726 [98, 122] 266 0000010011101 0101001101 [0, 29, 52, 70, 70, 184, 212, 222] 258
2727 [81, 149] 266 0000010011101 0101001101 [0, 13, 35, 40, 182, 189, 219, 252] 258
2728 [109, 233] 266 0000010011101 0101001101 [0, 8, 34, 39, 74, 114, 205, 248] 258
2729 [223, 245] 266 0000010011101 0101001101 [0, 93, 119, 167, 189, 192, 209, 248] 258
2730 [123, 174] 266 0000010011101 0101001101 [0, 0, 0, 0, 0, 0, 0, 0] 258
2731 [78, 217] 266 0000010011101 0101001101 [0, 0, 0, 266, 266, 266, 266, 266] 258
2732 [123, 178] 266 0000010011101 0101001101 [0, 63, 78, 109, 110, 120, 133, 217] 258
2733 [52, 202] 266 0000010011101 0101001101 [0, 71, 111, 112, 126, 154, 196, 233] 258
2734 [3, 6] 266 0000010011101 0101001101 [0, 10, 55, 64, 116, 122, 128, 238] 258
2735 [156, 229] 266 0000010011101 0101001101 [0, 0, 8, 97, 162, 174, 240, 263] 258
2736 [173, 203] 266 0000010011101 0101001101 [0, 104, 143, 213, 238, 239, 241, 243] 258
2737 [5, 247] 266 0000010011101 0101001101 [0, 11, 48, 49, 117, 215, 219, 231] 258
2738 [24, 63] 266 0000010011101 0101001101 [0, 13, 28, 38, 56, 125, 128, 128] 258
2739 [145, 240] 266 0000010011101 0101001101 [0, 14, 54, 101, 127, 196, 206, 231] 258
2740 [4, 123] 266 0000010011101 0101001101 [0, 0, 0, 0, 0, 0, 0, 0] 258
2741 [220, 244] 266 0000010011101 0101001101 [0, 0, 0, 266, 266, 266, 266, 266] 258
2742 [65, 122] 266 0000010011101 0101001101 [0, 53, 80, 84, 90, 100, 173, 177] 258
2743 [89, 112] 266 0000010011101 0101001101 [0, 70, 107, 126, 135, 135, 208, 209] 258
2744 [142, 238] 266 0000010011101 0101001101 [0, 8, 47, 89, 156, 187, 205, 249] 258
2745 [5, 80] 266 0000010011101 0101001101 [0, 2, 78, 116, 126, 141, 170, 196] 258
2746 [153, 241] 266 0000010011101 0101001101 [0, 19, 49, 55, 79, 92, 195, 196] 258
2747 [73, 155] 266 0000010011101 0101001101 [0, 19, 32, 91, 156, 178, 214, 261] 258
2748 [163, 249] 266 0000010011101 0101001101 [0, 37, 75, 136, 148, 244, 247, 250] 258
2749 [197, 210] 266 0000010011101 0101001101 [0, 12, 65, 90, 120, 135, 145, 250] 258
2750 [131, 179] 266 0000010011101 0101001101 [0, 0, 0, 0, 0, 0, 0, 0] 258
2751 [110, 205] 266 0000010011101 0101001101 [0, 0, 0, 266, 266, 266, 266, 266] 258
2752 [47, 161] 266 0000010011101 0101001101 [0, 37, 90, 123, 152, 199, 200, 263] 258
2753 [237, 249] 266 0000010011101 0101001101 [0, 40, 99, 132, 144, 216, 231, 249] 258
2754 [160, 195] 266 0000010011101 0101001101 [0, 82, 87, 122, 129, 141, 177, 235] 258
2755 [17, 94] 266 0000010011101 0101001101 [0, 31, 36, 77, 118, 127, 142, 191] 258
2756 [92, 200] 266 0000010011101 0101001101 [0, 22, 83, 126, 144, 193, 194, 250] 258
2757 [2, 215] 266 0000010011101 0101001101 [0, 72, 94, 98, 102, 172, 258, 265] 258
2758 [105, 244] 266 0000010011101 0101001101 [0, 36, 138, 160, 167, 237, 247, 255] 258
2759 [76, 94] 266 0000010011101 0101001101 [0, 3, 24, 37, 41, 160, 172, 266] 258
2760 [123, 149] 266 0000010011101 0101001101 [0, 0, 0, 0, 0, 0, 0, 0] 258
2761 [72, 156] 266 0000010011101 0101001101 [0, 0, 0, 266, 266, 266, 266, 266] 258
2762 [134, 240] 266 0000010011101 0101001101 [0, 27, 28, 57, 172, 181, 202, 250] 258
2763 [24, 181] 266 0000010011101 0101001101 [0, 8, 71, 91, 93, 204, 232, 263] 258
2764 [9, 113] 266 0000010011101 0101001101 [0, 18, 36, 39, 131, 176, 185, 198] 258
2765 [216, 229] 266 0000010011101 0101001101 [0, 15, 115, 150, 150, 153, 163, 193] 258
2766 [6, 59] 266 0000010011101 0101001101 [0, 19, 25, 58, 151, 162, 180, 210] 258
2767 [49, 134] 266 0000010011101 0101001101 [0, 30, 40, 56, 142, 183, 235, 263] 258
2768 [68, 244] 266 0000010011101 0101001101 [0, 51, 84, 124, 126, 153, 155, 249] 258
2769 [193, 246] 266 0000010011101 0101001101 [0, 33, 38, 86, 92, 112, 132, 200] 258
real 7.81
user 7.73
sys 0.06
````

<a id="out-8"></a>
## third.log

````text
[No output recorded]
````

<a id="out-9"></a>
## turn1.log

````text
<stdin>:37:7: error: unknown tactic
<stdin>:36:39: error: unsolved goals
L C k : Nat
s : Display
ok : Display → Prop
cap : C + 2 ≤ L
earliest : First ok s
drop : Drop ok C k
sk : k < s.stop
sd : s.stop ≤ s.depth
dc : s.depth ≤ C
cost : s.starts ≤ 2
price : s.stop = k + 1 → k + L ≤ s.depth + s.starts
a : ¬s.stop = k + 1
⊢ C + 1 < s.depth + s.starts
<stdin>:36:2: error: unsolved goals
case neg
L C k : Nat
s : Display
ok : Display → Prop
cap : C + 2 ≤ L
earliest : First ok s
drop : Drop ok C k
sk : k < s.stop
sd : s.stop ≤ s.depth
dc : s.depth ≤ C
cost : s.starts ≤ 2
price : s.stop = k + 1 → k + L ≤ s.depth + s.starts
a : ¬s.stop = k + 1
h : C + 1 < s.depth + s.starts
⊢ s.depth = C ∧ s.starts = 2
'Cut.nCuts' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Cut.noHole' depends on axioms: [propext, Quot.sound]
'Cut.turn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cut.vertical' depends on axioms: [propext, Quot.sound]
'Cut.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cut.allWindows' depends on axioms: [propext, Quot.sound]
````

<a id="out-10"></a>
## turn2.log

````text
'Cut.nCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cut.noHole' depends on axioms: [propext, Quot.sound]
'Cut.turn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cut.vertical' depends on axioms: [propext, Quot.sound]
'Cut.rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cut.allWindows' depends on axioms: [propext, Quot.sound]
````

<a id="out-11"></a>
## wheel.txt

````text
nodes 135706 hole 000001001101
round 1 selected 259 old [(0, 0)]
round 2 selected 259 old [(7, 0)]
round 3 selected 259 old [(6, 0)]
round 4 selected 259 old [(5, 0)]
round 5 selected 259 old [(4, 0)]
round 6 selected 259 old [(3, 0)]
round 7 selected 259 old [(2, 0)]
round 8 selected 259 old [(1, 0)]
round 9 selected 259 old [(0, 0)]
real 9/4 endpoint and square, wrong rotation separated
cut 0 argument 0 operator histories 259 1 33
cut 1 argument 7 operator histories 259 1 33
cut 2 argument 6 operator histories 259 1 33
cut 3 argument 5 operator histories 259 1 33
cut 4 argument 4 operator histories 259 1 33
cut 5 argument 3 operator histories 259 1 33
cut 6 argument 2 operator histories 259 1 33
cut 7 argument 1 operator histories 259 1 33
cut 8 argument 0 operator histories 259 1 33
real 26.32
user 25.91
sys 0.23
````
