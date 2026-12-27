# Recorded observations

Historical outputs for coordinator/cuts-review. Failures, timeouts and exploratory runs are retained. The [archive guide](../../../../notes/2026-12-27-evidence/README.md) distinguishes replays from historical outputs.

<a id="out-1"></a>
## cut.log

````text
<stdin>:27:4: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  j ≥ 1
  i ≥ 0
  g ≥ 0
  g - 9*j ≤ -1
  g + 8*i - j ≤ 0
  0 ≤ f ≤ 2
  e ≥ 0
  8*e + g - 9*j ≤ 16
  d ≥ 0
  c ≥ 0
  c - d ≥ 1
  c - d - e + i + j ≤ -2
  c + i ≥ -2
where
 c := ↑C
 d := ↑l
 e := ↑T
 f := ↑b
 g := ↑a
 i := ↑(L - (2 + C))
 j := ↑(r - 1)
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
'R3.force' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
````

<a id="out-2"></a>
## cut2.log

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
