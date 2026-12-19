# Checks for transfers across prints

19 December 2026 · [Argument](../notes/return-across-prints.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7862891563) · Base `4c04bbf207bde82aa33280f4790f3a4f148dbbf2`

## Mathematical review

The questions were whether a transfer preserves the **same** infinite route, whether recurring within a bounded range forces actual repetition, and whether the ordered-history bound can be used on a whole cycle.

* **Origin and alignment.** A new root back child initially holds a back print at address zero. Expanding once by a front there places that original token in its child. Expanding instead by a back there puts a new address-one back in the child. These trees have the same shape. The payloads all represent S at these changed positions and can be joined. An unlabelled presentation, even with the same old token at the root, would allow two readings of the child. The argument fixes the right arm, compares through a common labelled extension and uses the original token at every stage in the sorting. An independent review supplied this counterexample and checked the order of the blocks.
* **Early or already exposed.** A prescription must include every wrapper in the completed field, including ones newly born in projecting the paths. At a miss, replay exterior blocks with the original payload reductions already taken. Old payload work stays inside its wrapper. The selected fresh payload follows the same path. Thus the bound at an absent choice concerns the next actual instruction in the itinerary. The estimate uses zero-loss descents at present choices, with the normalization allowance just once at the miss.
* **Normalization and endpoint counts.** The two independent checks treated the decoder and terminal estimates separately. The decoder needs the additive labels on the box square and restoration at the blocked generation. For the number of affected sites, the additive labels can travel alongside the bracket colours in both rectangles of [Terminal forks](../notes/terminal-forks.md). The restriction within the old wrapper at each prescribed opening identifies the actual tail. In (7) count from the early input W along its particular path to Z. A different reduction to the same unlabelled Z is insufficient. Extending a shallow display to k+1 is necessary when k ≥ d.
* **Finite trees.** The test for a low state only needs its next d transfers. A miss among d consecutive field choices gives a strictly smaller value in time because the first approval after the miss finishes the very transfer containing it. The review of the suffix minimum argument led to this finite version. Even if the trigger after a miss has an enormous decoding time, (3) bounds the next value. The tree folds each reached decoder into the following field. No branch needs an infinite sequence of steps with no choices.
* **Periodic routes.** Independent review confirmed the length-ℓ shift and the bound in (6). To compare one fixed route, testing the last early spelling suffices. An earlier hit can represent a different route. The comparison with its image under the loop is essential. Compose only with the actual closing transport or on the very same spelling. The composition must give an actual map on terminal routes.
* **Tests outside the rule.** The example with one unconditional seed in [Meeting prefix §5](../notes/meeting-prefix.md#5-a-late-split-with-just-one-unfiltered-seed) can stop making transfers at that seed. The large forks in [Instruction order §6](../notes/instruction-order.md#6-one-comparison-giving-large-alternatives-without-an-unfiltered-seed) have a different normal code. Neither example supplies the route needed for (7) at an infinite series of rises in this schedule.

## Numerical replay

Can a path satisfy the two inequalities in (2) indefinitely while respecting all its quotas? The check proves a finite horizon given the padding condition. It also tests the delay to a local minimum and the numerical implications of the endpoint estimate. All variables in this check are natural numbers. The lower bound on the arrival value in `cap` follows from (8), monotonicity of the padding and the definition of the visit value.

* `transfer` gives (9) from (2). `wide` uses E = D′ and verifies both the local split condition and the doubled form of (7).
* `nearLow` gives the delay in §4 with the triangular number defined recursively. The tree argument and counting visits using this delay are ordinary proofs.
* `excess` counts previous nondecreasing departures at each address. Under `step` and `cap` there is a departure **before** the horizon from an address below m with at least its quota of previous such departures. This implies the stated excess. No global upper bound on the addresses or the values is assumed.

Use the pinned toolchain from `formal/`. This is a focused check through stdin. The definitions of λ-terms, β-reduction, labelled transport, program installation and correspondence to the numerical estimates are outside this replay.

```sh
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/return-across-prints.md | LEAN_NUM_THREADS=1 lake env lean --stdin
```

```text
'Returns.wide' depends on axioms: [propext, Classical.choice, Quot.sound]
'Returns.nearLow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Returns.transfer' depends on axioms: [propext, Quot.sound]
'Returns.excess' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```lean
import Std

namespace Returns

def visits (addr val : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => visits addr val n i +
      if i = addr n ∧ val n ≤ val (n+1) then 1 else 0

def reserve (c r : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => reserve c r n * c n ^ r n

theorem positive {c : Nat → Nat} (hc : ∀ i, 2 ≤ c i) (r : Nat → Nat)
    (m : Nat) : 0 < reserve c r m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    exact Nat.mul_pos ih (Nat.pow_pos (by have := hc m; omega))

theorem agree {c r s : Nat → Nat} {m : Nat}
    (h : ∀ j, j < m → r j = s j) : reserve c r m = reserve c s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reserve, reserve, ih (fun j hj => h j (by omega)), h m (by omega)]

theorem spend {c r s : Nat → Nat} {i m : Nat} (hi : i < m)
    (h : ∀ j, r j = s j + if j = i then 1 else 0) :
    reserve c r m = c i * reserve c s m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [reserve, reserve]
    by_cases e : m = i
    · subst m
      have he : reserve c r i = reserve c s i :=
        agree (fun j hj => by rw [h, if_neg (by omega), Nat.add_zero])
      rw [he, h, if_pos rfl, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ (c i)]
    · rw [ih (by omega), h, if_neg e, Nat.add_zero, Nat.mul_assoc]

theorem transfer {A B d N k E : Nat}
    (a : 1 ≤ A) (b : B ≤ N) (k₀ : k+1 ≤ 2*(d+B))
    (bound : E + 5 ≤ d+(A-1)*(k+1)) :
    E + 1 < (2*A)*((N+d)+1) := by
  have e := Nat.mul_le_mul_left (A-1) (show k+1 ≤ (N+d)*2 by omega)
  rw [← Nat.mul_assoc, Nat.sub_mul A 1 (N+d), Nat.one_mul] at e
  rw [Nat.mul_succ, Nat.mul_comm 2 A, Nat.mul_right_comm A 2]
  have e' := Nat.mul_le_mul_right (N+d) a
  rw [Nat.one_mul] at e'
  omega

theorem wide {A B d N k E s f : Nat}
    (cap : k+1 ≤ 2*(d+B)) (pad : 2*B ≤ N)
    (cost : E+5 ≤ d+(A-1)*(k+1)) (rise : N+d ≤ E)
    (late : (A-1)*(f+1) < N)
    (fork : E+5 ≤ (d-(k+1))+s+4) :
    f < k ∧ N+1+min d (k+1) ≤ s ∧ N+k+3 ≤ 2*s := by
  constructor
  · apply Nat.lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_left (A-1) (show k+1 ≤ f+1 by omega)
    omega
  · omega

def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

theorem nearLow (v d : Nat → Nat) (bound : ∀ n, d n ≤ v n)
    (L t : Nat) (start : v t ≤ L) :
    ∃ s, t ≤ s ∧ s ≤ t + triangular L ∧ v s ≤ L ∧
       ∀ u, s < u → u ≤ s + d s → v s ≤ v u := by
  induction L generalizing t with
  | zero => exact ⟨t, by omega, by omega, start, fun u _ _ => by omega⟩
  | succ L ih =>
    by_cases h : ∃ u, t < u ∧ u ≤ t + d t ∧ v u < v t
    · obtain ⟨u, h₁, h₂, h₃⟩ := h
      obtain ⟨s, hs, ts, vs, lo⟩ := ih u (by omega)
      have := bound t
      rw [triangular]
      exact ⟨s, by omega, by omega, by omega, lo⟩
    · refine ⟨t, by omega, by omega, start, ?_⟩
      exact fun u hu eu => Nat.le_of_not_lt (fun lt => h ⟨u, hu, eu, lt⟩)

#print axioms wide
#print axioms nearLow

theorem excess (addr val c q : Nat → Nat) (m : Nat)
    (hc : ∀ i, 2 ≤ c i)
    (step : ∀ t, val (t+1) + 1 < c (addr t) * (val t + 1))
    (cap : ∀ t, m ≤ addr t → (val 0 + 1) * reserve c q m < val t) :
    ∃ t, t < (val 0 + 1) * reserve c q m ∧ addr t < m ∧
      val t ≤ val (t+1) ∧ q (addr t) ≤ visits addr val t (addr t) := by
  let R := fun t i => q i - visits addr val t i
  let U := (val 0 + 1) * reserve c q m
  apply Classical.byContradiction
  intro no
  have inv : ∀ t, t ≤ U → t + (val t + 1) * reserve c (R t) m ≤ U := by
    intro t
    induction t with
    | zero => intro _; simp [R, visits, U]
    | succ t ih =>
      intro ht
      have prev := ih (by omega)
      have pos := positive hc (R t) m
      have idx : addr t < m := by
        apply Nat.lt_of_not_ge
        intro e
        have big : U < val t := cap t e
        have hl := Nat.mul_le_mul_left (val t + 1) (show 1 ≤ reserve c (R t) m from pos)
        rw [Nat.mul_one] at hl
        omega
      suffices (val (t+1) + 1) * reserve c (R (t+1)) m <
          (val t + 1) * reserve c (R t) m by omega
      by_cases up : val t ≤ val (t+1)
      · have rem : visits addr val t (addr t) < q (addr t) := by
          apply Nat.lt_of_not_ge
          intro e
          exact no ⟨t, ht, idx, up, e⟩
        have paid : reserve c (R t) m = c (addr t) * reserve c (R (t+1)) m := by
          apply spend idx
          intro j
          by_cases hj : j = addr t
          · subst j
            simp only [R, visits, true_and, up, if_true]
            omega
          · simp [R, visits, hj]
        rw [paid, ← Nat.mul_assoc, Nat.mul_comm (val t + 1)]
        exact Nat.mul_lt_mul_of_pos_right (step t) (positive hc _ _)
      · have same : R (t+1) = R t := by funext j; simp [R, visits, up]
        rw [same]
        exact Nat.mul_lt_mul_of_pos_right (by omega) pos
  have h := inv U (Nat.le_refl _)
  have p : 0 < (val U + 1) * reserve c (R U) m :=
    Nat.mul_pos (Nat.succ_pos _) (positive hc _ _)
  exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right p) h

#print axioms transfer
#print axioms excess
end Returns
```
