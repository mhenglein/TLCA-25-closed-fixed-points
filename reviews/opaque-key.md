# Review of the stored label control

16 December 2026 · [Argument](../notes/opaque-key.md) · [Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7767708768) · base 40aaf0379784e929b05fa48fcde7496e03fa9035

## Scope and independent checks

The intended falsifier was a label carried under a movable binder. It works. Reversing the key extension blocks a label at the **old rigid word**. The register keeps a label with its own bound key, so the old word never enters it. No proof of separation for a new operator using the reversed key is claimed. For the unkeyed example the identification of Vⱼ with S is by the existing instruction for open choices. All constants in push are held fixed when proving the equation with f free.

An independent reader checked the induction on common reducts, including pending abstractions. A second checked the keyed version and the freedom to rename external arguments. One needs the actual wrapper a X and the absence of its local a in X. Simply comparing normalized lists or selecting a preferred order of reduction would not cover arbitrary joins. The old slot survives in every partial field and the same analysis works after additional splits. A further review checked both shift indices and the height argument.

The [stronger claim about additional hosts](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7767554859) failed. A reader first found a different spelling using one field to shift and the other to exit, sufficient for one overlap. The two-slot construction in the note gives full coverage on both fields by changing the expansion used at the final level. We checked both orientations and the requirement Q(W) = S. It uses the relative heights for a third class and the actual display depths for P. The proposed no-overlap argument would have equated an old wrapper with the other side's old wrapper even in the presence of an additional marked auxiliary slot. This inference is valid for the two indexed V terms and fails with the new spelling. The defect and its effect on the stronger claim were reported on the issue.

The proof is ordinary and conditional on the specified earlier results. It limits the use of [the occurrence obstruction](../notes/masked-returns.md). In particular a claimed upper bound requires more than an exclusion of the inherited paths, since S has one.

## Finite controls

Use Python 3.12.4 at the checkout root. There are no random seeds or external packages.

```sh
python3.12 experiments/opaque-key/trace.py | diff - results/opaque-key/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace,opaque-key/trace}.py results/opaque-key/check.json
```

The [trace](../experiments/opaque-key/trace.py) uses simple boxes λa.a x in place of the large fields for the register. It tests every 0 ≤ i < j ≤ 5 at exposed depths 0 through 4, for 75 comparisons, choosing alternate fields. Expand the earlier register by the two-call shared generator until the underlying terms are identical. The two field marks stay at different positions. The fresh pair of labels in the later entry has one common binder origin on the earlier side. Separate constant-print generators check six instances of the two field orientations on K, Ω and a free variable. One contraction supplies the new key d c to a field under a movable binder. The [result](../results/opaque-key/check.json) totals 405 contractions tracked using ordered histories, with the ordinary steps replayed on indices and by fresh-name substitution. No universal program is run. The agreement of history origins is checked against the explicit expected positions, without a second implementation of label propagation.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  labelled-cut/trace.py
e0f9f771f1c5758cc9efbd537c4471e635db9740b65d691be3043efb7ff3fb47  opaque-key/trace.py
8a833991b7a0af883dec02d12b9ff9cc917d16424c43fe0c97c4e36ac77d46b7  check.json
```

## Focused Lean check

The questions were whether strict endpoint descent suffices, whether the two-slot offset closes for every n and whether the phase rotation really contradicts the height inequality. Run in `formal/` via `LEAN_NUM_THREADS=1 lake env lean --stdin` on Lean 4.33.1. Here hit m i j denotes an overlap with endpoint size m and C n i the comparison of Vₙ with Q on the i-th register. The first result used no axioms. The other two used propext and Quot.sound. The β-calculus facts supplying the premises are not formalized.

```lean
import Std

theorem disjoint (hit : Nat → Nat → Nat → Prop)
    (down : ∀ m i j, i < j → hit m i j →
      ∃ k, k < m ∧ hit k (i+1) (j+1))
    (m i j : Nat) (lt : i < j) : ¬ hit m i j := by
  induction m using Nat.strongRecOn generalizing i j with
  | ind m ih =>
    intro h
    obtain ⟨k, km, h'⟩ := down m i j lt h
    exact ih k km _ _ (Nat.succ_lt_succ lt) h'

theorem covers (C : Nat → Nat → Prop)
    (exitCase : ∀ i, C i i)
    (bothFields : ∀ n i, C (n+1) (i+2) → C n i)
    (n i : Nat) (le : i ≤ n) : C n i := by
  suffices ∀ k j, C (j+k) j by
    simpa [Nat.add_sub_of_le le] using this (n-i) i
  intro k
  induction k with
  | zero => exact exitCase
  | succ k ih =>
    intro j
    apply bothFields
    rw [show j + k.succ + 1 = j+2+k by omega]
    exact ih (j+2)

theorem noHeights (d : Nat → Int) (fall : ∀ k, d (k+1) < d k)
    (m : Nat) (hm : 0 < m) : d m ≠ d 0 := by
  have bound (k : Nat) : d k + k ≤ d 0 := by
    induction k with
    | zero => simp
    | succ k ih => have h := fall k; omega
  have h := bound m
  omega
#print axioms disjoint
#print axioms covers
#print axioms noHeights
```
