# Prefix.lean

Historical Lean input for hourly/20261227-0121/anchor. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace H27Prefix

-- Data for a specified witness among shortest x readings. 'opens' counts
-- the chosen starts through the first j prescribed blocks, prior to completion.
structure Witness where
  stop : Nat
  opens : Nat → Nat

-- Truncating at j matched sites gives a reading of x of depth l. If l=h,
-- that same marked rectangle provides a shorter switch witness.
def Shift (valid : Witness → Prop) (h : Nat) : Prop :=
  ∀ s, valid s → ∀ j, 1 ≤ j → j < s.stop →
    ∃ l, h ≤ l ∧ l + j = h + s.opens j ∧
      (l = h → ∃ z, valid z ∧ z.stop = s.stop-j)

theorem earliest {valid : Witness → Prop} {h : Nat} (s : Witness)
    (hs : valid s) (minimal : ∀ z, valid z → s.stop ≤ z.stop)
    (shift : Shift valid h) :
    ∀ j, 1 ≤ j → j < s.stop → j + 1 ≤ s.opens j := by
  intro j hj hr
  obtain ⟨l,hl,e,reduce⟩ := shift s hs j hj hr
  by_cases eq : l = h
  · obtain ⟨z,hz,stop⟩ := reduce eq
    have := minimal z hz
    omega
  · omega

-- At p=9, all of the first eight block endpoints have exactly one excess
-- start. No slack in the first block precedes or follows its second start.
theorem nine {s : Witness} (large : 8 < s.stop)
    (strict : ∀ j, 1 ≤ j → j < s.stop → j + 1 ≤ s.opens j)
    (serial : ∀ j, 8*s.opens j ≤ 9*j+7) :
    ∀ j, 1 ≤ j → j ≤ 8 → s.opens j = j+1 := by
  intro j hj hj'
  have := strict j hj (by omega)
  have := serial j
  omega

theorem noIdle {steps : List Bool}
    (length : steps.length = 9)
    (fire : 9 ≤ (steps.filter id).length) : ∀ b ∈ steps, b = true := by
  have pure := List.length_filter_le id steps
  have eq : (steps.filter id).length = steps.length := by omega
  have incl := List.filter_sublist (p:=id) (l:=steps)
  have back : steps.filter id = steps := incl.eq_of_length eq
  intro b hb
  rw [← back] at hb
  exact (List.mem_filter.mp hb).2

#print axioms earliest
#print axioms nine
#print axioms noIdle
end H27Prefix

```
