# Visible.lean

Historical Lean input for hourly/20261227-0121/anchor. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace Visible
-- A witness has all compared sites present already at its own display.
structure W where
  stop : Nat
  depth : Nat
  starts : Nat → Nat

-- The shift only needs the original designated sites. New openings
-- contribute to length, but need not carry any of the witnesses' marks.
def ShiftAt (ok : W → Prop) (cap : Nat) : Prop :=
  ∀ s, ok s → ∀ j, 1 ≤ j → j < s.stop →
    ∀ l, l+j = s.depth+s.starts j → s.stop-j ≤ l → l ≤ cap →
      ∃ z, ok z ∧ z.stop ≤ s.stop-j ∧ z.depth = l

theorem early {ok : W → Prop} {cap : Nat} {s : W}
    (good : ok s) (visible : s.stop ≤ s.depth) (bounded : s.depth ≤ cap)
    (earliest : ∀ z, ok z → s.stop ≤ z.stop)
    (shift : ShiftAt ok cap) :
    ∀ j, 1 ≤ j → j < s.stop → j + 1 ≤ s.starts j := by
  intro j hj hr
  apply Nat.le_of_not_gt
  intro bad
  let l := s.depth + s.starts j - j
  obtain ⟨z,okz,hit,_⟩ := shift s good j hj hr l (by unfold l; omega)
    (by unfold l; omega) (by unfold l; omega)
  have := earliest z okz
  omega

theorem nine {s : W} {h i d : Nat}
    (budget : s.depth ≤ h + d + 1) (far : d + 2 ≤ i)
    (clock : ∀ j, 8*s.starts j ≤ 9*j+7)
    (print : h+i+1+s.stop ≤ s.depth + s.starts s.stop)
    (early' : ∀ j, 1 ≤ j → j < s.stop → j + 1 ≤ s.starts j) :
    8 < s.stop ∧ ∀ j, 1 ≤ j → j ≤ 8 → s.starts j = j+1 := by
  have large := clock s.stop
  constructor
  · omega
  · intro j hj ht
    have := early' j hj (by omega)
    have := clock j
    omega
#print axioms early
#print axioms nine
end Visible

```
