# Crossing.lean

Historical Lean input for hourly/20261227-0624/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Chrono
-- E d is the number of tracked activations through the first d blocks.
-- The target N d = 8*d + l may be met and subsequently lost.
theorem crossing (E : Nat → Nat) (j l : Nat) (start : E 0 < l)
    (last : 8*j+l ≤ E j) :
    ∃ d, 0<d ∧ d≤j ∧ E (d-1) < 8*(d-1)+l ∧
      ∀ a, d≤a → a≤j → 8*a+l ≤ E a := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 8*j+l ≤ E j
    · obtain ⟨d,h1,h2,h3,h4⟩ := ih h
      refine ⟨d,h1,by omega,h3,fun a low hi => ?_⟩
      by_cases endpt : a=j+1
      · rw [endpt]; exact last
      · exact h4 a low (by omega)
    · exact ⟨j+1,by omega,by omega,by simpa using Nat.lt_of_not_ge h,fun a low hi =>
        by have : a=j+1 := by omega
           rw [this]; exact last⟩

-- There are nine consecutive activations ending at the specified phase
-- in one block. The subsequent lower bounds hold simultaneously for every h.
theorem sustained {E : Nat → Nat} {j l p : Nat} (start : E 0 < l)
    (last : 8*j+l ≤ E j) (cap : ∀ i, i<j → E (i+1) ≤ E i+p) :
    ∃ d N, 0<d ∧ d≤j ∧ E (d-1)+9 ≤ N ∧ N ≤ E d ∧ N%8=l%8 ∧
      (∀ h, d+h ≤ j → N+8*h ≤ E (d+h)) ∧
      (p=9 → E d=N ∧ E d=E (d-1)+9 ∧
        (d<j → E d+8 ≤ E (d+1))) := by
  obtain ⟨d,pos,lim,pre,post⟩ := crossing E j l start last
  have cur := post d (Nat.le_refl _) lim
  have one := cap (d-1) (by omega)
  rw [Nat.sub_add_cancel pos] at one
  refine ⟨d, 8*d+l,pos,lim,by omega,cur,by omega,?_,?_⟩
  · intro h bound
    have := post (d+h) (by omega) bound
    omega
  · intro nine
    refine ⟨by omega,by omega,fun lt => ?_⟩
    have := post (d+1) (by omega) lt
    omega

-- Leave space at the end for w more blocks, and get many levels per residue.
theorem residue {s b w p j : Nat} {E : Nat → Nat}
    (cap : ∀ i, i<j → E (i+1) ≤ E i+p)
    (count : 8*(j+b) ≤ E j+7) (low : 1 ≤ s)
    (room : w*p+7+s ≤ 8*b) (zero : E 0=0) :
    ∃ d N, 0<d ∧ d+w≤j ∧ E (d-1)+9 ≤ N ∧ N ≤ E d ∧ N%8=s%8 ∧
      (∀ h, d+h ≤ j → N+8*h ≤ E (d+h)) ∧
      (p=9 → E d=N ∧ E d=E (d-1)+9 ∧
        (d<j → E d+8 ≤ E (d+1))) := by
  have bound : 8*j+s ≤ E j := by omega
  obtain ⟨d,hd,hj,hpre,hpost⟩ := crossing E j s (by omega) bound
  have step (i : Nat) (lim : j-w ≤ i) (hi : i ≤ j) : 8*i+s ≤ E i := by
    have diff : E j ≤ E i+(j-i)*p := by
      suffices h : ∀ k, i+k ≤ j → E (i+k) ≤ E i+k*p by
        have := h (j-i) (by omega)
        rw [Nat.add_sub_of_le hi] at this
        exact this
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro h
        have := cap (i+k) (by omega)
        have := ih (by omega)
        rw [Nat.succ_mul, ← Nat.add_assoc]
        omega
    have := Nat.mul_le_mul_right p (show j-i≤w by omega)
    omega
  have dl : d+w≤j := by
    apply Classical.byContradiction
    intro h
    have := step (d-1) (by omega) (by omega)
    omega
  have cur := hpost d (Nat.le_refl _) hj
  have one := cap (d-1) (by omega)
  rw [Nat.sub_add_cancel hd] at one
  refine ⟨d,8*d+s,hd,dl,by omega,cur,by omega,?_,?_⟩
  · intro h bound'
    have := hpost (d+h) (by omega) bound'
    omega
  · intro nine
    refine ⟨by omega,by omega,fun lt => ?_⟩
    have := hpost (d+1) (by omega) lt
    omega
#print axioms sustained
#print axioms residue
end Chrono

```
