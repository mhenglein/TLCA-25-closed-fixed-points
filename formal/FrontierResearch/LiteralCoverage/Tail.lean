import FrontierResearch.LiteralCoverage.Range
import FrontierResearch.LiteralCoverage.Forks

/-! Removing any prescribed finite prefix leaves literal coverage. -/
namespace FrontierResearch.LiteralCoverage.Tail
open T Stages Directed.Project DiagonalTest.Steps
open Injective (box boxCongr)
open OpenLabels.Wait (slotZero)
open ZeroReturn.Sequence Exact Diagonal
set_option autoImplicit false
variable {w : Nat → Closed} {c : Stages.Data} {X Y Z : Closed}

def skip (c : Stages.Data) (n : Nat) : Stages.Data := { c with t := index c n }

theorem advance (n k : Nat) : index (skip c n) k = index c (n+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [index, Nat.add_succ, index, ih]; rfl

theorem past (n : Nat) (M : Closed) :
    End (skip c n) M ↔ ∃ k ≥ n, M = entry c k ∨ M = twice c k := by
  constructor
  · rintro ⟨k,e⟩
    refine ⟨n+k,by omega,?_⟩
    unfold entry twice at *
    rw [advance] at e
    exact e
  · rintro ⟨k,l,e⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    refine ⟨j,?_⟩
    unfold entry twice at *
    rw [advance]
    exact e

def same (M R : Closed) := Beta M (box (unpackAt R) (unpackAt R))

theorem rare (u : Universal w) (M : Closed) : ∃ b, ∀ i ≥ b, ¬ same M (w i) := by
  by_cases h : ∃ j, same M (w j)
  · obtain ⟨j,t⟩ := h
    refine ⟨j+1,?_⟩
    intro i l r
    have a := u.1 i
    have b := u.1 j
    have e := (Injective.project (r.symm.trans t)).1
    have f := (cancelBoth (slotZero (slotZero (slotZero a _) _) _)
      (slotZero (slotZero (slotZero b _) _) _) e).1
    have g := (cancelBoth (slotZero (slotZero a _) _) (slotZero (slotZero b _) _) f).1
    have v := (cancelBoth (slotZero a _) (slotZero b _) g).1
    have q := (cancelBoth a b v).1
    have p := u.2.1 i j (.inl (ZeroReturn.Probes.cong q))
    omega
  · exact ⟨0,fun i _ v => h ⟨i,v⟩⟩

theorem early (c : Stages.Data) (u : Universal w) (n : Nat) :
    ∃ b, ∀ i ≥ b, ∀ k < n, ¬ same (entry c k) (w i) ∧ ¬ same (twice c k) (w i) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,f⟩ := rare u (entry c n)
    obtain ⟨d,g⟩ := rare u (twice c n)
    refine ⟨a+b+d,?_⟩
    intro i l k m
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ m) with p|rfl
    · exact h _ (by omega) _ p
    exact ⟨f _ (by omega),g _ (by omega)⟩

theorem every (h : Diagonal c) (n : Nat) (W : Closed) : Printed (skip c n) W := by
  obtain ⟨w,u⟩ := sequence
  obtain ⟨b,p⟩ := early c u n
  have t (j : Nat) : ∃ i ≥ j, ∃ V, Red (unpackAt (w i)) V ∧ Printed (skip c n) V := by
    let i := j+b
    obtain ⟨Y,r,M,⟨k,e⟩,s⟩ := zeroPrinted h (zeroAt (u.1 i))
    have key : same M (w i) := s.sound.trans (boxCongr r.sound.symm r.sound.symm)
    have l : n ≤ k := by
      apply Nat.le_of_not_gt
      intro d
      obtain ⟨a,f⟩ := p i (by unfold i; omega) k d
      rcases e with rfl|rfl
      · exact a key
      · exact f key
    exact ⟨i,by unfold i; omega,Y,r,M,(past n M).mpr ⟨k,l,e⟩,s⟩
  obtain ⟨_,⟨M,e,r⟩,q⟩ := Range.unbounded u (search _) t W
  exact ⟨M,e,r.trans (Forks.splitBox q q)⟩

theorem late (h : Diagonal c) (n : Nat) (p : Red X Y) (q : Red X Z) :
    ∃ k ≥ n, Red (entry c k) (box Y Z) ∨ Red (twice c k) (box Y Z) := by
  obtain ⟨M,e,r⟩ := every h n X
  obtain ⟨k,l,rfl|rfl⟩ := (past n M).mp e
  · exact ⟨k,l,.inl (r.trans (Forks.splitBox p q))⟩
  · exact ⟨k,l,.inr (r.trans (Forks.splitBox p q))⟩

end FrontierResearch.LiteralCoverage.Tail
