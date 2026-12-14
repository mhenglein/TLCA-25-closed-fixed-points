import FrontierResearch

/-! The slot numbered 0 is the operator. Slot j, for 1 ≤ j ≤ n, is
argument j. The newest lower bracket is at index zero. Each entry records
the number of the parameter and the height including that bracket. -/
namespace FrontierResearch.RotatingSeeds.Tracks
set_option autoImplicit false

structure Stamp where
  param : Nat
  height : Nat

def newAt (c t j : Nat) : Stamp := ⟨j, t+c+j⟩

structure Data where
  history : Nat → Nat → Nat → Stamp
  source : Nat → Nat → Option Nat

variable {n c : Nat} {w : Data}

/-- A new root mark at step t must have come with a copy of its
argument. Pre-existing roots have strictly earlier marks or padding. -/
def Roots (n c : Nat) (w : Data) :=
  ∀ t r, r ≤ n →
    (let s := w.history (t+1) r 0; s.height < t+c+s.param) ∨
    ∃ j, 1 ≤ j ∧ j ≤ n ∧ w.source t r = some j ∧
      w.history (t+1) r 0 = newAt c t j ∧
      ∀ k, w.history (t+1) r (k+1) = w.history t j k

/-- Read the first n entries in the operator row and one more.
The extra entry is needed to recover the last slot of the output. -/
structure Readout (n c : Nat) (w : Data) : Prop where
  first : ∀ t r, r < n → w.history (t+1+r) 0 r = ⟨r+1,t+1+r+c⟩
  last : ∀ t, w.history (t+1+n) 0 n = ⟨1,t+c+1⟩

theorem copied (h : Roots n c w) {t r j : Nat} (b : r ≤ n)
    (e : w.history (t+1) r 0 = newAt c t j) :
    w.source t r = some j ∧ ∀ k, w.history (t+1) r (k+1) = w.history t j k := by
  rcases h t r b with old|⟨q,_,_,s,a,l⟩
  · simp [e,newAt] at old
  · have : q = j := congrArg Stamp.param (a.symm.trans e)
    subst q
    exact ⟨s,l⟩

theorem back (h : Roots n c w) (d : Readout n c w) (r : Nat) (b : r ≤ n) :
    ∀ t k, w.history (t+r) 0 (r+k) = w.history t r k := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro t k
    have g := ih (by omega)
    have e : w.history (t+1) r 0 = newAt c t (r+1) := by
      rw [← g (t+1) 0, Nat.add_zero r, d.first t r (by omega), newAt]
      congr 1
      omega
    rw [show t+(r+1) = t+1+r by omega, show r+1+k = r+(k+1) by omega,
        g, (copied h (by omega) e).2]

def turns (n r : Nat) := if r < n then r+1 else 1

theorem rotation (h : Roots n c w) (d : Readout n c w) (t r : Nat) (b : r ≤ n) :
    w.source t r = some (turns n r) := by
  apply (copied h b (t := t) (j := turns n r) ?_).1
  rw [← back h d r b (t+1) 0, Nat.add_zero r]
  unfold turns newAt
  split
  · rw [d.first _ _ (by omega)]
    congr 1
    omega
  · have : r = n := by omega
    subst r
    exact d.last t

end FrontierResearch.RotatingSeeds.Tracks
