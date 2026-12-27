# Carry · Lean input

Finite-pool repetition given the stage laws. The interpretation of the fields is a separate argument. Passed with warnings treated as errors.

[Transcript](../../../results/wave27/bridge/Carry.txt) · [Replay](../README.md#replay) · SHA-256 `c83e3dffb01b2486e58298b07068d831fadbd5671e0b8c156e6b41cd08a65b99`

```lean
import Std

/- This checks the finite-orbit comparison in W27, without assuming eventual
   constancy of the stream of support sets. The web and the representation
   of the stages by lambda terms are supplied separately in the proof. -/
namespace HistoryCarry

variable {V : Type}

def steps (g : V → V) (x : V) : Nat → V
  | 0 => x
  | n+1 => g (steps g x n)

theorem loop (g : V → V) (x : V) (n : Nat) (pool : List V)
    (bound : pool.length ≤ n)
    (inside : ∀ i, steps g x i ∈ pool) :
    ∃ r : Nat, 0 < r ∧ steps g x n = steps g x (n+r) := by
  have rep : ∃ i j, i < j ∧ j ≤ n ∧ steps g x i = steps g x j := by
    apply Classical.byContradiction
    intro no
    have nd : ∀ l : List Nat, l.Nodup → (∀ i ∈ l, i ≤ n) →
        (l.map (steps g x)).Nodup := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        intro h s
        obtain ⟨nm,ht⟩ := List.nodup_cons.mp h
        have ha := s a (by simp)
        apply List.nodup_cons.mpr
        refine ⟨?_,ih ht (fun i hi => s i (by simp [hi]))⟩
        intro bad
        obtain ⟨b,hb,eq⟩ := List.mem_map.mp bad
        have le := s b (by simp [hb])
        have ne : a ≠ b := fun e => nm (e.symm ▸ hb)
        by_cases k : b < a
        · exact no ⟨b,a,k,ha,eq⟩
        · exact no ⟨a,b,by omega,le,eq.symm⟩
    have d := nd (List.range (n+1)) List.nodup_range
      (fun i h => Nat.le_of_lt_succ (List.mem_range.mp h))
    have len := d.length_le_of_subset (l₂ := pool) (by
      intro v hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      exact inside i)
    simp only [List.length_map,List.length_range] at len
    omega
  obtain ⟨i,j,h,b,e⟩ := rep
  have move (t : Nat) : steps g x (i+t) = steps g x (j+t) := by
    induction t with
    | zero => exact e
    | succ t ih => exact congrArg g ih
  refine ⟨j-i,by omega,?_⟩
  have q := move (n-i)
  rwa [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega] at q

-- Coordinates begin at any starting depth s. An input x below M is
-- represented by 'fits'. J and H are the two selector operations.
structure Stage (V : Type) where
  le : V → V → Prop
  trans : ∀ {x y z}, le x y → le y z → le x z
  app : V → V → V
  mono : ∀ {x y z w}, le x y → le z w → le (app x z) (app y w)
  f : V → V
  fm : ∀ {x y}, le x y → le (f x) (f y)
  J : V
  H : V
  T : Nat → V
  M : Nat → V
  C : Nat → V
  W : V
  ordinary : ∀ n x, app (C n) x =
    f (app (app (steps (fun v => app v (T n)) x n) J)
           (app (steps (fun v => app v (T n)) x n) H))
  first : ∀ n, app (steps (fun v => app v (T n)) (M n) n) J = C (n+1)
  second : ∀ n, app (steps (fun v => app v (T n)) (M n) n) H = M (n+1)
  extra : ∀ n r, 0 < r → ∀ y, app (app (steps (fun v => app v (T n)) (M n) (n+r)) J) y = W
  refl : ∀ x, le x x

namespace Stage
variable (s : Stage V)
def useT (n : Nat) (x : V) := steps (fun v => s.app v (s.T n)) x
def next (n : Nat) (x : V) := s.app (s.useT n x n) s.H
def orbit (pool : List V) := ∀ v ∈ pool, ∀ w, s.app v w ∈ pool

theorem smaller {x y : V} (b : s.le x y) (n i : Nat) :
    s.le (s.useT n x i) (s.useT n y i) := by
  induction i with
  | zero => exact b
  | succ i ih => exact s.mono ih (s.refl _)

theorem inside {pool : List V} (p : s.orbit pool) {x : V} (h : x ∈ pool) (n i : Nat) :
    s.useT n x i ∈ pool := by
  induction i with
  | zero => exact h
  | succ i ih => exact p _ ih _

-- The stronger quantitative bound: after k carried steps plus one
-- final application when the list is short enough, one iterate suffices.
theorem cut (pool : List V) (p : s.orbit pool) (k n : Nat)
    (size : pool.length ≤ n+k) (x : V) (small : s.le x (s.M n)) (mem : x ∈ pool) :
    s.le (s.app (s.C n) x) (steps s.f s.W (k+1)) := by
  induction k generalizing n x with
  | zero =>
    obtain ⟨r,hr,q⟩ := loop _ x n pool size (s.inside p mem n)
    change s.useT n x n = s.useT n x (n+r) at q
    rw [s.ordinary]
    apply s.fm
    let y := s.next n x
    have a := s.smaller small n (n+r)
    rw [← q] at a
    have t := s.mono (s.mono a (s.refl s.J)) (s.refl y)
    exact (s.extra n r hr y) ▸ t
  | succ k ih =>
    have u := s.smaller small n n
    have left := s.mono u (s.refl s.J)
    have right := s.mono u (s.refl s.H)
    unfold useT at left right
    rw [s.first] at left
    rw [s.second] at right
    have j := ih (n+1) (by omega) (s.next n x) right (p _ (s.inside p mem n n) s.H)
    rw [s.ordinary]
    exact s.fm (s.trans (s.mono left (s.refl _)) j)
end Stage

#print axioms loop
#print axioms Stage.cut
end HistoryCarry
```
