import FrontierResearch.BareSeed.Growth
import FrontierResearch.BareSeed.Half

/-! A sequence of one root contraction per unary layer, with a counter
incremented at substitution sites, determines Curry's half at late layers. -/
namespace FrontierResearch.BareSeed.Trace
open Marks Marks.M Origin Growth Half
set_option autoImplicit false
variable {A : Type} {p : Nat → Call A} {f : A} {b : Nat}

theorem natural (p r : Call A) (h : Growth.next f p r) :
    sub (plug (plain p.arg)) (plain p.body) =
      T.app (T.var f) (T.app (plain (op r)) (plain r.arg)) := by
  rw [← eraseSlot, h]
  rfl

theorem same (s : ∀ j, Growth.next f (p j) (p (j+1)))
    (r : ∀ j, size (p (j+1)) = size (p j) + 1) :
    ∀ j, plain (p j).arg = plain (p 0).arg ∧
      records (size (p 0)) (plain (p 0).arg) (term (p j)) := by
  intro j
  induction j with
  | zero => exact ⟨rfl, start _ (Nat.le_refl _)⟩
  | succ i ih =>
    have z : top (p (i+1)).arg = size (p i) + 1 :=
      (maximal (s (i+1)) (r (i+1))).trans (r i)
    have y := stable (s i) (Nat.lt_of_succ_le (Nat.le_of_eq z.symm))
    exact ⟨y.trans ih.1, preserve (s i) ih.2 ih.1⟩

theorem both (s : ∀ j, Growth.next f (p j) (p (j+1)))
    (r : ∀ j, size (p (j+1)) = size (p j) + 1)
    (l : ∀ i, i ≤ (p i).level+b) {i : Nat} (h : size (p 0)+b < i) :
    plain (op (p i)) = plain (p 0).arg ∧ plain (p i).arg = plain (p 0).arg := by
  have c := same s r i
  have t : size (p 0) < top (op (p i)) := by
    have := l i
    rw [op,top]
    omega
  exact ⟨read c.2.1 t, c.1⟩

theorem tail (s : ∀ j, Growth.next f (p j) (p (j+1)))
    (r : ∀ j, size (p (j+1)) = size (p j) + 1)
    (l : ∀ i, i ≤ (p i).level+b) {i : Nat} (h : size (p 0)+b < i) :
    plain (term (p i)) = T.app (Half.delta f) (Half.delta f) := by
  have u := both s r l h
  have v := both s r l (i := i+1) (by omega)
  have z := natural _ _ (s i)
  rw [v.1,v.2,u.2,← u.1] at z
  have a : plain (op (p i)) = Half.delta f := uniquely z
  change T.app (plain (op (p i))) (plain (p i).arg) = _
  rw [u.2,← u.1,a]

theorem forced (s : ∀ j, Growth.next f (p j) (p (j+1)))
    (l : ∀ i, i ≤ (p i).level+b) :
    ∃ n, ∀ j, n ≤ j → plain (term (p j)) = T.app (Half.delta f) (Half.delta f) := by
  obtain ⟨n,d⟩ := eventual (fun i => size (p i)) b
    (fun i => Nat.le_trans (l i) (Nat.add_le_add_right (opLe (p i)) _))
    (fun i => grow (s i))
  let u (i : Nat) := p (n+i)
  have t : ∀ i, Growth.next f (u i) (u (i+1)) := fun i => s (n+i)
  have a : ∀ i, size (u (i+1)) = size (u i) + 1 := fun i => d (n+i) (Nat.le_add_right ..)
  have m : ∀ i, i ≤ (u i).level+b := fun i => Nat.le_trans (Nat.le_add_left ..) (l (n+i))
  refine ⟨n+(size (u 0)+b+1), fun j h => ?_⟩
  have g := tail t a m (i := j-n) (by omega)
  dsimp only [u] at g
  rw [Nat.add_sub_of_le (by omega : n ≤ j)] at g
  exact g

end FrontierResearch.BareSeed.Trace
