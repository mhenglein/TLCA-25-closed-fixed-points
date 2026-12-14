import FrontierResearch.MixedGrid.Grid

/-! Reverse one input. Both orders for each unordered pair consume new cycles unless one label suffices. -/
namespace FrontierResearch.MixedGrid.Cross
open T Slots Projection SwapLabels
open Grid Sample Graph Cells RawChange.Ground
local infixl:70 " ·ₗ " => T.app

variable {C H : Closed} {i j k l : Nat} {s t : Bool}

def cross (C H : Closed) (s : Bool) : Obs :=
  if s then fun x y => result C H y.swap x else fun x y => result C H x y.swap

def side (s : Bool) (p : Raw) := if s then p.swap else p

theorem respectsCross (C H : Closed) (s : Bool) : respects (cross C H s) := by
  intro r v p q a b e f g d
  cases s
  · exact transport C H v (q := q.swap) (b := b.swap) e f d g
  · exact transport C H v (p := q.swap) (a := b.swap) d g e f

theorem straight (h : OnGraph C H) (s : Bool) (x : Raw) :
    Beta (cross C H s x x) (dataAt C (side s x)) := by
  cases s
  · exact h x
  · exact rightAction h x

theorem through (h : OnGraph C H) (s : Bool) (x : Raw) :
    Beta (L ·ₗ cross C H s x x) (dataAt C (side (!s) x)) := by
  cases s
  · exact exchange (straight h false x)
  · exact exchange (straight h true x)

theorem doubled (C H : Closed) (s : Bool) (x : Raw) :
    cross C H s x x.swap = result C H x x := by cases s <;> rfl

theorem viaSide (s : Bool)
    (e : ∀ x, Beta (result C H x x) (dataAt C (side s x))) : Repeats C H := by
  cases s
  · exact .inl e
  · exact .inr (fun x => (e x).trans (swap _ _).symm)

/-- The comparison on the other side can be any binary observation. -/
theorem needed (h : OnGraph C H) (a : ¬ Repeats C H) (lt : i < j) {f : Obs}
    (e : ∀ w : Nat → Raw, Beta (cross C H s (w i) (w j)) (f (w k) (w l))) :
    (i = k ∨ i = l) ∧ (j = k ∨ j = l) := by
  constructor
  · apply Classical.byContradiction
    intro n
    have r : i ≠ k := by omega
    have d : i ≠ l := by omega
    apply a
    apply viaSide (!s)
    intro x
    have b : Beta (cross C H s x x.swap) (f x.swap x.swap) := by
      simpa only [if_true,eq_self,if_neg r,if_neg d,if_neg (Nat.ne_of_lt lt)]
        using e (fun m => if i = m then x else x.swap)
    rw [doubled] at b
    have g := b.trans ((e (fun _ => x.swap)).symm.trans (straight h s x.swap))
    cases s <;> exact g
  · apply Classical.byContradiction
    intro n
    have r : j ≠ k := by omega
    have d : j ≠ l := by omega
    apply a
    apply viaSide s
    intro x
    have b : Beta (cross C H s x x.swap) (f x x) := by
      simpa only [if_true,eq_self,if_neg r,if_neg d,if_neg (Nat.ne_of_lt lt).symm]
        using e (fun m => if j = m then x.swap else x)
    rw [doubled] at b
    exact b.trans ((e (fun _ => x)).symm.trans (straight h s x))

theorem directOrder (r : Realizes 1 C) (h : OnGraph C H)
    (e : ∀ x, Beta (cross C H s x x) (cross C H t x x)) : s = t := by
  obtain ⟨u,v,d⟩ := proper r
  let a : Raw := (u,v)
  have b := (recover ((straight h s a).symm.trans ((e a).trans (straight h t a)))).1
  cases s <;> cases t
  · rfl
  · exact (d b).elim
  · exact (d b.symm).elim
  · rfl

theorem noReverse (r : Realizes 1 C) (h : Corrects C H) (lt : i < j) (s t : Bool) :
    ¬ ∀ w : Nat → Raw, Beta (cross C H s (w i) (w j)) (invert (cross C H t) (w i) (w j)) := by
  obtain ⟨x,d⟩ := diagonal r h
  intro e
  have a := e (fun n => if i = n then x else x.swap)
  simp only [if_true,eq_self,if_neg (Nat.ne_of_lt lt),invert,doubled] at a
  exact d a

theorem unlike (h : OnGraph C H) (a : ¬ Repeats C H) (s : Bool) :
    (¬ ∀ x, Beta (result C H x x) (cross C H s x x)) ∧
    (¬ ∀ x, Beta (result C H x x) (L ·ₗ cross C H s x x)) :=
  ⟨fun e => a (viaSide s (fun x => (e x).trans (straight h s x))),
   fun e => a (viaSide (!s) (fun x => (e x).trans (through h s x)))⟩

end FrontierResearch.MixedGrid.Cross
