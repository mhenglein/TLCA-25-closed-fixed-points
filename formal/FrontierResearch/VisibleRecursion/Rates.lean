import FrontierResearch.VisibleRecursion.Rigidity

/-! In the finite case the discrepancy between two periodic points is
    sublinear in the observed time. The observer need not be fixed in advance. -/
namespace FrontierResearch.VisibleRecursion.Rates
open T BohmView BohmSeed Bohm Directed.Budget Time Rigidity Transfer
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

theorem under (a : Compare i X Y) (F : Closed) (n : Nat) :
    Compare i (it F n X) (it F n Y) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    obtain ⟨_,d,r⟩ := ih
    exact ⟨_,Directed.Budget.map (app F) (fun u => .app (.refl _) u) d,.app .refl r⟩

theorem upCost (d : Compare i (it F n X) X) (k : Nat) :
    Compare (i*k) (it F (n*k) X) X := by
  induction k with
  | zero => exact ⟨_,.done,.refl⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,itAdd]
    exact (under ih F n).right d

theorem downCost (d : Compare i X (it F n X)) (k : Nat) :
    Compare (i*k) X (it F (n*k) X) := by
  induction k with
  | zero => exact ⟨_,.done,.refl⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,itAdd,Nat.add_comm (i*k)]
    exact d.right (under ih F n)

theorem changeTime (a : Compare i (it F n X) X) (d : Compare j Y (it F n Y))
    (w : Within p (H ·ₗ X) v) (e : Reads (H ·ₗ it F (n*k) Probes.loopZero) v) :
    Within (p+(i+j)*k) (H ·ₗ Y) v := by
  rw [Nat.add_mul,← Nat.add_assoc]
  exact shiftTime (downCost d k) (equalTime e (shiftTime (upCost a k) w) Y)

theorem chooseDepth (r t p b : Nat) :
    ∃ k, p+b ≤ (r*t+1)*k ∧ r*(p+t*k) ≤ (r+1)*p+(b+(r*t+1)) := by
  let h := r*t+1
  let d := (p+b)/h
  have pos : 0 < h := Nat.succ_pos _
  have a : h*d ≤ p+b := Nat.mul_div_le _ _
  have e : p+b < h*(d+1) := by
    rw [Nat.mul_succ]
    have w := Nat.mod_add_div (p+b) h
    have g := Nat.mod_lt (p+b) pos
    unfold d
    omega
  refine ⟨d+1,Nat.le_of_lt e,?_⟩
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_mul r 1 p,Nat.one_mul]
  have c : r*t*(d+1) ≤ p+b+h :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ (r*t)))
      (by change h*(d+1) ≤ _; rw [Nat.mul_succ]; omega)
  unfold h at c
  omega

def Close (X Y : Closed) (r b : Nat) : Prop :=
  ∀ (H : Closed) (v : View Empty) (p : Nat), Within p (H ·ₗ X) v →
    ∃ q, Within q (H ·ₗ Y) v ∧ r*q ≤ (r+1)*p+b

theorem synchronized (a : ¬ Infinite F) (x : Injective.Periodic F X)
    (y : Injective.Periodic F Y) (r : Nat) : ∃ b, Close X Y r b := by
  have z := Tail.periodDeep x
  obtain ⟨m,u⟩ := x
  obtain ⟨n,w⟩ := y
  let d := (m+1)*(n+1)
  have pos : 1 ≤ d := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  have q : Beta (it F d Y) Y := by
    rw [show d = (n+1)*(m+1) from Nat.mul_comm ..]
    exact Injective.times w _
  obtain ⟨i,l⟩ := compareIff.mp (Injective.times u (n+1))
  obtain ⟨j,g⟩ := compareIff.mp q.symm
  obtain ⟨b,c⟩ := sublinear a z (r*(i+j)+1)
  refine ⟨b+(r*(i+j)+1),?_⟩
  intro H v p e
  obtain ⟨k,s,f⟩ := chooseDepth r (i+j) p b
  have le : k ≤ d*k := by simpa using Nat.mul_le_mul_right k pos
  have obs := c H v p (d*k) e (Nat.le_trans s (Nat.mul_le_mul_left _ le)) Probes.loopZero
  exact ⟨_,changeTime l g e obs,f⟩

end FrontierResearch.VisibleRecursion.Rates
