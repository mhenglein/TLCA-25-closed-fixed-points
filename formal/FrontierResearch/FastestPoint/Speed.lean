import FrontierResearch.FastestPoint.Rectangle

/-! An anchor at any positive slope is uniformly as fast,
    up to an additive constant, as each second deep input. -/
namespace FrontierResearch.FastestPoint.Speed
open T BohmView BohmSeed Bohm Directed.Budget VisibleRecursion VisibleRecursion.Time Dilation Rectangle
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

def Ahead (X Y : Closed) : Prop :=
  ∃ b, ∀ (H : Closed) (v : View Empty) (p : Nat),
    Within p (H ·ₗ Y) v → Within (p+b) (H ·ₗ X) v

theorem equivalent (a : Beta X Y) : Ahead X Y := by
  obtain ⟨i,d⟩ := compareIff.mp a
  exact ⟨i,fun _ _ _ u => shiftTime d u⟩

theorem trans (a : Ahead X Y) (b : Ahead Y Z) : Ahead X Z := by
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := b
  refine ⟨j+i,fun H v p w => ?_⟩
  rw [← Nat.add_assoc]
  exact r _ _ _ (s H v p w)

theorem observe {e : T Bool} (fixed : Fixed F S) (w : Slow F S h) (hp : 0 < h) (d : Tail.deep F X)
    (l : Beta (sub (fill X S) e) Z) (r : Beta (sub (fill S X) e) Z) :
    Ahead (sub (fill S S) e) Z := by
  obtain ⟨i,g⟩ := compareIff.mp l
  obtain ⟨j,t⟩ := compareIff.mp r
  obtain ⟨a,f⟩ := Transfer.useSlow w d l r
  refine ⟨i+j,fun H v p u => ?_⟩
  let k := p+a
  have size : p+a ≤ h*k := Nat.le_mul_of_pos_left k hp
  have o := f H v p k u size Probes.loopZero Probes.loopZero
  let M := closedIn H ·ₗ e
  have eq (x y : Closed) :
      sub (fill x y) M = H ·ₗ sub (fill x y) e := by unfold M; rw [sub,closedSub,closedSelf]
  have s : Image F k S := by
    exact ⟨S,Tail.fixedIter fixed k⟩
  have x : Image F k X := d k
  rw [← eq] at o
  rw [← eq]
  apply corners o s x s x
  · rw [eq]
    exact extend (shiftTime g u) (by omega)
  · rw [eq]
    exact extend (shiftTime t u) (by omega)

theorem fastest (a : Anchor F S h) (hp : 0 < h) (d : Tail.twiceDeep F Z) : Ahead S Z := by
  obtain ⟨s,⟨n,h⟩,w⟩ := a
  obtain ⟨e,f⟩ := h n (Nat.le_refl n)
  obtain ⟨X,u,x⟩ := d n
  apply trans (equivalent (((f S).1.trans (Tail.fixedIter s n)).symm))
  exact observe s w hp x ((f X).1.trans u) ((f X).2.trans u)

theorem transport (a : Ahead S Z) (w : Slow F S h) : Slow F Z h := by
  obtain ⟨i,f⟩ := a
  obtain ⟨j,g⟩ := w
  refine ⟨i+j,fun H v p k d b Y => ?_⟩
  rw [← Nat.add_assoc] at b ⊢
  exact g _ _ _ _ (f H v p d) b Y

/-- The time on every sufficiently deep iterate is now bounded as well. -/
theorem timed (a : ¬ Infinite F) (d : Tail.twiceDeep F Z) (h : Nat) : Slow F Z h := by
  obtain ⟨_,q⟩ := arbitrary a (h+1)
  obtain ⟨b,s⟩ := transport (fastest q (Nat.succ_pos h) d) q.2.2
  exact ⟨b,fun H v p k z t => s H v p k z
    (Nat.le_trans t (Nat.mul_le_mul_right _ (Nat.le_succ h)))⟩

end FrontierResearch.FastestPoint.Speed
