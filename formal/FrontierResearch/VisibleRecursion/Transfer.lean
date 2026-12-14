import FrontierResearch.VisibleRecursion.Dilation

/-! Remove the special choice of fixed point. Only one chosen preimage
    must lie in every finite image. It need not itself be periodic. -/
namespace FrontierResearch.VisibleRecursion.Transfer
open T BohmView BohmSeed Bohm Directed.Budget Time Dilation
open Injective (it itSub itAdd itCongr box fst snd subBox boxCongr fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F G S X Y Z H : Closed} {v : View Empty} {i j k n p h : Nat}

variable {t : T Bool}

def left (H X : Closed) (t : T Bool) :=
  lam (ren some H ·ₗ sub (fill (ren some X) (var none)) t)

def right (H X : Closed) (t : T Bool) :=
  lam (ren some H ·ₗ sub (fill (var none) (ren some X)) t)

theorem leftStep (H X Y : Closed) (t : T Bool) :
    Par (left H X t ·ₗ Y) (H ·ₗ sub (fill X Y) t) := by
  have e : sub (plug Y) (ren some H ·ₗ sub (fill (ren some X) (var none)) t) =
      H ·ₗ sub (fill X Y) t := by
    rw [sub,cancel,subFill,cancel]; rfl
  exact e ▸ (Par.root (.refl _) (.refl _))

theorem rightStep (H X Y : Closed) (t : T Bool) :
    Par (right H X t ·ₗ Y) (H ·ₗ sub (fill Y X) t) := by
  have e : sub (plug Y) (ren some H ·ₗ sub (fill (var none) (ren some X)) t) =
      H ·ₗ sub (fill Y X) t := by
    rw [sub,cancel,subFill,cancel]; rfl
  exact e ▸ (Par.root (.refl _) (.refl _))

def test (H F : Closed) (k : Nat) (t : T Bool) :=
  closedIn H ·ₗ sub (fill (it (closedIn F) k (var false)) (it (closedIn F) k (var true))) t

theorem specialize (H F X Y : Closed) (k : Nat) (t : T Bool) :
    sub (fill X Y) (test H F k t) =
      H ·ₗ sub (fill (it F k X) (it F k Y)) t := by
  rw [test,sub,closedSub,closedSelf,subFill,itSub,itSub,closedSub,closedSelf]
  rfl

theorem remove (a : Tail.deep F X)
    (l : Reads (H ·ₗ sub (fill X (it F k Probes.loopZero)) t) v)
    (r : Reads (H ·ₗ sub (fill (it F k Probes.loopZero) X) t) v)
    (u w : Closed) : Reads (H ·ₗ sub (fill (it F k u) (it F k w)) t) v := by
  obtain ⟨W,d⟩ := a k
  rw [← specialize]
  apply both (W := W)
  · rw [specialize]
    exact Observes.beta l (.app .refl (betaFill d.symm .refl _))
  · rw [specialize]
    exact Observes.beta r (.app .refl (betaFill .refl d.symm _))

theorem useSlow (s : Slow F S h) (a : Tail.deep F X)
    (l : Beta (sub (fill X S) t) Z) (r : Beta (sub (fill S X) t) Z) :
    ∃ b, ∀ (H : Closed) (v : View Empty) (p k : Nat), Within p (H ·ₗ Z) v →
      p+b ≤ h*k → ∀ u w : Closed, Reads (H ·ₗ sub (fill (it F k u) (it F k w)) t) v := by
  obtain ⟨b,f⟩ := s
  obtain ⟨i,g⟩ := compareIff.mp l
  obtain ⟨j,q⟩ := compareIff.mp r
  refine ⟨i+j+1+b,?_⟩
  intro H v p k d e u w
  apply remove a
  · have m := prepend (shiftTime g d) (.more (leftStep H X S t) .done)
    have z := f _ _ _ k m (by omega) Probes.loopZero
    exact eventual (faster z (.step (leftStep _ _ _ _) .refl))
  · have m := prepend (shiftTime q d) (.more (rightStep H X S t) .done)
    have z := f _ _ _ k m (by omega) Probes.loopZero
    exact eventual (faster z (.step (rightStep _ _ _ _) .refl))

/-- The depth bound is uniform in H, v and the terminal filling u.
    It bounds the required number of iterations, not the time on the right. -/
def Bound (F Z : Closed) (h b : Nat) :=
  ∀ (H : Closed) (v : View Empty) (p k : Nat), Within p (H ·ₗ Z) v →
    p+b ≤ h*k → ∀ u : Closed, Reads (H ·ₗ it F k u) v

theorem fromAnchor (d : Anchor F S h) (a : Tail.twiceDeep F Z) (hp : 0 < h) :
    ∃ b, Bound F Z h b := by
  obtain ⟨fixed,⟨n,q⟩,s⟩ := d
  obtain ⟨t,f⟩ := q n (Nat.le_refl n)
  obtain ⟨X,e,c⟩ := a n
  obtain ⟨b,w⟩ := useSlow s c ((f X).1.trans e) ((f X).2.trans e)
  refine ⟨b+h*n,?_⟩
  intro H v p k z y u
  have le : n ≤ k := Nat.le_of_mul_le_mul_left (by omega : h*n ≤ h*k) hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.mul_add] at y
  have g := w H v p k z (by omega) u S
  rw [Nat.add_comm n k,itAdd]
  exact Observes.beta g (.app .refl
    ((betaFill .refl (Tail.fixedIter fixed k) t).trans (f _).1))

theorem sublinear (a : ¬ Infinite F) (z : Tail.twiceDeep F Z) (h : Nat) :
    ∃ b, Bound F Z h b := by
  obtain ⟨_,d⟩ := arbitrary a (h+1)
  obtain ⟨b,w⟩ := fromAnchor d z (Nat.succ_pos h)
  exact ⟨b,fun H v p k u e => w H v p k u
    (Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.le_succ h)))⟩

end FrontierResearch.VisibleRecursion.Transfer
