import FrontierResearch.FiniteIterates
import FrontierResearch.Slots

/-! One observer of the common solution retains a free argument at
all finite depths. The surviving side need not be fixed in advance. -/
namespace FrontierResearch.FiniteSections.Live
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it itSub itAdd itCongr)
variable {v : T Bool} {c : T Unit}

def useAt (c : T Unit) (x : T A) := sub (fun _ => x) c

def Live (F : Closed) (c : T Unit) :=
  ∀ k (W : Closed), ¬ Beta (useAt c (it (closedIn F) k (var ()))) (closedIn W)

theorem splitIt (F : T A) (i j : Nat) (x : T A) :
    it F (i+j) x = it F j (it F i x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,it,ih]; rfl

theorem weakenIt (F X : Closed) (k : Nat) :
    it (closedIn F : T A) k (closedIn X) = closedIn (it F k X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [it,ih]; rfl

theorem upper (h : ¬ Live F c) :
    ∃ k, ∃ W : Closed, ∀ n, k ≤ n → ∀ z : T Bool,
      Beta (useAt c (it (closedIn F) n z)) (closedIn W) := by
  unfold Live at h
  obtain ⟨k,h⟩ := Classical.not_forall.mp h
  obtain ⟨W,h⟩ := Classical.not_forall.mp h
  refine ⟨k,W,?_⟩
  intro n b z
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
  have t := Slots.instantiate (Classical.byContradiction h)
    (fun _ => it (closedIn F) m z)
  rw [useAt,subSub,closedSub] at t
  simp only [itSub,closedSub,sub] at t
  rw [Nat.add_comm,splitIt]
  exact t

def keepLeft (v : T Bool) (X : Closed) :=
  sub (fill (closedIn X) (var ())) v

def keepRight (v : T Bool) (X : Closed) :=
  sub (fill (var ()) (closedIn X)) v

theorem lsub (v : T Bool) (X : Closed) (z : T A) :
    useAt (keepLeft v X) z = sub (fill (closedIn X) z) v := by
  rw [useAt,keepLeft,subFill,closedSub]; rfl

theorem rsub (v : T Bool) (X : Closed) (z : T A) :
    useAt (keepRight v X) z = sub (fill z (closedIn X)) v := by
  rw [useAt,keepRight,subFill,closedSub]; rfl

theorem either (p : deep F X) (f : Fixed F U)
    (d : ∀ n, ∃ x y : Closed,
      ¬ Beta (sub (fill (it F n x) U) v) (sub (fill (it F n y) U) v)) :
    Live F (keepLeft v X) ∨ Live F (keepRight v X) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro l
  apply Classical.byContradiction
  intro r
  obtain ⟨i,B,a⟩ := upper l
  obtain ⟨j,D,b⟩ := upper r
  let k := max i j
  obtain ⟨t,g⟩ := p k
  let m := sub (fill (it (closedIn F) k (var false)) (it (closedIn F) k (var true))) v
  have left : Mask false m (sub (fill (closedIn t) (var true)) m) :=
    Mask.inst _ _ _ (by intro z h; cases z <;> first | contradiction | rfl)
  have right : Mask true m (sub (fill (var false) (closedIn t)) m) :=
    Mask.inst _ _ _ (by intro z h; cases z <;> first | contradiction | rfl)
  have e : Beta (it (closedIn F : T Bool) k (closedIn t)) (closedIn X) := by
    rw [weakenIt]; exact weaken g Empty.elim
  have h : Beta (sub (fill (closedIn t) (var true)) m) (closedIn B) := by
    have u := a k (Nat.le_max_left ..) (var true)
    rw [lsub] at u
    unfold m
    simp only [subFill,itSub,closedSub,sub]
    exact (betaFill e .refl _).trans u
  have w : Beta (sub (fill (var false) (closedIn t)) m) (closedIn D) := by
    have u := b k (Nat.le_max_right ..) (var false)
    rw [rsub] at u
    unfold m
    simp only [subFill,itSub,closedSub,sub]
    exact (betaFill .refl e _).trans u
  have read (x : Closed) : Beta (sub (fill x U) m) (sub (fill (it F k x) U) v) := by
    unfold m
    simp only [subFill,itSub,closedSub,closedSelf,sub]
    exact betaFill .refl (fixedIter f k) _
  obtain ⟨x,y,ne⟩ := d k
  exact ne ((read x).symm.trans ((perpendicular left right h w _ _).trans (read y)))
theorem atSolution (e : Beta (sol F i) (sol F j)) (ne : i ≠ j)
    (d : varies F H) (p : twiceDeep F X) (b : Beta (H ·ₗ X) W) :
    ∃ c, Live F c ∧ Beta (useAt c (sol F i)) W := by
  obtain ⟨n,s⟩ := axes e ne
  obtain ⟨v,a⟩ := s n (Nat.le_refl _)
  let u := closedIn H ·ₗ v
  have l (x : Closed) : Beta (sub (fill x (sol F i)) u) (H ·ₗ it F (n+1) x) := by
    unfold u; rw [sub,closedSub,closedSelf]
    exact .app .refl ((betaFill .refl e v).trans (a x).1)
  have r (x : Closed) : Beta (sub (fill (sol F i) x) u) (H ·ₗ it F (n+1) x) := by
    unfold u; rw [sub,closedSub,closedSelf]
    exact .app .refl (a x).2
  obtain ⟨Y,h,q⟩ := p (n+1)
  have t (k : Nat) : ∃ x y : Closed,
      ¬ Beta (sub (fill (it F k x) (sol F i)) u) (sub (fill (it F k y) (sol F i)) u) := by
    obtain ⟨x,y,g⟩ := d (k+(n+1))
    rw [itAdd F k (n+1) x,itAdd F k (n+1) y] at g
    exact ⟨x,y,fun v => g ((l _).symm.trans (v.trans (l _)))⟩
  have z := (Beta.app (Beta.refl (m := H)) h).trans b
  rcases either q (solFixed F i) t with f|f
  · refine ⟨_,f,?_⟩
    rw [lsub,closedSelf]
    exact (l Y).trans z
  refine ⟨_,f,?_⟩
  rw [rsub,closedSelf]
  exact (r Y).trans z

end FrontierResearch.FiniteSections.Live
