import FrontierResearch.ExceptionalRow.Signal

/-! Restrict a special row while preserving all solutions that pass the off-row test at the special value. -/
namespace FrontierResearch.ExceptionalRow.Mask
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard Gate Signal RepresentedActions.TestPair
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box)
variable {P D : Check} {B : Closed}

def Covers (F C : Closed) (D : Check) :=
  ∀ c x, ¬ Beta c C → Fixed (F ·ₗ c) x → D c x

def Only (F C B : Closed) (D : Check) :=
  ∀ x, Fixed (F ·ₗ C) x → D C x → Beta x B

open SlotReturns.Program in
theorem compileAt (F R : Closed) :
    ∃ Q : Closed, ∀ y x, Beta (Q ·ₗ y ·ₗ x) (F ·ₗ (R ·ₗ box y x) ·ₗ x) := by
  have u : SlotReturns.Program.Code (fun y x => F ·ₗ (R ·ₗ box y x) ·ₗ x) :=
    SlotReturns.Program.apply (SlotReturns.Program.apply (SlotReturns.Program.lit _)
      (SlotReturns.Program.apply (SlotReturns.Program.lit _) (SlotReturns.Program.pair self input))) input
  obtain ⟨M,v⟩ := u
  exact ⟨feed (lam M),fun y x => (feedAt _ _ _).trans (Beta.root.trans (v _ _))⟩

theorem atKey (C : Closed) (d : Find D) : Find fun _ x => D C x := by
  obtain ⟨f,l,r⟩ := d
  exact ⟨fun u v => f (Data.D.p (Data.syntaxOf C) (Data.r u)) v,
    l.two (.pair (.fixed _) (.right (.left .input))) (.right .input),fun _ x => r _ _⟩

theorem mask (h : Mark C) (d : Find D) (t : Stable D) (w : Covers F C D)
    (p : Find P) (s : Stable P) :
    ∃ Q : Closed, (∀ y x, P y x → Beta (Q ·ₗ y ·ₗ x) (F ·ₗ C ·ₗ x)) ∧
      ∀ y x, Fixed (Q ·ₗ y) x ↔ Fixed (F ·ₗ C) x ∧ (P y x ∨ D C x) := by
  let L := fun y x => P y x ∨ D C x
  have l : Find L := CongruenceFeedback.Alarm.union p (atKey C d)
  have v : Stable L := fun a b z => z.imp (s a b) (t .refl b)
  obtain ⟨R,e⟩ := recursive h l v d t
  obtain ⟨Q,m⟩ := compileAt F R
  have same (y x : Closed) (v : Beta (R ·ₗ box y x) C) :
      Beta (Q ·ₗ y ·ₗ x) (F ·ₗ C ·ₗ x) := (m _ _).trans (.app (.app .refl v) .refl)
  refine ⟨Q,fun y x k => same _ _ ((e _ _).mpr (.inl (.inl k))),fun y x => ?_⟩
  constructor
  · intro u
    have z : Fixed (F ·ₗ (R ·ₗ box y x)) x := (m _ _).symm.trans u
    have v : Beta (R ·ₗ box y x) C := by
      apply Classical.byContradiction
      intro n
      exact n ((e _ _).mpr (.inr (w _ _ n z)))
    exact ⟨(same _ _ v).symm.trans u,((e _ _).mp v).elim id (fun u => .inr (t v .refl u))⟩
  · rintro ⟨u,v⟩
    exact (same _ _ ((e _ _).mpr (.inl v))).trans u

end FrontierResearch.ExceptionalRow.Mask
