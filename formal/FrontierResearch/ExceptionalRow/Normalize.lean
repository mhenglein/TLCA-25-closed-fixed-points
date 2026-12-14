import FrontierResearch.ExceptionalRow.Mask

/-! A searchable cover with just one survivor in the special row gives ordinary uniqueness away from it. -/
namespace FrontierResearch.ExceptionalRow.Normalize
open T RawChange.Ground CongruenceFeedback _root_.FrontierResearch.CongruenceFeedback.Guard Gate Signal Mask RepresentedActions.TestPair
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {D : Check} {B J : Closed}

def OpenRow (F C B : Closed) :=
  ∃ D : Check, Find D ∧ Stable D ∧ Covers F C D ∧ Only F C B D

theorem fromOff (r : Filter.Off F C B) : OpenRow F C B :=
  ⟨fun c x => Equations.Extend c C x B,Certificate.find first (lit C) second (lit B),
    fun e f p => Certificate.move p e .refl f .refl,r,fun _ _ p => Equations.collapse .refl p⟩

theorem normalize (h : Mark C) (o : OpenRow F C B) :
    ∃ Q : Closed, (∀ x, Beta (Q ·ₗ C ·ₗ x) (F ·ₗ C ·ₗ x)) ∧
      (∀ y x, Fixed (Q ·ₗ y) x ↔ Fixed (F ·ₗ C) x ∧ (Beta y C ∨ Beta x B)) ∧
      Unique.OneAway Q C ∧ Fixed (F ·ₗ C) B := by
  obtain ⟨D,d,t,w,l⟩ := o
  have p : Find fun y _ => Beta y C := RepresentedActions.TestPair.eq first (lit C)
  obtain ⟨Q,g,e⟩ := mask h d t w p (fun a _ u => a.symm.trans u)
  obtain ⟨z,n⟩ := Avoid.other C
  have m := (e z _).mp (pointFixed _)
  have j := m.2.resolve_left (fun v => n v.symm)
  have b := l _ m.1 j
  have k : D C B := t .refl b j
  have r (y x : Closed) :
      Fixed (Q ·ₗ y) x ↔ Fixed (F ·ₗ C) x ∧ (Beta y C ∨ Beta x B) := by
    rw [e]
    exact ⟨fun u => ⟨u.1,u.2.imp_right (l _ u.1)⟩,
      fun u => ⟨u.1,u.2.imp_right (fun v => t .refl v.symm k)⟩⟩
  have a := (Spectrum.fixedCongr .refl b).mp m.1
  exact ⟨Q,fun _ => g _ _ .refl,r,fun y v =>
    ⟨B,(r y B).mpr ⟨a,.inr .refl⟩,fun x u => ((r y x).mp u).2.resolve_left v⟩,a⟩

theorem iffAway (h : Mark C) (X : Closed) :
    (∃ F B, OpenRow F C B ∧ ∀ x, Beta (F ·ₗ C ·ₗ x) (X ·ₗ x)) ↔
    (∃ F, Unique.OneAway F C ∧ ∀ x, Beta (F ·ₗ C ·ₗ x) (X ·ₗ x)) := by
  constructor
  · rintro ⟨F,B,o,e⟩
    obtain ⟨Q,g,_,r,_⟩ := normalize h o
    exact ⟨Q,r,fun x => (g x).trans (e x)⟩
  · rintro ⟨F,r,e⟩
    exact ⟨F,_,fromOff (Unique.weaken r),e⟩

end FrontierResearch.ExceptionalRow.Normalize
