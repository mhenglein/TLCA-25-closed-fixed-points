import FrontierResearch.CongruenceFeedback.Rows

/-! An unguarded first coordinate retains the entire question even with an injective guarded second coordinate. -/
namespace FrontierResearch.CongruenceFeedback.Universal
open T Factor RawChange.Ground Systems Rows _root_.FrontierResearch.CongruenceFeedback.Guard
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it Periodic itCongr fst box fstBox boxCongr project OneToOne subBox)
variable {f : Closed → Closed}

theorem congr (G : Closed) (h : Beta X Y) :
    Beta (back G X 0) (back G Y 0) := by
  have a : Beta (loop G X 0) (loop G Y 0) :=
    .lam (.app (.app .refl (boxCongr (weaken h some) .refl)) .refl)
  have b : Beta (delta (loop G X 0)) (delta (loop G Y 0)) :=
    .lam (.app (weaken a some) .refl)
  exact boxCongr h (.app b b)

def iso (s : Contractive C) (v : Row G F f) (b : Guarded C f) :
    Iso (Classes F) (Classes G) where
  toFun := classMap (fun Z => back G Z 0) (fun h => over (k := 0) v h) (congr G)
  fromFun := classMap fst (fun h => returns (n := 1) v h) (fun h => .app h .refl)
  left := by
    intro x
    obtain ⟨⟨z,_⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (fstBox z _)
  right := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (reflects s v b ⟨0,over (k := 0) v (returns (n := 1) v h)⟩
      ⟨0,h⟩ (fstBox _ _))

theorem injection : ∃ J, Contractive J ∧ OneToOne J := by
  have a : RepresentedActions.TestPair.Find Beta :=
    RepresentedActions.TestPair.eq RepresentedActions.TestPair.first RepresentedActions.TestPair.second
  obtain ⟨J,h,k⟩ := Kernel.given a Partition.beta
  exact ⟨J,k,fun x y e => (h x y).mp e⟩

def row (J F : Closed) := lam (box (ren some F ·ₗ fst (var none)) (ren some J ·ₗ var none))
def uniform (J : Closed) := lam (lam (box
  (var (some none) ·ₗ fst (var none)) (ren some (ren some J) ·ₗ var none)))

theorem reduce (J F : Closed) : Beta (uniform J ·ₗ F) (row J F) := by
  apply Beta.trans .root
  rw [sub,subBox,sub,sub,sub,sub]
  rw [BohmSeed.shift,cancel]
  exact .refl

theorem value (J F : Closed) : Row (row J F) F (fun X => J ·ₗ X) := by
  intro X
  apply Beta.trans .root
  rw [subBox,sub,cancel,sub,cancel]
  exact .refl

theorem guard (J : Closed) : Guarded J (fun X => J ·ₗ X) :=
  fun _ _ => close (.add ⟨rfl,rfl⟩)

theorem one (h : OneToOne C) (F : Closed) : OneToOne (row C F) := by
  intro x y w
  exact h x y (project (((value _ _) _).symm.trans (w.trans ((value _ _) _)))).2

theorem representation :
    ∃ U : Closed, ∀ F, ∃ G, Beta (U ·ₗ F) G ∧ OneToOne G ∧
      Nonempty (Iso (Classes F) (Classes G)) ∧
      (∀ X Y, Periodic G X → Periodic G Y → Beta (fst X) (fst Y) → Beta X Y) ∧
      (∀ X, Periodic G X → ∀ n, Beta (it G n X) X ↔ Beta (it F n (fst X)) (fst X)) ∧
      (∀ Z k, Beta (it F (k+1) Z) Z → ∃ X, Beta (it G (k+1) X) X ∧ Beta (fst X) Z) := by
  obtain ⟨J,s,h⟩ := injection
  refine ⟨uniform J,fun F => ⟨_,reduce _ _,one h F,⟨iso s (value _ _) (guard _)⟩,
    fun _ _ => reflects s (value _ _) (guard _),fun _ => period s (value _ _) (guard _),?_⟩⟩
  exact fun _ _ v => ⟨_,over (value _ _) v,fstBox _ _⟩

end FrontierResearch.CongruenceFeedback.Universal
