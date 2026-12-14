import FrontierResearch.UniformViews.Transfer

/-! One threshold controls every pair of closed contexts, every arity and every centre indistinguishable by binder tests from a twice-deep input. -/
namespace FrontierResearch.UniformViews.Main
open T Factor BohmView BohmSeed Bohm Probes VisibleRecursion Dilation Spine Expose Axes Transfer
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m p q : T A} {x y : A} {k j n : Nat}
variable {F S H X Y Z : Closed}

variable {J U V : Closed}

def Bound (F : Closed) (n : Nat) :=
  ∀ (H J X : Closed) (k : Nat), Near F (J ·ₗ X) →
    Switches (action F n H J) k → UniversalAt X k

theorem uniform (a : ¬ Infinite F) : ∃ b, ∀ n ≥ b, Bound F n := by
  obtain ⟨S,f,⟨b,h⟩,_⟩ := Dilation.start a
  refine ⟨b,fun n e H J X k p d => ?_⟩
  obtain ⟨_,r⟩ := h n e
  exact atPoint (Transfer.centre a p f) r d

theorem infinite (h : ∀ b, ∃ n ≥ b, ¬ Bound F n) : Infinite F := by
  apply Classical.byContradiction
  intro a
  obtain ⟨b,g⟩ := uniform a
  obtain ⟨n,e,d⟩ := h b
  exact d (g n e)

theorem oneChange (b : Bound F n) (p : Near F (J ·ₗ X))
    (a : Shows (action F n H J U)) (d : ¬ Shows (action F n H J V)) :
    ∃ k, UniversalAt X k ∧ ∀ z, Beta (action F n H J (pad z k)) z := by
  obtain ⟨k,h⟩ := transition (defined F n H J) a d
  exact ⟨k,b H J X k p h,sectionOf (defined F n H J) h⟩

theorem uniformAt (b : Bound F n) (p : Near F (J ·ₗ X)) (w : ∀ k, ¬ UniversalAt X k)
    (U V : Closed) : Same (it F n (J ·ₗ U)) (it F n (J ·ₗ V)) := by
  have t (h u v : Closed) (d : Shows (action F n h J u)) : Shows (action F n h J v) := by
    apply Classical.byContradiction
    intro f
    obtain ⟨_,r,_⟩ := oneChange b p d f
    exact w _ r
  exact fun H => ⟨t H U V,t H V U⟩

theorem blocked (z : OpenLabels.Wait.Zero X) (k : Nat) : ¬ UniversalAt X k := by
  intro g
  obtain ⟨_,d,e⟩ := g ident
  have o {Z : Closed} (w : Stack X k Z) : OpenLabels.Wait.Zero Z := by
    clear g d e
    induction w with
    | nil => exact z
    | push _ ih => exact OpenLabels.Wait.slotZero ih _
  obtain ⟨_,l⟩ := (Spine.beta e).mpr ⟨_,.refl⟩
  exact o d _ l

theorem fixed (e : Fixed F (J ·ₗ X)) : Near F (J ·ₗ X) :=
  ⟨_,Tail.periodDeep ⟨0,e⟩,fun _ => Iff.rfl⟩

theorem zeros (a : ¬ Infinite F) :
    ∃ b, ∀ n ≥ b, ∀ J X : Closed, OpenLabels.Wait.Zero X → Near F (J ·ₗ X) →
      ∀ u v : Closed, Same (it F n (J ·ₗ u)) (it F n (J ·ₗ v)) := by
  obtain ⟨b,h⟩ := uniform a
  exact ⟨b,fun n t _ _ z d => uniformAt (h n t) d (blocked z)⟩


end FrontierResearch.UniformViews.Main
