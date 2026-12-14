import FrontierResearch.UniformViews.Axes
import FrontierResearch.VisibleRecursion.Main

/-! The centre of a two-axis computation may be replaced up to agreement of binder tests. -/
namespace FrontierResearch.UniformViews.Transfer
open T Factor BohmView BohmSeed Bohm Probes VisibleRecursion Dilation Spine Axes
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m p q : T A} {x y : A} {k j n : Nat}
variable {F S H X Y Z : Closed}

variable {J : Closed} {t : T Bool}

def Same (X Y : Closed) := ∀ h : Closed, Shows (h ·ₗ X) ↔ Shows (h ·ₗ Y)

def Near (F X : Closed) := ∃ Z, Tail.twiceDeep F Z ∧ Same X Z

def action (F : Closed) (n : Nat) (H J x : Closed) := H ·ₗ it F n (J ·ₗ x)

theorem defined (F : Closed) (n : Nat) (H J : Closed) : Written (action F n H J) := by
  refine ⟨closedIn H ·ₗ it (closedIn F) n (closedIn J ·ₗ var ()),fun _ => ?_⟩
  rw [sub,itSub,sub,sub,closedSub,closedSub,closedSub,closedSelf,closedSelf,closedSelf]
  exact .refl

theorem shows : Shows X ↔ Reads X (.abs .hole) := by
  constructor
  · rintro ⟨_,r⟩
    exact ⟨_,r,.abs .skip⟩
  rintro ⟨_,r,t⟩
  cases t
  exact ⟨_,r⟩

theorem shared (a : ¬ Infinite F) (d : Tail.twiceDeep F X) (e : Tail.twiceDeep F Y) :
    Same X Y := by
  intro h
  rw [shows,shows]
  exact ⟨VisibleRecursion.Main.share a d (Tail.once e),
    VisibleRecursion.Main.share a e (Tail.once d)⟩

theorem centre (a : ¬ Infinite F) (b : Near F X) (f : Fixed F S) : Same X S := by
  obtain ⟨Z,d,e⟩ := b
  exact fun h => (e _).trans (shared a d (Tail.periodDeep ⟨0,f⟩) h)

def lift (H J : Closed) (t : T Bool) :=
  closedIn H ·ₗ sub (fill (closedIn J ·ₗ var false) (closedIn J ·ₗ var true)) t

theorem applyLift (H J X Y : Closed) (t : T Bool) :
    sub (fill X Y) (lift H J t) =
      H ·ₗ sub (fill (J ·ₗ X) (J ·ₗ Y)) t := by
  simp only [lift,sub,closedSub,closedSelf,subFill,fill]

def Lines (F : Closed) (n : Nat) (S : Closed) (t : T Bool) :=
  ∀ x : Closed, Beta (sub (fill x S) t) (it F n x) ∧ Beta (sub (fill S x) t) (it F n x)

theorem transport (e : Same (J ·ₗ X) S) (b : Lines F n S t) (H x : Closed) :
    (Shows (sub (fill x X) (lift H J t)) ↔ Shows (action F n H J x)) ∧
    (Shows (sub (fill X x) (lift H J t)) ↔ Shows (action F n H J x)) := by
  rw [applyLift,applyLift]
  constructor
  · exact (Spine.beta (VisibleRecursion.Transfer.leftStep H _ _ t).sound.symm).trans
      ((e _).trans (Spine.beta ((VisibleRecursion.Transfer.leftStep H _ _ t).sound.trans
        (.app .refl (b _).1))))
  exact (Spine.beta (VisibleRecursion.Transfer.rightStep H _ _ t).sound.symm).trans
    ((e _).trans (Spine.beta ((VisibleRecursion.Transfer.rightStep H _ _ t).sound.trans
      (.app .refl (b _).2))))

theorem atPoint (e : Same (J ·ₗ X) S) (b : Lines F n S t)
    (d : Switches (action F n H J) k) : UniversalAt X k := by
  have g := transport e b H
  exact (Axes.switch (m := lift H J t) (X := X) (Y := X) (k := k)
    ⟨fun h => d.1 ((g _).1.mp h),(g _).1.mpr d.2⟩
    ⟨fun h => d.1 ((g _).2.mp h),(g _).2.mpr d.2⟩).elim id id


end FrontierResearch.UniformViews.Transfer
