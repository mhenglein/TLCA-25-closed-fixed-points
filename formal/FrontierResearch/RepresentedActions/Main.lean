import FrontierResearch.RepresentedActions.Paths
import FrontierResearch.Spectrum

/-! What the construction does for two targets, including the exact
    remaining condition on any proposed replacement. -/
namespace FrontierResearch.RepresentedActions.Main
open T Stages Recurrence LiteralReturn Tags Cover Choice Delay Histories
open Injective (box subBox boxCongr project it itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q : Closed} {c : Stages.Data} {i j k : Nat}

variable {s : System α} {W : Closed} {a b : α}

def Pair (s : System α) (a b : α) :=
  a ≠ b ∧ ∀ x, s.step x = x ↔ x = a ∨ x = b

variable (m : Menu s c)
include m

theorem copyFixed (f : Correct s c W) (x : α) :
    Fixed W (copy s c x) ↔ s.step x = x :=
  ⟨fun e => (Cover.eq m).mp ((f x).symm.trans e),fun e => (f x).trans ((Cover.eq m).mpr e)⟩

theorem insideIff (p : Pair s a b) (f : Correct s c W) (X : Closed) :
    inside s c X ∧ Fixed W X ↔ Beta X (copy s c a) ∨ Beta X (copy s c b) := by
  constructor
  · rintro ⟨⟨x,e⟩,h⟩
    rcases (p.2 x).mp ((copyFixed m f x).mp ((Spectrum.fixedCongr .refl e).mp h))
      with rfl | rfl
    · exact .inl e
    · exact .inr e
  · rintro (e|e)
    · exact ⟨⟨_,e⟩,(Spectrum.fixedCongr .refl e).mpr
        ((copyFixed m f _).mpr ((p.2 _).mpr (.inl rfl)))⟩
    · exact ⟨⟨_,e⟩,(Spectrum.fixedCongr .refl e).mpr
        ((copyFixed m f _).mpr ((p.2 _).mpr (.inr rfl)))⟩

theorem targets (p : Pair s a b) (f : Correct s c W) :
    Fixed W (copy s c a) ∧ Fixed W (copy s c b) ∧ ¬Beta (copy s c a) (copy s c b) :=
  ⟨(copyFixed m f _).mpr ((p.2 _).mpr (.inl rfl)),
    (copyFixed m f _).mpr ((p.2 _).mpr (.inr rfl)),
    fun e => p.1 ((Cover.eq m).mp e)⟩

theorem criterion (p : Pair s a b) (f : Correct s c W) :
    Spectrum.Two W (copy s c a) (copy s c b) ↔ ∀ X, Fixed W X → inside s c X := by
  constructor
  · exact fun d X h => ((insideIff m p f X).mpr ((d.2 X).mp h)).1
  intro all
  exact ⟨(targets m p f).2.2,fun X => ⟨fun h => (insideIff m p f X).mp ⟨all X h,h⟩,
    fun d => ((insideIff m p f X).mpr d).2⟩⟩

theorem actual (p : Pair s a b) (inj : ∀ x y, s.step x = s.step y → x = y) :
    Injective.OneToOne (action c) ∧
    (∀ X, inside s c X ∧ Fixed (action c) X ↔
      Beta X (copy s c a) ∨ Beta X (copy s c b)) ∧
    (∃ z : Nat → Closed, (∀ i, Fixed (action c) (z i) ∧ ¬inside s c (z i)) ∧
      ∀ i j, i ≠ j → ¬Beta (z i) (z j)) :=
  ⟨Range.injection m inj,insideIff m p (step m),Outside.seed c,
    fun i => ⟨Outside.seedFixed c i,Outside.miss m.toTape i⟩,
    fun _ _ => Outside.diff m.toTape⟩

end FrontierResearch.RepresentedActions.Main
