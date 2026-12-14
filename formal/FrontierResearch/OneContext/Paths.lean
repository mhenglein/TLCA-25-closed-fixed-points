import FrontierResearch.RawChange.Ground

namespace FrontierResearch.OneContext.Paths
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

/-- Single directed change at the argument of one closed function. -/
def Step (s t x y : Closed) :=
  ∃ f : Closed, Beta (f ·ₗ s) x ∧ Beta (f ·ₗ t) y

/-- Closure under application and transitivity. No converse rule. -/
inductive Path (s t : Closed) : Rel where
  | base {x y} : Beta x y → Path s t x y
  | edge : Path s t s t
  | chain {x y z} : Path s t x y → Path s t y z → Path s t x z
  | apply {x y u v} : Path s t x y → Path s t u v → Path s t (x ·ₗ u) (y ·ₗ v)

def WithRange (C s t x y : Closed) :=
  ∃ f : Closed, (∀ w, InRange C (f ·ₗ w)) ∧ Beta (f ·ₗ s) x ∧ Beta (f ·ₗ t) y

/-- A different operation is allowed for each datum. Only the axes matter. -/
def Units (C : Closed) := ∀ z, InRange C z → ∃ m : Closed, ∀ x, InRange C x →
  Beta (m ·ₗ x ·ₗ z) x ∧ Beta (m ·ₗ z ·ₗ x) x

variable {s t x y z u v C R : Closed}

theorem constant (e : Beta x y) : Step s t x y :=
  ⟨const x,constApply x s,(constApply x t).trans e⟩

theorem direct (s t : Closed) : Step s t s t :=
  ⟨ident,identFixed s,identFixed t⟩

theorem carry (p : Step s t x y) (f : Closed) : Step s t (f ·ₗ x) (f ·ₗ y) := by
  obtain ⟨g,a,b⟩ := p
  exact ⟨plugArg f g,(argEq _ _ _).trans (.app .refl a),(argEq _ _ _).trans (.app .refl b)⟩

theorem move (p : Step s t x y) (l : Beta x u) (r : Beta y v) : Step s t u v := by
  obtain ⟨f,a,b⟩ := p
  exact ⟨f,a.trans l,b.trans r⟩

theorem back (p : Step s t x y) : Step t s y x := by
  obtain ⟨f,l,r⟩ := p
  exact ⟨f,r,l⟩

theorem shrink (p : Step s t x y) (q : Step x y u v) : Step s t u v := by
  obtain ⟨f,l,r⟩ := q
  exact move (carry p f) l r

theorem path (p : Step s t x y) : Path s t x y := by
  obtain ⟨f,l,r⟩ := p
  exact .chain (.base l.symm) (.chain (.apply (.base (.refl (m := f))) .edge) (.base r))

theorem guard (d : Retracts C R) (l : InRange C x) (r : InRange C y)
    (p : Step s t x y) : WithRange C s t x y := by
  obtain ⟨f,a,b⟩ := p
  refine ⟨plugArg R f,?_,(argEq _ _ _).trans ((Beta.app .refl a).trans (d.2 _ l)),
    (argEq _ _ _).trans ((Beta.app .refl b).trans (d.2 _ r))⟩
  exact fun w => (d.1 _).transport (argEq _ _ _)

theorem forget (p : WithRange C s t x y) : Step s t x y := by
  obtain ⟨f,_,a,b⟩ := p
  exact ⟨f,a,b⟩

def glue (m f g : Closed) :=
  lam (ren some m ·ₗ (ren some f ·ₗ var none) ·ₗ (ren some g ·ₗ var none))

theorem glued (m f g a : Closed) :
    Beta (glue m f g ·ₗ a) (m ·ₗ (f ·ₗ a) ·ₗ (g ·ₗ a)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel]
  exact .refl

theorem combine (k : Units C) (l : InRange C x) (j : InRange C y) (r : InRange C z)
    (p : Step s t x y) (q : Step s t y z) : Step s t x z := by
  obtain ⟨m,h⟩ := k y j
  obtain ⟨f,a,b⟩ := p
  obtain ⟨g,c,d⟩ := q
  exact ⟨glue m f g,(glued _ _ _ _).trans ((Beta.app (.app .refl a) c).trans (h x l).1),
    (glued _ _ _ _).trans ((Beta.app (.app .refl b) d).trans (h z r).2)⟩

end FrontierResearch.OneContext.Paths
