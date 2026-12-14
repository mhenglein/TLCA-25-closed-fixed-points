import FrontierResearch.OneContext.Paths

namespace FrontierResearch.OneContext.Directed
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open Paths
variable {s t a b x y z C R : Closed}

/-- Test every observation, including those whose uncorrected values
    at intermediate arguments are outside the data. -/
def Observes (R s t x y : Closed) :=
  ∀ f : Closed, Step s t (R ·ₗ (f ·ₗ x)) (R ·ₗ (f ·ₗ y))

theorem start (h : Step s t x y) : Observes R s t x y :=
  fun f => carry (carry h f) R

theorem chain (d : Retracts C R) (k : Units C)
    (p : Observes R s t x y) (q : Observes R s t y z) :
    Observes R s t x z :=
  fun f => combine k (d.1 _) (d.1 _) (d.1 _) (p f) (q f)

theorem apply (d : Retracts C R) (k : Units C)
    (p : Observes R s t a b) (q : Observes R s t x y) :
    Observes R s t (a ·ₗ x) (b ·ₗ y) := by
  refine chain (y := b ·ₗ x) d k ?_ ?_
  · exact fun f => move (p (plugFn f x)) (.app .refl (fnEq _ _ _)) (.app .refl (fnEq _ _ _))
  · exact fun f => move (q (plugArg f b)) (.app .refl (argEq _ _ _)) (.app .refl (argEq _ _ _))

theorem observe (d : Retracts C R) (k : Units C) (p : Path s t x y) :
    Observes R s t x y := by
  induction p with
  | base e => exact start (constant e)
  | edge => exact start (direct _ _)
  | chain _ _ l r => exact chain d k l r
  | apply _ _ l r => exact apply d k l r

theorem recover (d : Retracts C R) (l : InRange C x) (r : InRange C y)
    (p : Observes R s t x y) : Step s t x y :=
  move (p ident) ((Beta.app .refl (identFixed x)).trans (d.2 _ l))
    ((Beta.app .refl (identFixed y)).trans (d.2 _ r))

theorem collapse (d : Retracts C R) (k : Units C) (l : InRange C x) (r : InRange C y) :
    Path s t x y ↔ Step s t x y :=
  ⟨fun p => recover d l r (observe d k p),path⟩

theorem criterion (d : Retracts C R) (k : Units C) (l : InRange C x) (r : InRange C y) :
    Path s t x y ↔ WithRange C s t x y :=
  ⟨fun p => guard d l r ((collapse d k l r).mp p),fun q => path (forget q)⟩

theorem required {U V : Closed} (e : Realizes 1 C) (h : Laws C U V)
    (k : Units C) (l : InRange C x) (r : InRange C y) :
    Path s t x y ↔ WithRange C s t x y :=
  criterion (sufficient e h) k l r

end FrontierResearch.OneContext.Directed
