import FrontierResearch.OrdinaryLimits.Ground

/-! One branch inserts the new operation, one recovers the old operation.
    The surrounding term is independent of the approximant on both branches. -/
namespace FrontierResearch.OrdinaryLimits.Switch
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Thin Sequence Ground
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}
variable {G H U V : Closed → Closed} {q : Nat → Closed}

open DeedBox.Missed (post applyPost)

def put (t : Closed) := post K (post K t)
def extract (x : Closed) := x ·ₗ ident ·ₗ ident ·ₗ ident
def mix (x y : Closed) := x ·ₗ const K ·ₗ x ·ₗ (K ·ₗ y)
def input (U : Closed → Closed) (x : Closed) := mix x (U (extract x))
def add (H U : Closed → Closed) (x : Closed) := H (input U x)
def write (f : Closed) : Closed :=
  lam (var none ·ₗ ren some (const (K : Closed)) ·ₗ var none ·ₗ
    (ren some (K : Closed) ·ₗ (ren some f ·ₗ
      (var none ·ₗ ren some ident ·ₗ ren some ident ·ₗ ren some ident))))

theorem drop (x y : Closed) : Beta (K ·ₗ x ·ₗ y) x :=
  (Beta.app Beta.root .refl).trans (constApply _ _)

theorem two (t x a b : Closed) : Beta (put t ·ₗ x ·ₗ a ·ₗ b) (t ·ₗ x) := by
  have m : Beta (put t ·ₗ x) (K ·ₗ (K ·ₗ (t ·ₗ x))) :=
    (applyPost _ _ _).trans (.app .refl (applyPost _ _ _))
  exact (Beta.app (.app m .refl) .refl).trans
    ((Beta.app (drop _ _) .refl).trans (drop _ _))

theorem left (U : Closed → Closed) (x : Closed) : Beta (input U (put K ·ₗ x)) x :=
  (Beta.app (two _ _ _ _) .refl).trans (drop _ _)

theorem read (x : Closed) : Beta (extract (put L ·ₗ x)) x := by
  apply Beta.trans (Beta.app (two _ _ _ _) .refl)
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [wrapSub]
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact identFixed _

theorem right (a : Local U) (x : Closed) : Beta (input U (put L ·ₗ x)) (U x) := by
  apply Beta.trans (Beta.app (two _ _ _ _) .refl)
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [wrapSub]
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact (drop _ _).trans (Ground.congr a (read _))

theorem keep (U : Closed → Closed) (a b : Closed) :
    Beta (input U (enc a b)) (enc a b) := by
  have e : Beta (enc a b ·ₗ const K) K :=
    (OrdinaryInterpolation.Copy.shift _ _ _).trans (constApply _ _)
  exact (Beta.app (.app e .refl) .refl).trans (drop _ _)

theorem fixed (U : Closed → Closed) (b : Local U) (d : InRange C x) :
    Beta (input U x) x := by
  obtain ⟨u,v,e⟩ := rangeIff.mp d
  have m : Beta (extract x) (extract (out C u v)) := .app (.app (.app e .refl) .refl) .refl
  exact (Beta.app (.app (.app e .refl) e) (.app .refl (Ground.congr b m))).trans
    ((keep _ _ _).trans e.symm)

theorem writeApply (e : Beta (h ·ₗ extract x) (U (extract x))) :
    Beta (write h ·ₗ x) (input U x) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact .app .refl (.app .refl e)

end FrontierResearch.OrdinaryLimits.Switch
