import FrontierResearch.OrdinaryInterpolation.Stream

/-! The very same inputs work independently of the classifier. A map fixing
    every two-slot term can run any one closed program on the copied input. -/
namespace FrontierResearch.OrdinaryInterpolation.Copy
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation OrdinaryInterpolation.Stream
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}

open DeedBox.Missed (post applyPost)
open StreamGap (select selectRun)

def key : Nat → Closed
  | 0 => select ident
  | i+1 => post (select ident) (post (select ident) (key i))

theorem more (i : Nat) (w : Closed) :
    Beta (key (i+1) ·ₗ w) (key i ·ₗ w ·ₗ ident ·ₗ ident) := by
  rw [key]
  exact (applyPost _ _ _).trans ((selectRun _ _).trans
    (.app ((applyPost _ _ _).trans (selectRun _ _)) .refl))

theorem feed {v : Nat → Closed} (p : Feeds v) (i : Nat) :
    Beta (key i ·ₗ const (v 0)) (v i) := by
  induction i with
  | zero => exact (selectRun _ _).trans (constApply _ _)
  | succ i h => exact (more _ _).trans ((Beta.app (.app h .refl) .refl).trans (p.1 i))

theorem shift (a b t : Closed) : Beta (enc a b ·ₗ t) (t ·ₗ enc b a) := by
  apply Beta.trans (Beta.app (unroll _ _).sound .refl)
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact .refl

theorem odd (i : Nat) (a b : Closed) : Beta (key i ·ₗ enc b a) (enc a b) := by
  have one (x y : Closed) : Beta (enc x y ·ₗ ident) (enc y x) :=
    (shift _ _ _).trans (identFixed _)
  induction i with
  | zero => exact (selectRun _ _).trans (one _ _)
  | succ i h => exact (more _ _).trans ((Beta.app (.app h .refl) .refl).trans
      ((Beta.app (one _ _) .refl).trans (one _ _)))

def copy (z : Closed) : Closed :=
  lam (lam (var none ·ₗ ren some (ren some (const z)) ·ₗ
    ren some (ren some (const (I : Closed))) ·ₗ var (some none)))

theorem useCopy (z x u : Closed) :
    Beta (copy z ·ₗ x ·ₗ u) (snd (u ·ₗ const z) ·ₗ x) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub,BohmSeed.shift]
  apply Beta.trans Beta.root
  simp only [sub,up,plug,cancel]
  exact .refl

def Works (E : Closed) :=
  ∀ t : Closed, ∃ W : Closed, (∀ a b, Fixed W (enc a b)) ∧
    ∀ x, Beta (W ·ₗ (E ·ₗ x)) (t ·ₗ x)

theorem universal : ∃ E, Works E := by
  obtain ⟨v,p⟩ := existsStream
  refine ⟨copy (v 0),?_⟩
  intro t
  obtain ⟨i,b⟩ := p.2 t
  refine ⟨select (key i),fun a b => (selectRun _ _).trans ((shift _ _ _).trans (odd _ _ _)),?_⟩
  intro x
  exact (selectRun _ _).trans ((useCopy _ _ _).trans (.app
    ((Beta.app (feed p i) .refl).trans b) .refl))

theorem protect (keep : ∀ a b, Fixed w (enc a b)) (x : Closed) (d : InRange C x) :
    Fixed w x := by
  obtain ⟨a,b,h⟩ := rangeIff.mp d
  exact (Beta.app .refl h).trans ((keep _ _).trans h.symm)

theorem injective (p : Works g) (e : Beta (g ·ₗ x) (g ·ₗ y)) : Beta x y := by
  obtain ⟨_,_,b⟩ := p ident
  exact (identFixed x).symm.trans ((b _).symm.trans
    ((Beta.app .refl e).trans ((b _).trans (identFixed _))))

theorem disjoint (p : Works g) (a b x : Closed) : ¬ Beta (g ·ₗ x) (enc a b) := by
  intro e
  have all (t : Closed) : Beta (enc a b) t := by
    obtain ⟨W,h,j⟩ := p (const t)
    exact (h a b).symm.trans ((Beta.app .refl e.symm).trans ((j _).trans (constApply _ _)))
  exact witnessNe (i := 0) (j := 1) (by decide) ((all _).symm.trans (all _))

end FrontierResearch.OrdinaryInterpolation.Copy
