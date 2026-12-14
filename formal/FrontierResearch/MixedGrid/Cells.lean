import FrontierResearch.MixedGrid.Sample
import FrontierResearch.MixedGrid.Graph

/-! Data pairs, ordered mixed inputs and witnesses excluding both transpose identities. -/
namespace FrontierResearch.MixedGrid.Cells
open T Slots Projection SwapLabels
open Injective (boxCongr fstBox sndBox)
open Graph Sample RawChange.Ground
local infixl:70 " ·ₗ " => T.app

variable {C H : Closed} {p q : Raw}

def name (C : Closed) (p : Raw) := label C p.1 p.2
def dataAt (C : Closed) (p : Raw) := out C p.1 p.2
def result (C H : Closed) (p q : Raw) := cell H (name C p) (name C q)
def invert (g : Obs) : Obs := fun p q => L ·ₗ g p q

def OnGraph (C H : Closed) :=
  ∀ p : Raw, Beta (result C H p p.swap) (dataAt C p)

def LeftOnly (C H : Closed) :=
  ∀ p q, Beta (result C H p q) (dataAt C p)

def RightOnly (C H : Closed) :=
  ∀ p q, Beta (result C H p q) (dataAt C q.swap)

theorem onPairs (h : Corrects C H) : OnGraph C H := fun _ => h.2 _ _

theorem transport (C H : Closed) : respects (result C H) :=
  fun {_} t {_ _ _ _} e f a b => context t H (boxEq t (labels t e f) (labels t a b))

theorem mirror {f : Obs} (b : respects f) : respects (invert f) :=
  fun {_} t {_ _ _ _} e g a d => context t L (b t e g a d)

theorem rightAction (h : OnGraph C H) (p : Raw) :
    Beta (result C H p.swap p) (dataAt C p.swap) := h p.swap

theorem direct (h : OnGraph C H) (e : Beta (name C q) (name C p.swap)) :
    Beta (result C H p q) (dataAt C p) :=
  (Beta.app .refl (boxCongr .refl e)).trans (h p)

theorem atAnchor (r : Realizes 1 C) (h : OnGraph C H) (d : Fin 2) :
    Beta (cell H (rep C d) (rep C d)) (pointAt C d) := by
  have e := (r _ _ _ _).mpr (pairRelSwapSelf d)
  exact (Beta.app .refl (boxCongr .refl e)).trans
    ((h (witness 0,witness d.val)).trans (encCongr .refl e.symm))

theorem diagonal (r : Realizes 1 C) (h : Corrects C H) :
    ∃ p, ¬ Beta (result C H p p) (L ·ₗ result C H p p) := by
  obtain ⟨z,g⟩ := CycleInputs.guard r
  let p := atIndex z 0
  have reach (d : Fin 2) : CycleInputs.Reaches C z 0 (result C H p p) d := by
    refine ⟨d,?_⟩
    intro t e
    have u : Equations.Extend z t p.1 (witness 0) :=
      .chain (.apply e (.base .refl)) (.base (fstBox _ _))
    have v : Equations.Extend z t p.2 (witness d.val) :=
      .chain (.apply e (.base .refl)) (.base (sndBox _ _))
    have b : Equations.Extend z t (name C p) (rep C d) := labels (generated _) u v
    exact .chain (.apply (.base .refl) (boxEq (generated _) b b))
      (.base (atAnchor r (onPairs h) d))
  have s : CycleInputs.Spans 1 C z 0 (result C H p p) :=
    ⟨0,1,by decide,reach 0,reach 1⟩
  exact ⟨p,fun e => (CycleInputs.cycle r g s (h.1 _ _)).1 e.symm⟩

theorem transpose (r : Realizes 1 C) (h : OnGraph C H) :
    ¬ ∀ a b, Beta (result C H a b) (result C H b a) := by
  obtain ⟨x,y,e⟩ := proper r
  let p : Raw := (x,y)
  intro k
  exact e (recover ((h p).symm.trans ((k p p.swap).trans (rightAction h p)))).1

theorem projectionsExclusive (r : Realizes 1 C) (a : LeftOnly C H) (b : RightOnly C H) :
    False := by
  obtain ⟨x,y,e⟩ := proper r
  let p : Raw := (x,y)
  exact e (recover ((a p p).symm.trans (b p p))).1

theorem scalarLeft (h : Corrects C H) (a : LeftOnly C H) :
    Single C (unary H ident) :=
  ⟨fun x => (h.1 _ _).transport (unaryApply _ _ x),fun x y =>
    (unaryApply _ _ _).trans ((Beta.app .refl (boxCongr .refl (identFixed _))).trans
      (a (x,y) (x,y)))⟩

theorem scalarRight (h : Corrects C H) (b : RightOnly C H) :
    Single C (after (unary H ident)) := by
  have u (x : Closed) := (h.1 _ _).transport (unaryApply H ident x)
  refine ⟨fun x => (involution (u x)).1.transport (afterApply _ _),?_⟩
  intro x y
  have d := (unaryApply H ident (label C x y)).trans
    ((Beta.app .refl (boxCongr .refl (identFixed _))).trans (b (x,y) (x,y)))
  exact (afterApply _ _).trans (exchange d)

end FrontierResearch.MixedGrid.Cells
