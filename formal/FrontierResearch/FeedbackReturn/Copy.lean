import FrontierResearch.FeedbackReturn.Count

/-! An exact embedded classifier with both data equations and the full
    invariant-range count. No number of the displayed steps covers its data. -/
namespace FrontierResearch.FeedbackReturn.Copy
open T Factor Slots Projection SwapLabels Orbit Range Delay Count
local infixl:70 " ·ₗ " => T.app

open Injective (box subBox boxCongr project)
variable {C J X : Closed} {seq : Nat → Closed} {n : Nat}

/-- No reduct of any old label is an abstraction. -/
def Zeros (C : Closed) :=
  ∀ a b v, ¬ Red (label C a b) (lam v)

theorem start (z : Zeros C) (a b : Closed) : Start (out C a b) := by
  intro A B D E h
  obtain ⟨_,l,r⟩ := churchRosser.mp (recover h).1
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact z a b _ l

def copy (J C : Closed) : Closed :=
  lam (box (ren some (call J) ·ₗ (ren some (P C) ·ₗ var none)) (ren some (tick J)))

theorem applyCopy (J C a b : Closed) :
    Beta (label (copy J C) a b) (labelAt J (out C a b)) := by
  apply Beta.trans Beta.root
  rw [subBox,sub,sub,cancel,cancel,cancel]
  have p := applyP C (box a b)
  have f := boxCongr (Injective.fstBox a b) (Injective.sndBox a b)
  have g := boxCongr (Injective.sndBox a b) (Injective.fstBox a b)
  exact boxCongr (.app .refl (p.trans (encCongr (.app .refl f) (.app .refl g)))) .refl

theorem outCopy (J C a b : Closed) :
    Beta (out (copy J C) a b) (finish J (out C a b)) :=
  encCongr (applyCopy _ _ _ _) ((applyCopy _ _ _ _).trans (labelCongr _ (swap _ _).symm))

theorem inside (i : InRange (copy J C) X) : Wide J X := by
  obtain ⟨a,b,e⟩ := rangeIff.mp i
  exact ⟨_,⟨_,_,.refl⟩,e.trans (outCopy _ _ _ _)⟩

theorem exactCopy (J : Closed) (z : Zeros C) (r : Realizes n C) :
    Realizes n (copy J C) := by
  intro a b c d
  constructor
  · intro e
    have u := project ((applyCopy _ _ _ _).symm.trans (e.trans (applyCopy _ _ _ _)))
    have f := (starts (start z a b) (start z c d)).mp u.1
    exact (r _ _ _ _).mp (recover f).1
  · intro e
    have f := (r _ _ _ _).mpr e
    have u := encCongr f (SwapLabels.reverse r f)
    exact (applyCopy _ _ _ _).trans ((labelCongr _ u).trans (applyCopy _ _ _ _).symm)

theorem dataStep (h : Clock J seq) (i : InRange (copy J C) X) :
    Fixed (op J) X ∧ Beta (after (op J) ·ₗ X) (L ·ₗ X) :=
  let t := (fixed h).mpr (inside i)
  ⟨t,(afterApply _ _).trans (.app .refl t)⟩

theorem dataCount (h : Clock J seq) (z : Zeros C) (r : Realizes n C) :
    Exactly (fun X => InRange (copy J C) X ∧ Fixed (after (op J)) X) (n+1) := by
  have t := exactCopy J z r
  refine ⟨_,pointAtDistinct t,fun X => ?_⟩
  rw [← restrictedIff t X]
  constructor
  · exact fun ⟨i,f⟩ => ⟨i,((dataStep h i).2).symm.trans f⟩
  exact fun ⟨i,f⟩ => ⟨i,(dataStep h i).2.trans f⟩

theorem misses (z : Zeros C) (J : Closed) (i : Nat) (b : Closed) :
    ¬ InRange (copy J C) (finish J (enc (witness i) b)) := by
  intro t
  obtain ⟨x,y,e⟩ := rangeIff.mp t
  have d := (project (recover (e.trans (outCopy _ _ _ _))).1).1
  have f := (recover ((starts (startTag i b) (start z x y)).mp d)).1
  obtain ⟨_,l,r⟩ := churchRosser.mp f
  obtain ⟨_,rfl,_⟩ := Shorten.binder l
  exact z x y _ r

theorem leaks (h : Clock J seq) (z : Zeros C) (i : Nat) :
    let y := finish J (base i)
    Fixed (after (op J)) y ∧ ¬ InRange (copy J C) y ∧
      ∀ k Y, Path J y k Y → Beta Y y := by
  have w : Wide J (finish J (base i)) := ⟨_,⟨_,_,.refl⟩,.refl⟩
  have f := (fixedSource h (show Slot (base i) from ⟨_,_,.refl⟩)).mpr (fixedControl _)
  refine ⟨f,misses z _ _ _,fun k Y t => ?_⟩
  rcases oriented t with e|⟨_,e⟩
  · exact e.trans (w.stays h k)
  exact e.trans ((Beta.app .refl (w.stays h k)).trans ((fixedAfter h).mp f).2)

theorem omegaNoFixed (h : Clock J seq) : ¬ Fixed (after (op J)) omegaTerm := by
  intro f
  obtain ⟨a,b,d⟩ := ((fixedAfter h).mp f).1.slot
  obtain ⟨_,l,r⟩ := churchRosser.mp (d.trans (unroll _ _).sound)
  obtain ⟨_,e,_⟩ := Shorten.binder r
  cases omegaControl.2.1 _ l
  cases e

end FrontierResearch.FeedbackReturn.Copy
