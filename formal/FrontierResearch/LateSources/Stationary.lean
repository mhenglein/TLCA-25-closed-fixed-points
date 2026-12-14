import FrontierResearch.LateSources.Duo
import FrontierResearch.LateSources.Cover

/-! A sufficient condition for unequal stationary pairs. No enumeration
or choice of a single diagonal value is required. -/
namespace FrontierResearch.LateSources.Stationary
open T Stages Directed.Budget InnerDelay.Paths DiagonalTest.Steps Duo
open Injective (box)
set_option autoImplicit false
variable {c : Data} {h i j b : Nat} {x y z u v : Closed} {S : Closed → Prop}

/-- Only literal sources that are themselves fixed on the diagonal
require a cheap step. The target may leave that class. -/
def Bound (c : Data) (S : Closed → Prop) (b : Nat) : Prop :=
  ∀ z, S z → Beta z (cell c z z) →
    ∃ u v, Price c b z (box u v) ∧ (Beta z u → Beta z v → S u)

theorem price (p : Compare i x (cell c u v)) : Price c i x (box u v) := by
  obtain ⟨t,q⟩ := Cover.cellHead c u v
  obtain ⟨_,g,d⟩ := churchRosser.mp (p.sound.trans q.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder d
  obtain ⟨_,s,a⟩ := WeakHead.factor g
  cases a with
  | lam _ => exact ⟨_,s,p.left s.red⟩

theorem source (e : Prints c S) (q : Bound c S b) (l : b < h)
    (p : Slow c h x y) (eq : Beta x y) {z : Closed} {i : Nat} (m : S z) (d : Compare i x z) : False := by
  have ux := d.sound
  have uy := eq.symm.trans ux
  have f := (unfoldSlow p).sound.trans (DiagonalTest.Steps.congr c ux uy)
  obtain ⟨u,v,s,k⟩ := q z m (ux.symm.trans f)
  obtain ⟨r,lt,a|⟨t,st,w,_⟩⟩ := Duo.step e p d s l
  · exact source e q l p eq (k (ux.symm.trans a.1.sound) (uy.symm.trans a.2.sound)) a.1
  · exact source e q l p eq st w
termination_by i

/-- A fast first coordinate cannot coincide with the slow one.
Even a diagonal meeting on the way back gives a new source. -/
theorem avoid (e : Prints c S) (q : Bound c S b) (l : b < h)
    (p : Slow c h x y) (s : Price c j z (box z v)) (m : j < h)
    {i : Nat} (d : Compare i x z) : False := by
  obtain ⟨r,lt,a|⟨t,st,w,k⟩⟩ := Duo.step e p d s m
  · exact avoid e q l p s m a.1
  · exact source e q l p (w.sound.trans k.sound.symm) st w
termination_by i

theorem separate (e : Prints c S) (q : Bound c S b) (l : b < h)
    (p : Slow c h x y) (s : Price c j z (box z v)) (m : j < h) : ¬ Beta x z := by
  intro a
  obtain ⟨_,d⟩ := compareIff.mp a
  exact avoid e q l p s m d

end FrontierResearch.LateSources.Stationary
