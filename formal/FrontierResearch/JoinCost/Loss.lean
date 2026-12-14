import FrontierResearch.JoinCost.Grid
import FrontierResearch.FiniteReturn.General
import FrontierResearch.VisibleRecursion.Rates

/-! The difference between two least directed costs.
An extra common application can only decrease the second minimum. -/
namespace FrontierResearch.JoinCost.Loss
open T Directed.Budget VisibleRecursion.Rates Injective
open FrontierResearch.JoinCost.Zero (Genuine)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F X Y V : Closed} {h k i j b c m n : Nat}

abbrev slow (F : Closed) (h : Nat) := Directed.Delay.point h F

def Least (X Y : Closed) (i : Nat) :=
  Compare i X Y ∧ ∀ j, j < i → ¬ Compare j X Y

theorem minimum (a : Beta X Y) : ∃ i, Least X Y i := by
  obtain ⟨_,t⟩ := compareIff.mp a
  exact FiniteReturn.General.least t

theorem le (a : Least X Y i) (r : Compare j X Y) : i ≤ j :=
  Nat.le_of_not_lt fun t => a.2 _ t r

def Drop (F X Y : Closed) (m : Nat) :=
  ∃ i j, Least X Y i ∧ Least (F ·ₗ X) (F ·ₗ Y) j ∧ i = j+m

theorem measured (F : Closed) (a : Beta X Y) : ∃ m, Drop F X Y m := by
  obtain ⟨i,p⟩ := minimum a
  obtain ⟨j,q⟩ := minimum (Beta.app (Beta.refl (m := F)) a)
  have r := le q (under p.1 F 1)
  exact ⟨i-j,i,j,p,q,by omega⟩

theorem powers (d : Drop F X Y m) (i : Nat) (p : Least X Y i) :
    ∃ j, j+m = i ∧ ∀ H : Closed, ∀ n : Nat,
      Compare j (H ·ₗ it F (n+1) X) (H ·ₗ it F (n+1) Y) := by
  obtain ⟨a,b,t,q,r⟩ := d
  have s := le p t.1
  have u := le t p.1
  refine ⟨b,by omega,fun H n => ?_⟩
  rw [Nat.add_comm n 1,itAdd,itAdd]
  exact under (under q.1 F n) H 1

def Band (F : Closed) (b : Nat) :=
  ∀ h k, h ≠ k → ∀ m, Drop F (slow F h) (slow F k) m → h ≤ m+b ∧ m ≤ h+b

theorem uniform (f : Genuine F) : ∃ b, Band F b := by
  obtain ⟨b,s⟩ := Grid.shift f
  refine ⟨b,?_⟩
  rintro h k d m ⟨i,j,p,q,t⟩
  obtain ⟨_,l,r⟩ := p.1
  obtain ⟨c,w⟩ := count r
  obtain ⟨u,_,e,_,_,x,y⟩ := (s h k d i c).1 ⟨_,l,w⟩
  have g := le q (j := u) ⟨_,x,erase y⟩
  obtain ⟨_,l1,r1⟩ := q.1
  obtain ⟨c1,w1⟩ := count r1
  obtain ⟨_,x1,y1⟩ := (s h k d j c1).2 ⟨_,l1,w1⟩
  have z := le p (j := j+b+h) ⟨_,x1,erase y1⟩
  omega

theorem target (f : Genuine F) (a : Fixed F Y) :
    ∃ b, ∀ h m, Drop F (slow F h) Y m → h ≤ m+b ∧ m ≤ h+b := by
  obtain ⟨c,u⟩ := Restart.decoder F
  obtain ⟨v,q⟩ := compareIff.mp a
  have t : ∃ T l r, Delay.Blocks F T ∧ Compare l Y T ∧ Compare r T (F ·ₗ Y) := by
    by_cases e : OpenLabels.Wait.Zero Y
    · obtain ⟨i,p⟩ := compareIff.mp a.symm
      exact ⟨_,i,0,Delay.zeroBlock f e,p,_,.done,.refl⟩
    · have k : ∃ x, Red Y (lam x) :=
        Classical.byContradiction fun g => e (fun _ d => g ⟨_,d⟩)
      obtain ⟨x,d⟩ := k
      obtain ⟨i,p⟩ := count d
      obtain ⟨j,z⟩ := compareIff.mp (d.sound.symm.trans a.symm)
      exact ⟨lam x,i,j,Delay.lambdaBlock,⟨_,p,.refl⟩,z⟩
  obtain ⟨_,l,r,z,p,o⟩ := t
  refine ⟨l+r+c+v,?_⟩
  rintro h m ⟨i,j,g,k,e⟩
  obtain ⟨_,w,y⟩ := Delay.shorter z (g.1.right p)
  have s := le k (y.right o)
  have d := le g ((Restart.upper (u h) k.1).right q)
  omega

end FrontierResearch.JoinCost.Loss
