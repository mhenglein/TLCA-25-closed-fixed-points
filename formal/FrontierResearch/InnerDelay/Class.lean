import FrontierResearch.InnerDelay.Drop
import FrontierResearch.FixedDescent.Live

/-! One fixed class contains literal ends that defeat all budgets even
after the initial head prefix. The same end must resist all cheap targets. -/
namespace FrontierResearch.InnerDelay.Class
open Inside Paths Drop
open T Stages Directed Directed.Budget Directed.Project
set_option autoImplicit false
variable {c : Data} {X Y Z : Closed} {u : Body} {h b i r : Nat}

theorem distant (z : Near c h r Z) (a : WeakHead.Path Z (lam u))
    (p : Compare i (lam u) X) (q : Price c b X X) : h ≤ i+b := by
  by_cases l : b < h
  · obtain ⟨k,d,t⟩ := forced ((skip z.2.1 a).right p) q l
    have f := z.2.2 k d
    omega
  · omega

theorem stop (z : Near c h r Z) (l : b < h) :
    ¬ Walk c b (r+1) 0 Z := by
  intro d
  have a := budget l z z.2.1 (by omega) d
  have g := Nat.mul_le_mul_left (r+1) (show 1 ≤ h-b by omega)
  rw [Nat.mul_one] at g
  omega

/-- The class is independent of the requested budget. The actual end,
its delay and the length of the failed path can depend on the budget. -/
theorem obstruction (w : ¬ Infinite (classifier c)) :
    ∃ X, Fixed (classifier c) X ∧ ∀ b, ∃ h r Z,
      b < h ∧ Beta X (Inside.point c h) ∧ Near c h r Z := by
  obtain ⟨j,d⟩ := FixedDescent.Live.repeated (s := Inside.point c) (fixed c) w
  obtain ⟨k,q⟩ := somePrice (fixed c j)
  refine ⟨Inside.point c j,fixed c j,fun b => ?_⟩
  obtain ⟨h,l,e⟩ := d (k+b+1)
  obtain ⟨_,t⟩ := compareIff.mp e.symm
  obtain ⟨_,g,_⟩ := forced t q (by omega)
  obtain ⟨r,Z,z⟩ := minimum g
  exact ⟨h,r,Z,by omega,e,z⟩

theorem oneClass (w : ¬ Infinite (classifier c)) :
    ∃ X, Fixed (classifier c) X ∧ ∀ b, ∃ Z n,
      End c Z ∧ Beta X Z ∧ (∀ Y, End c Y → ¬ Price c b Z Y) ∧
      (∀ t, WeakHead.Path Z (lam t) → ∀ Y, Price c b Y Y → ¬ Compare b (lam t) Y) ∧
      ¬ Walk c b n 0 Z := by
  obtain ⟨X,f,d⟩ := obstruction w
  refine ⟨X,f,fun b => ?_⟩
  obtain ⟨h,r,Z,l,e,z⟩ := d (b+b)
  refine ⟨Z,r+1,z.1,e.trans z.2.1.sound,?_,?_,stop z (by omega)⟩
  · intro Y y q
    have := stepBound z y q
    omega
  · intro t a Y q p
    exact (Nat.not_le_of_lt l) (distant z a p q)

theorem localBound (p : ∀ X, Fixed (classifier c) X →
    ∃ b, ∀ Z, End c Z → Beta X Z → ∀ n, Walk c b n 0 Z) :
    Infinite (classifier c) := by
  apply Classical.byContradiction
  intro w
  obtain ⟨X,f,d⟩ := oneClass w
  obtain ⟨b,q⟩ := p X f
  obtain ⟨Z,n,z,e,_,_,u⟩ := d b
  exact u (q Z z e n)

end FrontierResearch.InnerDelay.Class
