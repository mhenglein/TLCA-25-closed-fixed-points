import FrontierResearch.DiagonalTest.Steps

/-! Only the first program in a pair must have a long compulsory prefix.
Its partner can be exposed at bounded cost. -/
namespace FrontierResearch.DiagonalTest.Cost
open T Stages Directed.Budget Steps
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Data} {i j b : Nat} {x y u v z k : Closed}
  {S : Closed → Prop} {d : List Closed}

/-- The body after the delay must reduce to the specified cell, including
its first input in the exact syntax required at the next depth. -/
def Slow (c : Data) (i : Nat) (x u v : Closed) : Prop :=
  ∃ h F, i < h ∧ x = Directed.Delay.point h F ∧ Red (F ·ₗ x) (cell c u v)

theorem unfoldSlow (p : Slow c i x u v) : Red x (cell c u v) := by
  obtain ⟨h,F,_,rfl,t⟩ := p
  exact (Directed.Delay.unfoldPoint h F).trans t

theorem charge (p : Slow c i x u v) (t : Compare j x z)
    (g : Compare b z (cell c y k)) :
    ∃ r, r + (i+1) ≤ j+b ∧ Compare r (cell c u v) (cell c y k) := by
  obtain ⟨h,F,a,rfl,f⟩ := p
  obtain ⟨_,m,n⟩ := t.right g
  unfold cell LiteralReturn.J at n
  rw [outBody] at n
  obtain ⟨_,rfl,_⟩ := Shorten.binder n
  obtain ⟨r,q,steps⟩ := Directed.Delay.spent m
  refine ⟨r,by omega,Compare.left ⟨_,steps,?_⟩ ((Directed.Delay.restart h F).trans f)⟩
  unfold cell LiteralReturn.J
  rw [outBody]
  exact n

theorem spend (p : Slow c i x u v) (t : Compare j x z)
    (g : Compare b z (cell c y k)) (l : b ≤ i) :
    ∃ r, r < j ∧ Compare r (cell c u v) (cell c y k) := by
  obtain ⟨r,h,s⟩ := charge p t g
  exact ⟨r,by omega,s⟩

theorem follow (e : Prints c S) (p : Slow c i x u v) (ne : ¬ Beta u v)
    (t : Compare j x z) (g : Compare b z (cell c y k)) (l : b ≤ i) :
    ∃ r, r < j ∧ Compare r u y := by
  obtain ⟨r,h,q⟩ := spend p t g l
  rcases read e q with w|⟨_,_,a,d⟩
  · exact ⟨_,h,w.1⟩
  · exact (ne (a.sound.trans d.sound.symm)).elim

theorem outside (e : Prints c S) (gk : ∀ w, S w → Beta (cell c w w) k)
    (p : Slow c i x u v) (ne : ¬ Beta x k) (t : Compare j x z)
    {w : Closed} (g : Compare b z (cell c y w)) (l : b ≤ i) :
    ∃ r, r < j ∧ Compare r u y := by
  obtain ⟨r,h,q⟩ := spend p t g l
  rcases read e q with a|⟨n,s,a,d⟩
  · exact ⟨_,h,a.1⟩
  · exact (ne ((unfoldSlow p).sound.trans
      ((Steps.congr c a.sound d.sound).trans (gk n s)))).elim

theorem hit (e : Prints c S) (s : S k) (p : Slow c i x u v)
    (t : Compare j x z) (g : Compare b z (cell c k k)) (l : b ≤ i) :
    ∃ r w, r < j ∧ S w ∧ Compare r u w := by
  obtain ⟨r,h,q⟩ := spend p t g l
  rcases read e q with w|⟨_,a,d,_⟩
  · exact ⟨_,_,h,s,w.1⟩
  · exact ⟨_,_,h,a,d⟩

/-- For each member of a finite list in the class, pay for a single
finite comparison with the chosen literal output. -/
theorem finiteCost (d : List Closed) (k : Closed) :
    ∃ b, ∀ y ∈ d, Beta y k → Compare b y k := by
  induction d with
  | nil => exact ⟨0,by simp⟩
  | cons z zs ih =>
    obtain ⟨b,t⟩ := ih
    by_cases a : Beta z k
    · obtain ⟨r,q⟩ := compareIff.mp a
      refine ⟨r+b,?_⟩
      intro y u w
      rcases List.mem_cons.mp u with rfl|h
      · exact Directed.Criteria.extend q (by omega)
      · exact Directed.Criteria.extend (t y h w) (by omega)
    · refine ⟨b,?_⟩
      intro y u w
      rcases List.mem_cons.mp u with rfl|h
      · exact (a w).elim
      · exact t y h w

end FrontierResearch.DiagonalTest.Cost
