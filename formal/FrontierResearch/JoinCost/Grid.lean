import FrontierResearch.JoinCost.Pair
import FrontierResearch.PeriodicOpen.Bounds

/-! The two costs belong to the very same join. Removing both initial
delays keeps them together, including the case of an unfinished prefix. -/
namespace FrontierResearch.JoinCost.Grid
open T Directed.Budget FrontierResearch.JoinCost.Restart FrontierResearch.JoinCost.Pair
open FrontierResearch.JoinCost.Zero (Genuine)
open PeriodicOpen.Bounds (Meet)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F U V X Y R : Closed} {h k i j b c : Nat}

theorem column (p : Rounds i X U) (q : Par X V) :
    ∃ T, Rounds i V T ∧ Par U T := by
  induction p generalizing V with
  | done => exact ⟨_,.done,q⟩
  | more a _ ih =>
    obtain ⟨_,w,d⟩ := a.diamond q
    obtain ⟨_,l,r⟩ := ih w
    exact ⟨_,.more d l,r⟩

theorem fill (p : Rounds i X U) (q : Rounds j X V) :
    ∃ T, Rounds i V T ∧ Rounds j U T := by
  induction q generalizing U with
  | done => exact ⟨_,p,.done⟩
  | more a _ ih =>
    obtain ⟨_,w,d⟩ := column p a
    obtain ⟨_,l,r⟩ := ih w
    exact ⟨_,l,.more d r⟩

theorem move (p : Meet i j X Y) (l : Rounds c X U) (r : Rounds b Y V) :
    Meet (i+b) (j+c) U V := by
  obtain ⟨_,a,d⟩ := p
  obtain ⟨_,w,t⟩ := fill a l
  obtain ⟨_,z,g⟩ := fill (Directed.Budget.append d t) r
  exact ⟨_,Directed.Budget.append w g,z⟩

theorem past (s : Safe F b) (l : Rounds i (start h F) R)
    (r : Rounds j (Directed.Delay.point k F) R) :
    ∃ v, j+b = v+k ∧ Meet (i+b) v (start h F) (start k F) := by
  obtain ⟨_,a,_,t⟩ := s h
  obtain ⟨_,u,w⟩ := fill a l
  obtain ⟨v,e,q⟩ := Delay.spent (h := k) (k := k) t (Directed.Budget.append r u) (erase w)
  exact ⟨v,e,_,Directed.Budget.append l u,q⟩

theorem both (s : Safe F b) (d : h ≠ k)
    (m : Meet i j (Directed.Delay.point h F) (Directed.Delay.point k F)) :
    ∃ u v, i+b = u+h ∧ j+b = v+k ∧ Meet u v (start h F) (start k F) := by
  obtain ⟨_,l,r⟩ := m
  rcases phase (j := h) (h := h) l with ⟨_,e⟩|⟨a,f,p⟩
  · rcases phase (j := k) (h := k) r with ⟨_,g⟩|⟨v,q,t⟩
    · exact (distinguish d (e.symm.trans g)).elim
    obtain ⟨u,y,_,x,z⟩ := past s t l
    exact ⟨u,v+b,y,by omega,_,z,x⟩
  · obtain ⟨v,q,t⟩ := past s p r
    exact ⟨a+b,v,by omega,q,t⟩

def Shift (F : Closed) (b : Nat) :=
  ∀ h k, h ≠ k → ∀ i j,
    (Meet i j (Directed.Delay.point h F) (Directed.Delay.point k F) →
      ∃ u v, i+b = u+h ∧ j+b = v+k ∧
        Meet u v (F ·ₗ Directed.Delay.point h F) (F ·ₗ Directed.Delay.point k F)) ∧
    (Meet i j (F ·ₗ Directed.Delay.point h F) (F ·ₗ Directed.Delay.point k F) →
      Meet (i+b+h) (j+b+k) (Directed.Delay.point h F) (Directed.Delay.point k F))

theorem shift (f : Genuine F) : ∃ b, Shift F b := by
  obtain ⟨b,s⟩ := blocked f
  obtain ⟨c,w⟩ := decoder F
  refine ⟨b+c,fun h k d i j => ⟨?_,?_⟩⟩
  · intro m
    obtain ⟨u,v,l,r,p⟩ := both s d m
    exact ⟨u+c,v+c,by omega,by omega,move p (w h) (w k)⟩
  · rintro ⟨_,l,r⟩
    have x := Directed.Budget.append (initial h F) (Directed.Budget.append (w h) l)
    have y := Directed.Budget.append (initial k F) (Directed.Budget.append (w k) r)
    exact ⟨_,pad x (by omega),pad y (by omega)⟩

end FrontierResearch.JoinCost.Grid
