import FrontierResearch.FiniteReturn.General

/-! An arbitrary finite set of extra presentations, or even an infinite
set with a uniform bound back to literal data, cannot absorb the gap. -/
namespace FrontierResearch.FiniteReturn.Gap
open T Slots Projection SwapLabels Directed.Budget General
open Directed.Criteria (extend)
local infixl:70 " ·ₗ " => T.app
variable {C U V X Y : Closed} {i b r : Nat}

def Reaches (C X : Closed) (i : Nat) :=
  ∃ u v, Compare i X (out C u v)

theorem minimum {i : Nat} (h : Reaches C X i) :
    ∃ m, Reaches C X m ∧ ∀ n, n < m → ¬ Reaches C X n := by
  by_cases p : ∃ j, j < i ∧ Reaches C X j
  · obtain ⟨_,l,t⟩ := p
    exact minimum t
  · exact ⟨i,h,fun j l t => p ⟨j,l,t⟩⟩
termination_by i

theorem someCost (h : InRange C X) : ∃ i, Reaches C X i := by
  obtain ⟨_,_,g⟩ := rangeIff.mp h
  obtain ⟨_,t⟩ := compareIff.mp g
  exact ⟨_,_,_,t⟩

/-- Minimize over *all* raw pairs at once, including all the diagonal
presentations. No computability of this minimum is asserted. -/
theorem allData (t : InRange C (probe V U b)) :
    ∃ i u v, Compare i (V ·ₗ probe V U b) (label C u v) ∧
      Compare i (U ·ₗ probe V U b) (label C v u) ∧
      ¬ Reaches C (probe V U b) (i+b) := by
  obtain ⟨_,p⟩ := someCost t
  obtain ⟨m,⟨u,v,g⟩,k⟩ := minimum p
  have l : b < m := by
    by_cases e : m ≤ b
    · obtain ⟨_,d,_⟩ := pay (i := 0) (extend g (by omega))
      omega
    · omega
  obtain ⟨j,f,x,y⟩ := pay (i := m-b) (extend g (by omega))
  exact ⟨j,u,v,x,y,k _ (by omega)⟩

theorem byWay (d : Compare i X Y) (t : Reaches C Y r) : Reaches C X (i+r) := by
  obtain ⟨_,_,g⟩ := t
  exact ⟨_,_,d.right g⟩

/-- A class, two actual matches at the same pair, and no input
match to any competitor that can reach the data in r rounds. -/
theorem simultaneous (e : Realizes 1 C) (l : Laws C U V) (b r : Nat) :
    ∃ (X : Closed) (j : Fin 2) (i : Nat) (u v : Closed),
      Fixed (after (assemble U V)) X ∧ Beta X (pointAt C j) ∧
      Compare i (V ·ₗ X) (label C u v) ∧ Compare i (U ·ₗ X) (label C v u) ∧
      ∀ Y, Compare (i+b) X Y → InRange C Y ∧ ¬ Reaches C Y r := by
  have h := data e l (b+r)
  obtain ⟨j,g⟩ := (restrictedIff e _).mp h
  obtain ⟨i,u,v,p,q,z⟩ := allData h.1
  refine ⟨_,_,_,_,_,fixed _ _ _,g,p,q,?_⟩
  intro Y t
  refine ⟨h.1.transport t.sound.symm,?_⟩
  intro a
  apply z
  rw [← Nat.add_assoc]
  exact byWay t a

theorem finiteCost (C : Closed) (d : List Closed) :
    ∃ r, ∀ Y ∈ d, InRange C Y → Reaches C Y r := by
  induction d with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨m,f⟩ := ih
    by_cases h : InRange C t
    · obtain ⟨n,_,_,h⟩ := someCost h
      refine ⟨m+n,?_⟩
      intro Y y g
      rcases List.mem_cons.mp y with rfl|y
      · exact ⟨_,_,extend h (by omega)⟩
      · obtain ⟨_,_,w⟩ := f Y y g
        exact ⟨_,_,extend w (by omega)⟩
    · refine ⟨m,?_⟩
      intro Y y g
      rcases List.mem_cons.mp y with rfl|y
      · exact (h g).elim
      · exact f Y y g

theorem finite (e : Realizes 1 C) (l : Laws C U V) (b : Nat) (d : List Closed) :
    ∃ (X : Closed) (j : Fin 2) (i : Nat) (u v : Closed),
      Fixed (after (assemble U V)) X ∧ Beta X (pointAt C j) ∧
      Compare i (V ·ₗ X) (label C u v) ∧ Compare i (U ·ₗ X) (label C v u) ∧
      ¬ Reaches C X (i+b) ∧ ∀ Y ∈ d, ¬ Compare (i+b) X Y := by
  obtain ⟨r,h⟩ := finiteCost C d
  obtain ⟨X,j,i,u,v,f,g,p,q,n⟩ := simultaneous e l b r
  refine ⟨_,_,_,_,_,f,g,p,q,?_,?_⟩
  · rintro ⟨_,_,t⟩
    exact (n _ t).2 ⟨_,_,_,pad .done (Nat.zero_le r),.refl⟩
  · intro Y y t
    exact (n Y t).2 (h Y y (n Y t).1)

end FrontierResearch.FiniteReturn.Gap
