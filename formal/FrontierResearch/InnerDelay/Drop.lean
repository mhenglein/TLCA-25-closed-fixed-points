import FrontierResearch.InnerDelay.Paths
import FrontierResearch.InnerDelay.Spend

/-! A comparison to any literal output spends the delay. After that
the same probe compares with its input or with an actual list end. -/
namespace FrontierResearch.InnerDelay.Drop
open Carry Match Inside Paths Spend
open T Stages Directed Directed.Budget Directed.Project
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {h i j r b : Nat} {X Y Z : Closed}

theorem charge (p : Compare i (Inside.point c h) (output c Y)) :
    ∃ k, i = k+h ∧ (Compare k (Inside.point c h) Y ∨ Meets c h k) := by
  obtain ⟨M,s,T,r,d⟩ := matchOpen (P := w (probe c h) ·ₗ a) p
  obtain ⟨k,e,f⟩ := spent r
  have y : Compare k (w (start c h) ·ₗ a) (a ·ₗ w M) :=
    ⟨_,f,Red.app .refl (Generator.renameRed d some)⟩
  have z := strip (y.left (restart c h))
  refine ⟨_,e,?_⟩
  rcases s with rfl | u
  · exact .inl z
  · exact .inr ⟨_,u,z⟩

theorem follow (p : Compare i (Inside.point c h) X) (q : Price c j X Y) :
    ∃ k, i+j = k+h ∧ (Compare k (Inside.point c h) Y ∨ Meets c h k) :=
  charge (pay p q)

/-- A repeated probe has an end nearby once its delay exceeds the
self-comparison cost at any representative of its class. -/
theorem forced {i : Nat} (p : Compare i (Inside.point c h) X) (q : Price c b X X) (l : b < h) :
    ∃ k, Meets c h k ∧ k+h ≤ i+b := by
  obtain ⟨k,e,y|m⟩ := follow p q
  · obtain ⟨n,d,t⟩ := forced y q l
    exact ⟨n,d,by omega⟩
  · exact ⟨k,m,by omega⟩
termination_by i

theorem stepBound (z : Near c h r Z) (y : End c Y) (q : Price c j Z Y) :
    h ≤ j := by
  obtain ⟨k,e,s⟩ := follow z.2.1 q
  have u : Meets c h k := s.elim (fun p => ⟨_,y,p⟩) id
  have m := z.2.2 _ u
  omega

theorem budget (l : b < h) (z : Near c h r Z) (p : Compare i (Inside.point c h) X)
    {n w : Nat} (a : i+w ≤ r) (u : Walk c b n w X) :
    n*(h-b) ≤ i+w := by
  induction n generalizing i w X with
  | zero => simp
  | succ n ih =>
    obtain ⟨Y,j,v,q,e,t⟩ := u
    obtain ⟨k,s,d⟩ := follow p q
    rcases d with y|g
    · have g := ih y (by omega) t
      rw [Nat.succ_mul]
      omega
    · have m := z.2.2 k g
      omega

end FrontierResearch.InnerDelay.Drop
