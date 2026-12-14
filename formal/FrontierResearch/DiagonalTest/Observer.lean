import FrontierResearch.DiagonalTest.Family

/-! No closed input to a map with this single open equation can give
even one of the slow entries. No rule of extensionality is used. -/
namespace FrontierResearch.DiagonalTest.Observer
open T Stages Directed.Budget Steps Stop History
open Injective (box subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Data} {X Y : Nat → Closed} {S : Closed → Prop}
  {P Q s : Closed}

def Open (c : Data) (P Q s : Closed) :=
  Beta (w P ·ₗ a)
    (w (classifier c) ·ₗ box (w P ·ₗ (w s ·ₗ a)) (w Q ·ₗ a))

theorem uniformCost (q : Open c P Q s) :
    ∃ b, ∀ t : Closed, Compare b (P ·ₗ t) (cell c (P ·ₗ (s ·ₗ t)) (Q ·ₗ t)) := by
  obtain ⟨i,_,l,r⟩ := compareIff.mp q
  refine ⟨i+1,?_⟩
  intro t
  have f : ∀ {m n : Body}, Par m n → Par (sub (plug t) m) (sub (plug t) n) :=
    fun p => p.subst (fun _ => .refl _)
  have e := Directed.Budget.map _ f l
  have g := Red.map f r
  simp only [w,a,sub,subBox,cancel,plug] at e g
  have d : Compare 1 (classifier c ·ₗ box (P ·ₗ (s ·ₗ t)) (Q ·ₗ t))
      (cell c (P ·ₗ (s ·ₗ t)) (Q ·ₗ t)) := ⟨_,.more (.root (.refl _) (.refl _)) .done,.refl⟩
  exact Compare.right ⟨_,e,g⟩ d

theorem misses (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (q : Open c P Q s) (i : Nat) (t : Closed) : ¬ Beta (X i) (P ·ₗ t) := by
  obtain ⟨b,f⟩ := uniformCost q
  exact bounded (U := fun j => P ·ₗ Build.index s t j)
    (V := fun j => Q ·ₗ Build.index s t j) e p d
    (fun j => f (Build.index s t j)) i 0

end FrontierResearch.DiagonalTest.Observer
