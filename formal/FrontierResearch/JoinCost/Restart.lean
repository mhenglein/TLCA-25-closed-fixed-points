import FrontierResearch.JoinCost.Expose

/-! Restart has constant cost, independent of the delay. -/
namespace FrontierResearch.JoinCost.Restart
open T Directed.Budget Directed.Delay FrontierResearch.JoinCost.Zero
open FrontierResearch.JoinCost.Delay (pending Blocks)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F X Y : Closed} {h i : Nat}

def start (h : Nat) (F : Closed) := half h ·ₗ seed h ·ₗ Directed.Delay.code F

theorem parallel (i : Nat) (a : Par X Y) : Par (chain i X) (chain i Y) := by
  induction i generalizing X Y with
  | zero => exact a
  | succ j ih => exact ih (.app a (.refl _))

theorem initial (h : Nat) (F : Closed) :
    Rounds h (Directed.Delay.point h F) (start h F) := by
  suffices g : ∀ i, Rounds i (pending i h F) (start h F) from g h
  intro i
  induction i with
  | zero => exact .done
  | succ i ih =>
    apply Steps.more _ ih
    unfold pending
    rw [chain,suspend]
    apply Par.app _ (.refl _)
    apply Par.app _ (.refl _)
    apply parallel
    have p : Par (lam (ren some (suspend i (half h))) ·ₗ Factor.I)
        (sub (plug Factor.I) (ren some (suspend i (half h)))) :=
      .root (.refl _) (.refl _)
    rw [cancel] at p
    exact p

theorem decoder (F : Closed) :
    ∃ b, ∀ h, Rounds b (start h F) (F ·ₗ Directed.Delay.point h F) := by
  obtain ⟨i,a⟩ := count ((Generator.decodeRed _).trans (Generator.compileRed F))
  refine ⟨i+1+1,fun h => ?_⟩
  unfold start half
  apply Steps.more (.app (.root (.refl _) (.refl _)) (.refl _))
  simp only [call,sub,up,plug,subChain]
  apply Steps.more (.root (.refl _) (.refl _))
  simp only [sub,plug,subChain,cancel]
  exact Directed.Budget.map (fun x => x ·ₗ Directed.Delay.point h F) (fun p => .app p (.refl _)) a

theorem upper (d : Rounds i (start h F) (F ·ₗ Directed.Delay.point h F)) {r : Nat}
    (p : Compare r (F ·ₗ Directed.Delay.point h F) (F ·ₗ X)) :
    Compare (h+i+r) (Directed.Delay.point h F) (F ·ₗ X) := by
  obtain ⟨_,u,v⟩ := p
  exact ⟨_,Directed.Budget.append (Directed.Budget.append (initial _ _) d) u,v⟩

theorem blocked (f : Genuine F) :
    ∃ b, ∀ j, ∃ U, Rounds b (start j F) U ∧ Red (F ·ₗ Directed.Delay.point j F) U ∧ Blocks F U := by
  obtain ⟨i,a⟩ := decoder F
  obtain ⟨r,p⟩ := Expose.uniform f
  refine ⟨i+r,fun j => ?_⟩
  obtain ⟨U,q,t⟩ := p j
  exact ⟨U,Directed.Budget.append (a j) q,erase q,t⟩

end FrontierResearch.JoinCost.Restart
