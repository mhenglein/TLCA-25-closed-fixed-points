import FrontierResearch.JoinCost.Zero

/-! Every stage before the last dummy argument is consumed has
two children with no closed zero subterm. Thus a comparison with
the chosen target must pay the entire delay, also for zero inputs. -/
namespace FrontierResearch.JoinCost.Delay
open T Directed.Budget Directed.Delay FrontierResearch.JoinCost.Zero
open Factor (I)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F X Y m n t : Closed} {h k i : Nat}

theorem cleanChain (h k : Nat) (a : Clear t) (r : Red t (suspend h (half k))) :
    Clear (chain h t) := by
  induction h generalizing t with
  | zero => exact a
  | succ h ih =>
    rw [chain]
    have p : Red (t ·ₗ I) (suspend h (half k)) := by
      apply Red.trans (Red.app r .refl)
      apply Red.trans Generator.fire
      rw [cancel]
      exact .refl
    refine ih (combine a (clean rfl) ?_) p
    intro z
    cases h with
    | zero => exact z _ p
    | succ l => exact z _ p

def pending (h k : Nat) (F : Closed) :=
  chain h (suspend h (half k)) ·ₗ seed k ·ₗ Directed.Delay.code F

theorem clearLeft (h k : Nat) :
    Clear (chain h (suspend h (half k)) ·ₗ seed k) := by
  have d := cleanChain (t := suspend h (half k)) h k
    (suspendNormal h (halfNormal k) |> clean) .refl
  apply combine d (clean (seedNormal k))
  intro z
  exact z _ ((Red.app (strip h (half k)) .refl).trans Generator.fire)

def Blocks (F Y : Closed) := ∀ h k, ¬ Red Y (pending h k F)

theorem zeroBlock (f : Genuine F) (z : OpenLabels.Wait.Zero X) :
    Blocks F (F ·ₗ X) :=
  fun h k => exclude f z (clearLeft h k) (clean (codeNormal F))

theorem lambdaBlock {b : T (Option Empty)} : Blocks F (lam b) := by
  intro h k r
  obtain ⟨_,e,_⟩ := Shorten.binder r
  cases e

theorem step (a : Tick m n) (w : m ≠ t) (d : Rounds i m t) :
    ∃ j, i = j+1 ∧ Rounds j n t := by
  induction i with
  | zero => cases d; exact (w rfl).elim
  | succ i ih =>
    cases d with
    | more r s =>
      rcases a.2 _ r with rfl|rfl
      · obtain ⟨j,e,u⟩ := ih s
        exact ⟨i,rfl,pad u (by omega)⟩
      · exact ⟨i,rfl,s⟩

theorem spent (a : Blocks F Y) (l : Rounds i (pending h k F) t) (r : Red Y t) :
    ∃ j, i = j+h ∧ Rounds j (half k ·ₗ seed k ·ₗ Directed.Delay.code F) t := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,l⟩
  | succ h ih =>
    have w : pending (h+1) k F ≠ t := fun e => a _ _ (e.symm ▸ r)
    have v : Tick (pending (h+1) k F) (pending h k F) :=
      (((tick (suspendNormal h (halfNormal k))).spine h).arg (seedNormal k)).arg (codeNormal F)
    obtain ⟨j,e,s⟩ := step v w l
    obtain ⟨u,f,d⟩ := ih s
    exact ⟨u,by omega,d⟩

theorem shorter (a : Blocks F Y) (p : Compare i (Directed.Delay.point h F) Y) :
    ∃ j, i = j+h ∧ Compare j (F ·ₗ Directed.Delay.point h F) Y := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨j,w,t⟩ := spent (h := h) (k := h) a l r
  exact ⟨j,w,Compare.left ⟨_,t,r⟩ (restart h F)⟩

end FrontierResearch.JoinCost.Delay
