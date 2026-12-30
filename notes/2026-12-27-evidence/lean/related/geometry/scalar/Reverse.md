# Reverse.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Prices.lean and Alignment.lean. Check the signed comparison
   at an open recurrent expression without using signed integers. -/
namespace FrontierResearch.GeometryPrices
open T Directed.Budget FastestPoint.Development
open JoinCost.Zero OpenLabels.Wait Recurrence Directed.Delay
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F X Y V Z W : Closed} {h k i j l a b t n : Nat} {C : T Unit}

theorem prefixTo (u : i ≤ h) (d : Rounds i (pending h k F) W) :
    Red W (P k F) := by
  induction i generalizing W h with
  | zero => cases d; exact toP _ _ _
  | succ i ih =>
    cases h with
    | zero => omega
    | succ h =>
      have v : Tick (pending (h+1) k F) (pending h k F) :=
        (((tick (suspendNormal h (halfNormal k))).spine h).arg
          (seedNormal k)).arg (codeNormal F)
      cases d with
      | more r s =>
        rcases v.2 _ r with rfl|rfl
        · exact ih (by omega) s
        · exact ih (by omega) s

theorem credit (h : Nat) (F : Closed) : Red (power h (Tm F h)) (F ·ₗ Tm F h) :=
  (prefixTo (h := h) (k := h) (Nat.le_refl _) (steps _ _)).trans (restart h F)

def fill (C : T Unit) (X : Closed) := sub (fun _ => X) C

theorem moveArg (C : T Unit) (r : Red X Y) : Red (fill C X) (fill C Y) :=
  r.map (fun p => (Par.refl C).subst (fun _ => p))

theorem moveExp {D : T Unit} (X : Closed) (r : Red C D) :
    Red (fill C X) (fill D X) :=
  Probes.subRed (fun _ => X) r

theorem uniformFill (x : OpenLabels.Wait.Zero X) (k : Nat) :
    power k (fill C X) = fill (power k C) (power k X) :=
  powered x _

theorem sameTime (x : OpenLabels.Wait.Zero X) (y : OpenLabels.Wait.Zero Y)
    (r : Red (power t X) (power l Y))
    (p : Red (fill (power t C) (power l Y)) (fill (power l C) (power l Y))) :
    Red (power t (fill C X)) (power l (fill C Y)) := by
  rw [uniformFill x,uniformFill y]
  exact (moveArg _ r).trans p

theorem reverseCredit (v : Chosen Y (Tm F h) t l) (x : OpenLabels.Wait.Zero (Tm F h))
    (y : OpenLabels.Wait.Zero Y)
    (p : Compare a (fill C (Tm F h)) (F ·ₗ Tm F h))
    (q : Compare b Y (fill C Y))
    (e : Red (fill (power (t+a) C) (power (l+a) Y))
            (fill (power (l+a) C) (power (l+a) Y))) :
    h ≤ a+b := by
  have u := tailRed (complete.mp v.1) a
  rw [← powerAdd,← powerAdd] at u
  have w := sameTime x y u e
  have r := tailRed ((credit h F).trans (complete.mp p)) t
  rw [← powerAdd,← powerAdd,Nat.add_comm h t,Nat.add_comm a t] at r
  have s := tailRed (complete.mp q) (l+a)
  rw [← powerAdd,Nat.add_comm b (l+a)] at s
  have := v.2 h _ (complete.mpr (r.trans (w.trans s)))
  omega

theorem recurrentBound (g : Genuine F) (x : OpenLabels.Wait.Zero (Tm F h))
    (y : OpenLabels.Wait.Zero Y) (d : Beta Y (Tm F h)) (w : Recurrent C)
    (p : Compare a (fill C (Tm F h)) (F ·ₗ Tm F h))
    (q : Compare b Y (fill C Y)) :
    h ≤ a+b := by
  obtain ⟨t,l,v⟩ := stabilize g x (Directed.Delay.fixed h F) d
  exact reverseCredit v x y p q
    (moveExp _ ((w _ (erase (steps _ C))).trans (erase (steps _ C))))

#print axioms credit
#print axioms reverseCredit
#print axioms recurrentBound
end FrontierResearch.GeometryPrices

```
