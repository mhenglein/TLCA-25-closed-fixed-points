# pending.lean

Historical Lean input for coordinator/commands-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.WeakHead
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
namespace CommandsCheck
variable {A : Type}

theorem headUnique {m n p : T A} (h : Path m n) (k : Path m p)
    (a : ∀ q, ¬ Head n q) (b : ∀ q, ¬ Head p q) : n = p := by
  induction h with
  | refl =>
    cases k with
    | refl => rfl
    | step d _ => exact (a _ d).elim
  | step d _ ih =>
    cases k with
    | refl => exact (b _ d).elim
    | step e t =>
      cases d.det e
      exact ih t a

theorem expose {m : T A} {x y : T (Option A)}
    (h : Path m (lam x)) (d : Red m (lam y)) : Red x y := by
  obtain ⟨_,u,f⟩ := factor d
  cases f with
  | lam r =>
    have e := headUnique h u (by intro _ k; cases k) (by intro _ k; cases k)
    cases lam.inj e
    exact r

theorem rigidArg {v : A} {x y : T A} (d : Red (app (var v) x) y) :
    ∃ b, y = app (var v) b ∧ Red x b := by
  obtain ⟨_,p,q⟩ := factor d
  cases p with
  | step f _ => cases f with | left g => cases g
  | refl =>
    cases q with
    | app f g => cases f; exact ⟨_, rfl, g⟩

-- h is the three ordinary head supplies of S c t v.
-- d permits arbitrary earlier reductions. r is the body premise of
-- the parallel step consuming the last S, before substitution for w.
theorem pending {m : T A} {v : A} {spine u u' : T (Option A)}
    (h : Path m (lam (app (var (some v)) spine)))
    (d : Red m (lam u)) (r : Par u u') (P : Closed) :
    Beta (sub (fun _ => const P) (lam u)) (const P) ∧
    ∃ b, u' = app (var (some v)) b ∧ Red spine b := by
  have f := expose h d
  refine ⟨?_, rigidArg (f.trans (.step r .refl))⟩
  obtain ⟨b,rfl,_⟩ := rigidArg f
  change Beta (lam (app (ren some (const P)) _)) (lam (ren some P))
  rw [const,ren,renRen]
  have e : (fun x : Empty => Option.map some (some x)) =
      (fun x => some (some x)) := rfl
  rw [e, ← renRen P some some]
  exact .lam (constApply _ _)
#print pending
#print axioms pending
end CommandsCheck

```
