# fresh.lean

Historical Lean input for coordinator/two-audit. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
/- If an application to a fresh variable reduces, can inversion miss a
third form besides a surviving application and an exposed abstraction? -/
namespace TwoAudit
open FrontierResearch FrontierResearch.T
set_option autoImplicit false

theorem unrename {A B : Type} (m : T A) (r : A → B) {v : T B}
    (h : Par (ren r m) v) : ∃ t, Par m t ∧ v = ren r t := by
  induction m generalizing B with
  | var x => cases h; exact ⟨_, .var _, rfl⟩
  | lam m ih =>
    cases h with
    | lam a =>
      obtain ⟨t, ht, e⟩ := ih _ a
      exact ⟨_, .lam ht, congrArg lam e⟩
  | app m n ih jh =>
    simp only [ren] at h
    generalize e : ren r m = k at h
    cases h with
    | app a b =>
      rw [← e] at a
      obtain ⟨_, a', rfl⟩ := ih r a
      obtain ⟨_, b', rfl⟩ := jh r b
      exact ⟨_, .app a' b', rfl⟩
    | root a b =>
      have u := Par.lam a
      rw [← e] at u
      obtain ⟨_, a', ea⟩ := ih r u
      obtain ⟨_, b', rfl⟩ := jh r b
      cases m with
      | var => cases e
      | app => cases e
      | lam =>
        cases a' with
        | lam ma =>
          simp only [ren, lam.injEq] at ea
          rw [ea]
          exact ⟨_, .root ma b', (contractRen _ _ _).symm⟩

theorem freshApp {A : Type} (m : T A) (v : T (Option A))
    (h : Red (app (ren some m) (var none)) v) :
    Red m (lam v) ∨ ∃ n, Red m n ∧ v = app (ren some n) (var none) := by
  generalize e : app (ren some m) (var none) = k at h
  induction h generalizing m with
  | refl => exact .inr ⟨_, .refl, e.symm⟩
  | step h rest ih =>
    rw [← e] at h
    generalize eq : ren some m = l at h
    cases h with
    | app a b =>
      cases b
      rw [← eq] at a
      obtain ⟨n, hn, rfl⟩ := unrename _ _ a
      rcases ih n rfl with hr | ⟨z, hz, ez⟩
      · exact .inl (.step hn hr)
      · exact .inr ⟨z, .step hn hz, ez⟩
    | root a b =>
      cases b
      have u := Par.lam a
      rw [← eq] at u
      obtain ⟨y, hy, ey⟩ := unrename _ _ u
      cases y with
      | var => cases ey
      | app => cases ey
      | lam body =>
        simp only [ren, lam.injEq] at ey
        have fresh : sub (plug (var (none : Option A))) (ren (Option.map some) body) = body := by
          rw [subRen]
          have iden : (fun x : Option A => plug (var (none : Option A)) (Option.map some x)) = var := by
            funext x
            cases x <;> rfl
          rw [iden, subId]
        rw [ey, fresh] at rest
        exact .inl (.step hy rest.lam)
#check freshApp
#print axioms freshApp
end TwoAudit

```
