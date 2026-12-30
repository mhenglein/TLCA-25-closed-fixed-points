# private-test.lean

Historical Lean input for swarm/B3. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
-- Can reductions inside the non-normal literal key under its dummy binders
-- allow a join against a lambda in fewer than h rounds?
import FrontierResearch.Directed.Delay
namespace B3
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.Directed.Delay FrontierResearch.Directed.Budget

theorem snoc (n : Nat) (a : Closed) : chain (n+1) a = app (chain n a) I := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (app a I)

theorem peel (n : Nat) {a b : Closed} (d : Par (chain (n+1) a) b) :
    ∃ t, b = chain n t := by
  induction n generalizing a b with
  | zero => exact ⟨b,rfl⟩
  | succ n ih =>
    rw [snoc, snoc n] at d
    cases d with
    | app l r =>
      rw [← snoc] at l
      obtain ⟨t,e⟩ := ih l
      exact ⟨t,by rw [snoc,e,normalRigid (m := I) rfl r]⟩

theorem lower {n i : Nat} {a : Closed} {u : T (Option Empty)}
    (d : Rounds i (chain n a) (lam u)) : n ≤ i := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [snoc] at d; cases d
    | succ i =>
      cases d with
      | more p s =>
        obtain ⟨t,rfl⟩ := peel n p
        exact Nat.succ_le_succ (ih s)

theorem exactPrice (n : Nat) (u : T (Option Empty)) :
    Rounds n (chain n (suspend n (lam u))) (lam u) ∧
    ∀ (i j : Nat) (b : Closed), Rounds i (chain n (suspend n (lam u))) b →
    Rounds j (lam u) b → n ≤ i+j := by
  constructor
  · generalize (lam u : Closed) = k
    induction n with
    | zero => exact .done
    | succ n ih =>
      rw [chain,suspend]
      apply Steps.more _ ih
      have step : Par (app (lam (ren some (suspend n k))) I)
          (sub (plug I) (ren some (suspend n k))) := .root (.refl _) (.refl _)
      rw [cancel] at step
      exact (show ∀ (m : Nat) {a b : Closed}, Par a b → Par (chain m a) (chain m b) from by
        intro m a b h
        induction m generalizing a b with
        | zero => exact h
        | succ m ih' => exact ih' (.app h (.refl _))) n step
  · intro i j b l r
    obtain ⟨_,rfl,_⟩ := binder r
    exact Nat.le_trans (lower l) (Nat.le_add_right _ _)
#print axioms exactPrice
end B3

```
