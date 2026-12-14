import FrontierResearch.Recurrence

/-! If Q Q contracts in one root contraction to f (Q Q), both copies
are Curry's half. No normal form assumption on Q. -/
namespace FrontierResearch.BareSeed.Half
open T Recurrence
set_option autoImplicit false
variable {A B : Type} {k : Nat} {f : A}

def delta (f : A) : T A :=
  lam (app (var (some f)) (app (var none) (var none)))

theorem sizeGap (s : A → T B) (t : T A)
    (a : ∀ x, nodes (s x) = 1 ∨ k+1 ≤ nodes (s x)) :
    nodes (sub s t) = nodes t ∨ nodes t + k ≤ nodes (sub s t) := by
  induction t generalizing B with
  | var x => simp only [nodes,sub]; have := a x; omega
  | app _ _ ih jh =>
    have := ih s a
    have := jh s a
    rw [sub,nodes,nodes]
    omega
  | lam t ih =>
    have p : ∀ x, nodes (up s x) = 1 ∨ k+1 ≤ nodes (up s x) := by
      intro x
      cases x with
      | none => exact .inl rfl
      | some x => rw [up,nodesRen]; exact a x
    have := ih _ p
    rw [sub,nodes,nodes]
    omega

theorem positive (t : T A) : 1 ≤ nodes t := by
  cases t <;> simp only [nodes] <;> omega

theorem small {u : T (Option A)} {q : T A} (b : nodes u < nodes q)
    (h : sub (plug q) u = q) : u = var none := by
  have z := positive q
  have c := sizeGap (k := nodes q - 1) (plug q) u (by
    intro x
    cases x with
    | none => right; rw [plug]; omega
    | some => exact .inl rfl)
  rw [h] at c
  cases u with
  | var x =>
    cases x with
    | none => rfl
    | some x =>
      rw [sub,plug] at h
      rw [← h,nodes,nodes] at b
      omega
  | app t _ =>
    have := positive t
    rw [nodes] at b
    simp only [nodes] at c
    omega
  | lam t =>
    have := positive t
    simp only [nodes] at b c
    omega

theorem uniquely {t : T (Option A)}
    (h : sub (plug (lam t)) t = app (var f) (app (lam t) (lam t))) :
    lam t = delta f := by
  cases t with
  | lam => contradiction
  | var x => cases x <;> contradiction
  | app l r =>
    obtain ⟨e,d⟩ := app.inj h
    cases l with
    | lam | app => contradiction
    | var x =>
      cases x with
      | none => contradiction
      | some a =>
        obtain rfl : a = f := var.inj e
        cases r with
        | lam => contradiction
        | var x => cases x <;> contradiction
        | app x y =>
          obtain ⟨u,v⟩ := app.inj d
          have hx := small (by simp only [nodes]; omega) u
          have hy := small (by simp only [nodes]; omega) v
          rw [hx,hy]
          rfl

end FrontierResearch.BareSeed.Half
