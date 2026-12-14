import FrontierResearch.RotatingSeeds.Spine

/-! From the measured histories recover every source occurrence in the
old body, and then every term in the row. No equality test on closures
is part of the input. -/
namespace FrontierResearch.RotatingSeeds.Forced
open T Tracks Spine
set_option autoImplicit false

structure Program where
  term : Nat → Nat → T Unit
  body : Nat → T (Option Nat)
  close : T (Option Nat) → T Unit

structure Run (n : Nat) (w : Data) (p : Program) : Prop where
  op : ∀ t, p.term t 0 = p.close (p.body t)
  step : ∀ t, sub (supply (p.term t)) (p.body t) = app (var ()) (row (p.term (t+1)) n)
  bound : ∀ t j v, p.body t = app (var (some j)) v → 1 ≤ j ∧ j ≤ n
  copy : ∀ t r j, r ≤ n → w.source t r = some j →
    (∃ u, p.term t j = lam u) ∧
    ∃ a b, p.body t = app a b ∧ slot n r b = some (var (some j))

variable {n c : Nat} {p : Program} {w : Data}

theorem each (d : Run n w p) (a : Roots n c w) (b : Readout n c w) (t j : Nat)
    (l : 1 ≤ j) (u : j ≤ n) : ∃ m, p.term t j = lam m := by
  have k := rotation a b t (j-1) (by omega)
  rw [turns, if_pos (by omega : j-1 < n), Nat.sub_add_cancel l] at k
  exact (d.copy _ _ _ (by omega) k).1

theorem form (d : Run n w p) (a : Roots n c w) (b : Readout n c w) (t : Nat) :
    p.body t = pattern n := by
  have k : ∀ r, r ≤ n → ∃ g u, p.body t = app g u ∧ slot n r u = some (parameters n r) :=
    fun r h => (d.copy _ _ _ h (rotation a b t r h)).2
  obtain ⟨g,u,e,_⟩ := k 0 (by omega)
  have step := d.step t
  rw [e,sub] at step
  have hg := head (n := n) (fun j h => d.bound t j u (by rw [e,h]))
    (each d a b t) (app.inj step).1
  have hu : u = row (parameters n) n := by
    apply reconstruct
    intro r h
    obtain ⟨_,_,z,y⟩ := k r h
    obtain ⟨rfl,rfl⟩ := app.inj (e.symm.trans z)
    exact y
  rw [e,hg,hu]
  rfl

theorem advance (d : Run n w p) (a : Roots n c w) (b : Readout n c w)
    (t r : Nat) (h : r ≤ n) : p.term t (turns n r) = p.term (t+1) r := by
  have s := d.step t
  rw [form d a b t,pattern,sub,fill] at s
  exact Spine.equal (app.inj s).2 r h

theorem entire (d : Run n w p) (a : Roots n c w) (b : Readout n c w)
    (t r : Nat) (h : r ≤ n) : p.term t r = p.close (pattern n) := by
  induction r generalizing t with
  | zero => rw [d.op, form d a b]
  | succ r ih =>
    have s := advance d a b t r (by omega)
    rw [turns, if_pos (by omega : r < n)] at s
    exact s.trans (ih (t+1) (by omega))

theorem forced (d : Run n w p) (a : Roots n c w) (b : Readout n c w) (t : Nat) :
    row (p.term t) n = row (fun _ => p.close (pattern n)) n := by
  apply reconstruct
  intro r h
  rw [read _ h, entire d a b t r h]

end FrontierResearch.RotatingSeeds.Forced
