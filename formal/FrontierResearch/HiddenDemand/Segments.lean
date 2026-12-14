import FrontierResearch.HiddenDemand.Agreement

/-! A separate pair of projected prefixes at every descent. The selected
history and its tag may change from one segment to the next. -/
namespace FrontierResearch.HiddenDemand.Segments
open Agreement OpenDemand OpenDemand.Reserve OpenDemand.Transport DemandedSeeds DemandedSeeds.Balance
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {c : Nat} {l : List Source}

/-- The first list in each block belongs to the shorter projection.
    The excess common events of the other projection stay in that block. -/
inductive Path (c n : Nat) : List Source → Prop where
  | done : Path c n []
  | block {u v rest : List Source} {x y : List Test} :
      Together n u v → Replay true c u x → Replay false c v (x ++ y) →
      Path c n rest → Path c n (u ++ rest)

theorem add (u v : List Event) : hits (u ++ v) = hits u + hits v := by
  induction u with
  | nil => simp [hits]
  | cons e u ih =>
    cases e <;> simp only [List.cons_append, hits, ih] <;> omega

theorem cost (a : Path c n l) :
    demand (2*c) (l.map (value n)) ≤ 2*c * hits (l.map (value n)) := by
  induction a with
  | done => simp [hits, demand]
  | block h u v _ ih =>
    rw [List.map_append, Growth.sum, add, Nat.mul_add]
    exact Nat.add_le_add (pair h u v) ih

theorem quadratic (a : Path c n l) (g : Seen l n) :
    (n-2*c)*(n-2*c+1) ≤ 2 * (2*c * hits (l.map (value n))) := by
  rw [← Growth.twice]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans
    (Growth.generations (reached g (Nat.le_refl n)) _) (cost a))

/-- Each paid ordinary position has a witness strictly below both bounds.
    No decidability of the predicate on its underlying reductions is needed. -/
theorem read {R : Test → Prop}
    (f : ∀ P p q, P p q → p < q → p < n → R P)
    {e : Source} {d : Nat} (h : value n e = .hit d) :
    ∃ P, e = .ordinary P ∧ R P := by
  obtain ⟨P,p,q,u,v,j,k⟩ := witness h
  exact ⟨P,u,f P p q v k j⟩


end FrontierResearch.HiddenDemand.Segments
