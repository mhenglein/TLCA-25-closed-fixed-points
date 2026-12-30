# Edits.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Append to Cells.lean.  An alignment of edited readings has no
   displacement when the negative side stays put and position zero
   still differs from the period.  These are hypotheses on readings. -/
namespace Geometry.Cells
set_option autoImplicit false
variable {A : Type} (c : Chart A) (base : A)

structure Edit where
  a : Int → A
  left : ∀ n : Int, n < 0 → a n = c.f n base
  old : a 0 ≠ c.p
  finite : ∃ k : Int, ∀ n : Int, k ≤ n → a n = c.f n c.p

variable {base} {t : Int} (u v : Edit c base)

theorem compare_background (h : ∀ n, u.a n = v.a (n+t)) :
    ∀ n, c.f n c.p = c.f (n+t) c.p := by
  obtain ⟨i,p⟩ := u.finite
  obtain ⟨j,q⟩ := v.finite
  apply eventual
  refine ⟨max i (j-t), ?_⟩
  intro n g
  have a := h n
  rwa [p n (by omega), q (n+t) (by omega)] at a

theorem noPositive (h : ∀ n, u.a n = v.a (n+t)) (l : 0 < t) : False := by
  have p := compare_background c u v h
  have f : ∀ j : Nat, ∃ n : Int, n ≤ -(j : Int) ∧ v.a n ≠ c.f n c.p := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, by omega, ?_⟩
      rw [c.id]
      exact v.old
    | succ j ih =>
      obtain ⟨m,e,d⟩ := ih
      refine ⟨m-t, by omega, ?_⟩
      have q := h (m-t)
      have r := p (m-t)
      rw [show m-t+t=m by omega] at q r
      rw [u.left _ (by omega)] at q
      rw [v.left _ (by omega),q,r]
      exact d
  cases eq : c.S.min? with
  | none =>
    have q := c.zero
    rw [List.min?_eq_none_iff.mp eq] at q
    cases q
  | some i =>
    obtain ⟨_,q⟩ := List.min?_eq_some_iff.mp eq
    obtain ⟨n,e,d⟩ := f ((-i).toNat+1)
    have r : n ∉ c.S := by
      intro m
      have k := q _ m
      omega
    rw [v.left _ (by omega), c.clear n r] at d
    exact d rfl

theorem read_all (h : ∀ n, u.a n = v.a (n+t)) :
    t = 0 ∧ ∀ n, u.a n = v.a n := by
  have z : t = 0 := by
    by_cases q : 0 < t
    · exact (noPositive c u v h q).elim
    by_cases r : t < 0
    · apply (noPositive c v u (t:=-t) ?_ (by omega)).elim
      intro n
      have e := h (n + -t)
      rw [show n + -t + t = n by omega] at e
      exact e.symm
    omega
  exact ⟨z,fun n => by simpa [z] using h n⟩

theorem misses (x : A) (h : ∀ n, u.a n = c.f (n+t) x) :
    t ∈ c.S ∧ x ≠ c.p ∧
    ∀ k : Int, u.a k ≠ c.f k c.p → k+t ∈ c.S := by
  have p : ∀ n, c.f n c.p = c.f (n+t) c.p := by
    obtain ⟨k,q⟩ := u.finite
    obtain ⟨j,r⟩ := beyond c.S
    apply eventual
    refine ⟨max k (j-t),?_⟩
    intro n e
    have d := h n
    rwa [q _ (by omega),c.clear (n+t) (r _ (by omega))] at d
  have hit : ∀ k : Int, u.a k ≠ c.f k c.p → k+t ∈ c.S := by
    intro k b
    apply Classical.byContradiction
    intro m
    exact b (((h k).trans (c.clear _ m x)).trans (p k).symm)
  have old : u.a 0 ≠ c.f 0 c.p := by rw [c.id]; exact u.old
  refine ⟨by simpa using hit 0 old,?_,hit⟩
  intro m
  rw [m] at h
  exact old ((h 0).trans (p 0).symm)

theorem distant (x : A) (h : ∀ n, u.a n = c.f (n+t) x)
    (k : Int) (different : u.a k ≠ c.f k c.p) :
    ∃ i ∈ c.S, ∃ j ∈ c.S, k = i-j := by
  obtain ⟨r,_,e⟩ := misses c u x h
  exact ⟨_,e _ different,_,r,by omega⟩

#print axioms read_all
#print axioms misses
#print axioms distant
end Geometry.Cells


```
