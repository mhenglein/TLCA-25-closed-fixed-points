import FrontierResearch.DiagonalTest.History

/-! No finite return and no cross-comparison between long and short
sides. A search on one level suffices for the whole history. -/
namespace FrontierResearch.DiagonalTest.Distinct
open T Stages Directed.Budget Steps Stop History
set_option autoImplicit false
variable {c : Data} {i j b : Nat} {X Y : Nat → Closed}
  {k : Closed} {S : Closed → Prop}

/-- If the base collision triggers a finite active list, it never occurs. -/
def Guard (c : Data) (k : Closed) (X Y : Nat → Closed) :=
  Beta (X 0) (Y 0) → ∃ d : List Closed,
    Prints c (· ∈ d) ∧ k ∈ d ∧ Active c k (· ∈ d)

theorem safe (p : Long c X Y) (q : Short c b X Y) (g : Guard c k X Y) :
    ¬ Beta (X 0) (Y 0) := by
  intro h
  obtain ⟨_,e,s,a⟩ := g h
  exact finiteStop p q e s a 0 h

theorem apart (p : Long c X Y) (q : Short c b X Y) (g : Guard c k X Y)
    (e : Prints c S) : Apart X Y := by
  intro i
  induction i with
  | zero => exact safe p q g
  | succ _ ih => exact fun h => ih ((moves p q e).mpr h)

theorem finiteBudget (x u v : Nat → Closed) (c : Data) (m : Nat)
    (q : ∀ t, t < m → Beta (x t) (cell c (u t) (v t))) :
    ∃ r, ∀ t, t < m → Compare r (x t) (cell c (u t) (v t)) := by
  induction m with
  | zero => exact ⟨0,by intro t w; omega⟩
  | succ m ih =>
    obtain ⟨r,a⟩ := ih (fun t l => q t (by omega))
    obtain ⟨s,f⟩ := compareIff.mp (q m (by omega))
    refine ⟨r+s,?_⟩
    intro t l
    by_cases w : t = m
    · subst t
      exact Directed.Criteria.extend f (by omega)
    · exact Directed.Criteria.extend (a t (by omega)) (by omega)

theorem repeatBudget (p : Row c X Y) {m : Nat} (l : 0 < m)
    (h : Beta (X (i+m)) (X i)) :
    ∃ r, ∀ t, Compare r (X (i+t%m)) (cell c (X (i+(t+1)%m)) (Y (i+t%m+1))) := by
  obtain ⟨r,f⟩ := finiteBudget (fun t => X (i+t)) (fun t => X (i+(t+1)%m))
    (fun t => Y (i+t+1)) c m (by
      intro t u
      apply (p (i+t)).trans
      apply Steps.congr _ _ .refl
      rw [Nat.add_assoc]
      by_cases v : t+1 = m
      · rw [v,Nat.mod_self,Nat.add_zero]
        exact h
      · rw [Nat.mod_eq_of_lt (by omega : t+1 < m)]
        exact .refl)
  refine ⟨r,?_⟩
  intro t
  have a := f (t%m) (Nat.mod_lt _ l)
  rw [Nat.mod_add_mod] at a
  exact a

theorem noRepeat (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (l : i < j) (h : Beta (X i) (X j)) : False := by
  have u : Beta (X (i+(j-i))) (X i) := by rw [show i+(j-i) = j by omega]; exact h.symm
  obtain ⟨r,w⟩ := repeatBudget (longRow p) (by omega : 0 < j-i) u
  apply bounded (U := fun t => X (i+t%(j-i))) (V := fun t => Y (i+t%(j-i)+1))
    e p d w i 0
  rw [Nat.zero_mod]
  exact .refl

theorem first (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (h : Beta (X i) (X j)) : i = j := by
  by_cases l : i < j
  · exact (noRepeat e p d l h).elim
  by_cases r : j < i
  · exact (noRepeat e p d r h.symm).elim
  omega

theorem second (e : Prints c S) (p : Long c X Y) (q : Short c b X Y)
    (d : Apart X Y) (h : Beta (Y i) (Y j)) : i = j := by
  have t : Apart Y X := fun t l => d t l.symm
  have w := History.next e (shortRow q) t (shortRow q) h
  exact Nat.succ.inj (first e p d w.2)

/-- All hypotheses about the producer are explicit. The full list
obligations are only used in the absence of a reported collision. -/
theorem result (p : Long c X Y) (q : Short c b X Y) (g : Guard c k X Y)
    (run : ¬ Beta (X 0) (Y 0) → Prints c S ∧ ∀ w, Beta (cell c w w) k) :
    (∀ x y u v, Beta (cell c x y) (cell c u v) ↔
      (Beta x u ∧ Beta y v) ∨ (Beta x y ∧ Beta u v)) ∧
    (∀ i, ¬ Beta (X i) k ∧ ¬ Beta (Y i) k) ∧
    (∀ i j, Beta (X i) (X j) → i = j) ∧
    (∀ i j, Beta (Y i) (Y j) → i = j) ∧
    (∀ i j, ¬ Beta (X i) (Y j)) := by
  obtain ⟨e,w⟩ := run (safe p q g)
  have a := apart p q g e
  have y : Apart Y X := fun t h => a t h.symm
  exact ⟨fun _ _ _ _ => kernel e w,fun i =>
    ⟨away e w (longRow p) a i,away e w (shortRow q) y i⟩,
    fun _ _ => first e p a,fun _ _ => second e p q a,across e p a q⟩

end FrontierResearch.DiagonalTest.Distinct
