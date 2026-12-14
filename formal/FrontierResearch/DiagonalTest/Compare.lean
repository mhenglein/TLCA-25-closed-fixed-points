import FrontierResearch.DiagonalTest.Build

/-! Comparison with an earlier history. A new delay at depth i can
pay for every step through depth 2i of each earlier history. -/
namespace FrontierResearch.DiagonalTest.Compare
open T Stages Directed.Budget Steps Cost Stop History
set_option autoImplicit false
variable {c : Data} {i j b : Nat} {X Y U V : Nat → Closed} {S : Closed → Prop}

/-- No bound on the later history's time after its compulsory delay. -/
def Leads (c : Data) (X Y U V : Nat → Closed) :=
  ∀ i j, j ≤ 2*i → ∃ b, Slow c b (X i) (X (i+1)) (Y (i+1)) ∧
                              Compare b (U j) (cell c (U (j+1)) (V (j+1)))

theorem descend (e : Prints c S) (d : Apart X Y) (g : Leads c X Y U V)
    {i j r : Nat} (l : j ≤ 2*i) (w : Compare r (X i) (U j)) : False := by
  obtain ⟨_,p,q⟩ := g i j l
  obtain ⟨_,lt,t⟩ := follow e p (d _) w q (Nat.le_refl _)
  exact descend e d g (by omega) t
termination_by r

theorem first (e : Prints c S) (p : Row c X Y) (q : Row c U V)
    (d : Apart X Y) (g : Leads c X Y U V) (i j : Nat) : ¬ Beta (X i) (U j) := by
  intro h
  obtain ⟨_,w⟩ := compareIff.mp (along e p d q h j)
  exact descend e d g (by omega) w

theorem disjoint (e : Prints c S) (p : Long c X Y) (q : Short c b X Y)
    {r : Nat} (f : Long c U V) (t : Short c r U V) (d : Apart X Y) (w : Apart U V)
    (g : Leads c X Y U V) (i j : Nat) :
    ¬ Beta (X i) (U j) ∧ ¬ Beta (X i) (V j) ∧
    ¬ Beta (Y i) (U j) ∧ ¬ Beta (Y i) (V j) := by
  have a := first e (longRow p) (longRow f) d g
  refine ⟨a _ _,across e p d t _ _,fun h => across e f w q _ _ h.symm,?_⟩
  intro h
  have y : Apart Y X := fun n s => d n s.symm
  exact a _ _ (History.next e (shortRow q) y (shortRow t) h).2

/-- A single uniform open proof of the first-entry recurrence would
supply a constant bound at all its instances. -/
theorem noBound (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (r : ∀ t, Beta (X (i+t)) (U t)) (V : Nat → Closed) (b : Nat) :
    ∃ t, ¬ Compare b (U t) (cell c (U (t+1)) (V t)) := by
  apply Classical.byContradiction
  intro h
  have f : ∀ t, Compare b (U t) (cell c (U (t+1)) (V t)) :=
    fun t => Classical.byContradiction (fun q => h ⟨t,q⟩)
  exact bounded e p d f i 0 (r 0)

end FrontierResearch.DiagonalTest.Compare
