import FrontierResearch.DiagonalTest.Cost

/-! A finite list cannot support coincidence at any depth. This includes
a possible tail of equal but unlisted pairs after a stop. -/
namespace FrontierResearch.DiagonalTest.Stop
open T Stages Directed.Budget Steps Cost
set_option autoImplicit false
variable {c : Data} {b i r : Nat} {X Y : Nat → Closed}
  {k z : Closed} {S : Closed → Prop} {d : List Closed}

def Long (c : Data) (X Y : Nat → Closed) :=
  ∀ i, Slow c i (X i) (X (i+1)) (Y (i+1))

def Short (c : Data) (b : Nat) (X Y : Nat → Closed) :=
  ∃ W : Nat → Closed, (∀ i, Beta (W i) (X (i+1))) ∧
    ∀ i, Compare b (Y i) (cell c (Y (i+1)) (W i))

theorem shortBeta (q : Short c b X Y) (i : Nat) :
    Beta (Y i) (cell c (Y (i+1)) (X (i+1))) := by
  obtain ⟨W,h,u⟩ := q
  exact (u i).sound.trans (Steps.congr c .refl (h i))

def Active (c : Data) (k : Closed) (S : Closed → Prop) :=
  ∀ w, S w → Beta (cell c w w) k

theorem moves (p : Long c X Y) (q : Short c b X Y) (e : Prints c S) :
    Beta (X i) (Y i) ↔ Beta (X (i+1)) (Y (i+1)) := by
  have a := (unfoldSlow (p i)).sound
  have f := shortBeta q i
  exact ⟨fun h => (reverse e).mp (a.symm.trans (h.trans f)),
    fun h => a.trans (((reverse e).mpr h).trans f.symm)⟩

theorem later (p : Long c X Y) (q : Short c b X Y) (e : Prints c S)
    (eq : Beta (X i) (Y i)) {j : Nat} (l : i ≤ j) : Beta (X j) (Y j) := by
  induction l with
  | refl => exact eq
  | step _ ih => exact (moves p q e).mp ih

theorem earlier (p : Long c X Y) (q : Short c b X Y) (e : Prints c S)
    (s : S k) (a : Active c k S) (eq : Beta (X i) (Y i))
    {j : Nat} (l : i ≤ j) (h : Beta (X j) k) : Beta (X i) k := by
  induction l with
  | refl => exact h
  | @step n le ih =>
    have t := later p q e eq (Nat.le.step le)
    have f := t.symm.trans h
    exact ih ((unfoldSlow (p n)).sound.trans ((Steps.congr c h f).trans (a k s)))

theorem escape (p : Long c X Y) (q : Short c b X Y) (e : Prints c S)
    (a : Active c k S) {i r : Nat} (l : b ≤ i) (t : ∀ j, i ≤ j → ¬ Beta (X j) k)
    (g : Compare r (X i) (Y i)) : False := by
  obtain ⟨W,_,u⟩ := show Short c b X Y from q
  obtain ⟨j,h,w⟩ := outside e a (p i) (t i (Nat.le_refl _)) g (u i) l
  exact escape p q e a (Nat.le.step l) (fun n m => t n (by omega)) w
termination_by r

/-- Once two entries agree there cannot be a last visit to the anchor.
This part does not require finitely many sources. -/
theorem anchored (p : Long c X Y) (q : Short c b X Y) (e : Prints c S)
    (s : S k) (a : Active c k S) (eq : Beta (X i) (Y i)) :
    Beta (X i) k := by
  apply Classical.byContradiction
  intro n
  have g := later p q e eq (Nat.le_add_right i b)
  obtain ⟨_,w⟩ := compareIff.mp g
  exact escape p q e a (by omega) (fun _ l h => n (earlier p q e s a eq (by omega) h)) w

theorem noTail (p : Long c X Y) (e : Prints c S) (s : S k)
    (a : ∀ w, S w → Beta w k → Compare b w (cell c k k))
    {i r : Nat} {z : Closed} (l : b ≤ i) (t : ∀ j, i ≤ j → Beta (X j) k)
    (m : S z) (g : Compare r (X i) z) : False := by
  have u := a z m (g.sound.symm.trans (t i (Nat.le_refl _)))
  obtain ⟨j,w,h,y,f⟩ := hit e s (p i) g u l
  exact noTail p e s a (Nat.le.step l) (fun n r => t n (by omega)) y f
termination_by r

theorem finiteStop (p : Long c X Y) (q : Short c b X Y)
    (e : Prints c (· ∈ d)) (s : k ∈ d) (a : Active c k (· ∈ d)) (i : Nat) :
    ¬ Beta (X i) (Y i) := by
  intro eq
  obtain ⟨r,w⟩ := finiteCost d (cell c k k)
  have f : ∀ y ∈ d, Beta y k → Compare r y (cell c k k) :=
    fun y h t => w y h (t.trans (a k s).symm)
  have z : ∀ j, i+r ≤ j → Beta (X j) k :=
    fun _ l => anchored p q e s a (later p q e eq (by omega))
  obtain ⟨_,g⟩ := compareIff.mp (z (i+r) (Nat.le_refl _))
  exact noTail p e s f (by omega) z s g

end FrontierResearch.DiagonalTest.Stop
