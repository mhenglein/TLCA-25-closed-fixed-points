import FrontierResearch.DiagonalTest.Stop

/-! The cost of exposing consecutive first entries cannot stay bounded
after reaching the slow side, even if the chosen representatives change. -/
namespace FrontierResearch.DiagonalTest.History
open T Stages Directed.Budget Steps Cost Stop
set_option autoImplicit false
variable {c : Data} {b i j n : Nat} {X Y U V : Nat → Closed}
  {k x y u v : Closed} {S : Closed → Prop}

def Apart (X Y : Nat → Closed) := ∀ i, ¬ Beta (X i) (Y i)

def Row (c : Data) (X Y : Nat → Closed) :=
  ∀ i, Beta (X i) (cell c (X (i+1)) (Y (i+1)))

theorem longRow (p : Long c X Y) : Row c X Y :=
  fun i => (unfoldSlow (p i)).sound

theorem shortRow (q : Short c b X Y) : Row c Y X :=
  shortBeta q

theorem kernel (e : Prints c S) (a : ∀ w, Beta (cell c w w) k) :
    Beta (cell c x y) (cell c u v) ↔
      (Beta x u ∧ Beta y v) ∨ (Beta x y ∧ Beta u v) := by
  constructor
  · intro h
    rcases Steps.split e h with w|w
    · exact .inl w
    · refine .inr ⟨w,?_⟩
      rcases Steps.split e h.symm with t|t
      · exact t.1.trans (w.trans t.2.symm)
      · exact t
  · rintro (⟨r,t⟩|⟨r,t⟩)
    · exact Steps.congr c r t
    · exact (Steps.congr c .refl r.symm).trans
        ((a x).trans ((a u).symm.trans (Steps.congr c .refl t)))

theorem away (e : Prints c S) (a : ∀ w, Beta (cell c w w) k)
    (p : Row c X Y) (d : Apart X Y) (i : Nat) : ¬ Beta (X i) k := by
  intro w
  have t := (p i).symm.trans (w.trans (a k).symm)
  obtain ⟨h,g⟩ := off e t (d _)
  exact d _ (h.trans g.symm)

theorem next (e : Prints c S) (p : Row c X Y) (d : Apart X Y)
    (q : Row c U V) (h : Beta (X i) (U j)) :
    Beta (X (i+1)) (U (j+1)) ∧ Beta (Y (i+1)) (V (j+1)) :=
  off e ((p i).symm.trans (h.trans (q j))) (d _)

theorem along (e : Prints c S) (p : Row c X Y) (d : Apart X Y)
    (q : Row c U V) (h : Beta (X i) (U j)) (n : Nat) :
    Beta (X (i+n)) (U (j+n)) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact (next e p d q ih).1

/-- Recover the precise cost of following the next first entry.
There is no bound on the computation after the compulsory delay. -/
theorem debit (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (g : Compare n (X i) u) (w : Compare b u (cell c v y)) :
    ∃ r, r + (i+1) ≤ n+b ∧ Compare r (X (i+1)) v := by
  obtain ⟨r,h,z⟩ := charge (p i) g w
  refine ⟨r,h,?_⟩
  rcases read e z with t|⟨_,_,s,t⟩
  · exact t.1
  · exact (d _ (s.sound.trans t.sound.symm)).elim

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => total f m + f m

theorem cumulative (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (g : Compare n (X i) (U 0)) {f : Nat → Nat}
    (w : ∀ t, Compare (f t) (U t) (cell c (U (t+1)) (V t))) (m : Nat) :
    ∃ r, r + total (fun t => i+t+1) m ≤ n + total f m ∧ Compare r (X (i+m)) (U m) := by
  induction m with
  | zero => exact ⟨n,Nat.le_refl _,g⟩
  | succ m ih =>
    obtain ⟨_,l,h⟩ := ih
    obtain ⟨r,z,q⟩ := debit e p d h (w m)
    exact ⟨r,by rw [total,total]; omega,q⟩

theorem boundedAux (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (w : ∀ t, Compare b (U t) (cell c (U (t+1)) (V t)))
    {i j r : Nat} (l : b ≤ i) (g : Compare r (X i) (U j)) : False := by
  obtain ⟨_,h,t⟩ := follow e (p i) (d _) g (w j) l
  exact boundedAux e p d w (Nat.le.step l) t
termination_by r

theorem bounded (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (w : ∀ t, Compare b (U t) (cell c (U (t+1)) (V t))) (i j : Nat) :
    ¬ Beta (X i) (U j) := by
  intro h
  have q : Row c U (fun t => V (t-1)) := fun t => (w t).sound
  obtain ⟨_,g⟩ := compareIff.mp (along e (longRow p) d q h b)
  exact boundedAux e p d w (by omega) g

theorem across (e : Prints c S) (p : Long c X Y) (d : Apart X Y)
    (q : Short c b U V) (i j : Nat) : ¬ Beta (X i) (V j) :=
  by
    obtain ⟨_,_,w⟩ := q
    exact bounded e p d w i j

end FrontierResearch.DiagonalTest.History
