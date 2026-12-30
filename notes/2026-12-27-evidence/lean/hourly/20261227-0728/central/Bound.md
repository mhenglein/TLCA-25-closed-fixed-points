# Bound.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean

theorem Hit.keeps (s : Hit m n o) (d : Below p q)
    (l : OK k q q m) (r : OK k q q n) : OK k p q o := by
  induction s with
  | fire body a =>
    apply safePs body l (give a) id d (belowRefl _) d
    intro i;cases i with
    | none => exact r
    | some => trivial
  | relay _ _ ih => exact ih d l r
  | cross _ _ _ _ ih =>
    refine ⟨Nat.zero_le _, ih (belowExt d (Nat.le_refl 0)) ?_ ?_⟩
    · exact weaken _ l.2 (belowRefl _) (belowExt (belowRefl _) (Nat.zero_le _))
    · exact safeRn _ r id some (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)

theorem Step.keeps (s : Step m n) (d : Below p q) (ok : OK k p q m) : OK k p q n := by
  induction s with
  | atom => trivial
  | under _ ih => exact ih (belowRefl _) ok
  | pair _ _ l r => exact ⟨l (belowRefl _) ok.1,r (belowRefl _) ok.2⟩
  | use _ _ ih => exact ih d ok
  | region _ _ _ _ ih => exact ⟨ok.1,ih (belowExt d (Nat.zero_le _)) ok.2⟩
  | root _ _ _ b l r => exact b.keeps d (l (belowRefl _) ok.1) (r (belowRefl _) ok.2)

theorem Path.keeps (s : Path m n) (d : Below p q) (ok : OK k p q m) : OK k p q n := by
  induction s with
  | refl => exact ok
  | cons u _ ih => exact ih (u.keeps d ok)

def ht {A : Type} : T A → Nat
 | .var _ => 1
 | .lam t => ht t + 1
 | .app f x => max (ht f) (ht x) + 1
def zero (B : Type) : B → Nat := fun _ => 0
def Covers (k : Nat) (t : D A B) := OK k (zero B) (zero B) t

theorem bestBound (r : List B) {d : Nat} (a : ∀ i, p i ≤ d) : best p r ≤ d := by
  induction r with
  | nil => exact Nat.zero_le _
  | cons i _ ih => simp only [best];have := a i;omega

theorem initial (x : D A B) {d : Nat} (lim : d + ht (drop x) ≤ k)
    (a : ∀ i, p i ≤ d) (b : ∀ i, q i ≤ d+1) : OK k p q x := by
  induction x generalizing d with
  | var => trivial
  | lam _ ih =>
    simp only [drop,ht] at lim
    exact ih (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i))
  | app _ _ l r =>
    simp only [drop,ht] at lim
    exact ⟨l (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i)),
      r (d:=d+1) (by omega) b (fun i => Nat.le_succ_of_le (b i))⟩
  | tag _ _ ih => exact ih lim a b
  | box i l r t ih =>
    have h : level p l r ≤ d+1 := by
      have := bestBound r a
      cases l <;> simp [level] <;> omega
    have pos : 1 ≤ ht (drop t) := by cases drop t <;> simp [ht]
    change d + ht (drop t) ≤ k at lim
    refine ⟨by omega, ih lim ?_ ?_⟩
    · intro j;cases j with
      | none => exact Nat.zero_le _
      | some v => exact a v
    · intro j;cases j with
      | none => exact h
      | some v => exact b v

theorem bounded (m : D A B) : Covers (ht (drop m)) m :=
  initial m (d:=0) (by omega) (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)

theorem geometry {u' : Nat} (s : Path m n) (demand : ∀ k, Covers k n → u' ≤ k) :
    u' ≤ ht (drop m) :=
  demand _ (s.keeps (belowRefl _) (bounded m))

theorem cone {u' : Nat} (s : Path m n) (demand : ∀ a, Path n a → ∀ k, Covers k a → u' ≤ k)
    (t : Path m o) : u' ≤ ht (drop o) := by
  obtain ⟨z,l,r⟩ := s.grid t
  exact geometry r (demand z l)

#print axioms Step.keeps
#print axioms Path.keeps
#print axioms bounded
#print axioms geometry
#print axioms cone

```
