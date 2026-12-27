# Score.lean

Historical Lean input for hourly/20261227-0728/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Link
open D
variable {A B : Type} {k : Nat} {p q : B → Nat} {m n o : D A B}

-- Numerical maximum over all live boxes with the same right-edge rule.
def score {A B : Type} (p q : B → Nat) : D A B → Nat
 | var _ => 0
 | lam t | tag _ t => score p q t
 | app f a => max (score p q f) (score q q a)
 | box _ l r t =>
   max (level p l r) (score (extend p 0) (extend q (level p l r)) t)

theorem scoreOK (x : D A B) : score p q x ≤ k ↔ OKR k p q x := by
  induction x <;> simp only [score,OKR,Nat.max_le,Nat.zero_le, *]

theorem Path.scoreBound (s : Path m n) (d : Below p q) :
    score p q n ≤ score p q m :=
  (scoreOK n).mpr (s.keepsR d ((scoreOK m).mp (Nat.le_refl _)))

theorem reachesScore : Reaches (k+1) p q m ↔ k+1 ≤ score p q m := by
  constructor
  · intro s
    exact s.lower ((scoreOK m).mp (Nat.le_refl _))
  · intro a
    apply extract
    intro b
    have := (scoreOK m).mpr b
    omega
#print axioms Path.scoreBound
#print axioms reachesScore
end Link

```
