# Cut.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace RepeatExit
theorem enough (D a f p q : Nat) (long : p+q+8 < D)
    (len : D=f+a) (cap : a ≤ p) : p+q+1 < D ∧ q+8 < f := by omega

theorem impossible8 {V : Type} (w : V → Nat) {N p q j t b m c : Nat}
    (lim : ∀ v, w v ≤ N) (jpos : 1 ≤ j) (rise : j+b ≤ t)
    (budget : c ≤ m) (room : N+p+q+8+m*(N+p) < 8*b)
    {v : V} (h : Run w p (p+q+8) (j-1) c v (1+8*(t-1))) : False := by
  have := toll w N lim h
  have := Nat.mul_le_mul_right (N+p) budget
  omega
#print axioms impossible8
end RepeatExit

namespace Nine
theorem frequency8 {s q j t b c : Nat}
    (walk : Walk (9+q+8) s (j-1) (1+8*(t-1)) c)
    (pos : 1 ≤ j) (starts : b+j ≤ t) :
    (8*b - (9+q+8)) / 8 ≤ c := by
  have := count walk
  omega

theorem compulsory {s q n B j t b c : Nat}
    (walk : Walk (9+q+8) s (j-1) (1+8*(t-1)) c)
    (pos : 1 ≤ j) (starts : j+b ≤ t)
    (size : 2 ≤ n) (room : 2*n^3+9+q+8+(n*B)*(2*n^3+9) < 8*b) :
    n*B < c :=
  Nat.lt_of_lt_of_le (Supply.windowRoom n b q B size (by omega))
    (frequency8 (b:=b) walk pos (by omega))

theorem offsets {s D a b : Nat} (small : s<8) (pos : 1 ≤ D)
    (found : hit s D a b = 1) :
    a = 9 ∧ b = 0 ∧ (D-1)%8 = s ∧ ((D-1)%16=s ∨ (D-1)%16=s+8) := by
  simp [hit] at found
  omega
#print axioms frequency8
#print axioms compulsory
#print axioms offsets
end Nine

```
