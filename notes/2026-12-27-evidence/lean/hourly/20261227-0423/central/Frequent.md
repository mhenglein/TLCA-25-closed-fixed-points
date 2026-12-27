# Frequent.lean

Historical Lean input for hourly/20261227-0423/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace RepeatExit
-- The first b-crossing occurs before the exit. Ceil(p/8) ≤ p suffices.
theorem crossing {j r b p q d h l i t before : Nat} (big : b+2*p+q+4 < i)
    (J : j ≤ r) (pre : before+1 ≤ j+b-1)
    (jump : t ≤ before+p) (rise : j+b ≤ t)
    (floorBound : j=r → i+r ≤ t+d)
    (cost : d ≤ p) (len : l ≤ h+d+1) :
    j < r ∧ l+t-j ≤ h+b+2*p+1 ∧ h+b+2*p+2 < h+i+1 := by
  omega

-- A bounded number of steps can violate the potential inequality.
-- The loss on each such step is ≤p, the potential jump is ≤N.
inductive Run {V : Type} (w : V → Nat) (p cut : Nat) :
    Nat → Nat → V → Nat → Prop
 | done {k v d} : d ≤ cut → Run w p cut k 0 v d
 | ordinary {k c v u d d' a b} : d+b=d'+a → w v + a ≤ w u + b + 8 →
     Run w p cut k c u d' → Run w p cut (k+1) c v d
 | exceptional {k c v u d d' a b} : d+b=d'+a → a ≤ p →
     Run w p cut k c u d' → Run w p cut (k+1) (c+1) v d

theorem toll {V : Type} (w : V → Nat) (N : Nat) (lim : ∀ v, w v ≤ N)
    {k c p cut d : Nat} {v : V} (h : Run w p cut k c v d) :
    w v + d ≤ N+cut+8*k+c*(N+p) := by
  induction h with
  | @done k v d small => have := lim v; omega
  | ordinary loss edge _ ih => omega
  | @exceptional k c v u d d' a b loss cap _ ih =>
    rw [Nat.add_mul, Nat.one_mul]
    have := lim v
    omega

theorem impossible {V : Type} (w : V → Nat) {N p q j t b m c : Nat}
    (lim : ∀ v, w v ≤ N) (jpos : 1 ≤ j) (rise : j+b ≤ t)
    (budget : c ≤ m) (room : N+p+q+m*(N+p) < 8*b)
    {v : V} (h : Run w p (p+q+1) (j-1) c v (1+8*(t-1))) : False := by
  have := toll w N lim h
  have := Nat.mul_le_mul_right (N+p) budget
  omega

theorem fourth (n : Nat) (large : 46 ≤ n) : n^4 ≤ 2^(n-n/2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 48
    · have : n=46 ∨ n=47 := by omega
      rcases this with rfl|rfl <;> decide
    obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2, by omega⟩
    have old := ih k (by omega) (by omega)
    have h1 := Nat.pow_le_pow_left (show 8*(k+2) ≤ 9*k by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow] at h1
    rw [show k+2-(k+2)/2=(k-k/2)+1 by omega, Nat.pow_succ 2 (k-k/2)]
    omega

theorem allowance {n i p q : Nat} (large : 47 ≤ n)
    (idx : 2^n ≤ i+1) (bits : p+q ≤ n) :
    let N := 2*n^3
    let B := 2^(n/2)
    N+p+q+(n*B)*(N+p) < 8*(i/2) ∧ i/2+2*p+q+4 < i := by
  dsimp only
  have h4 := Nat.mul_le_mul_right (2^(n/2)) (fourth n (by omega))
  rw [←Nat.pow_add, Nat.sub_add_cancel (show n/2 ≤ n by omega)] at h4
  have hx := Vertical.powBound n (by omega)
  have c := Nat.mul_le_mul_left n (show 47 ≤ n by omega)
  have d := Nat.mul_le_mul_left (n^2) (show 47 ≤ n by omega)
  have f := Nat.mul_le_mul_left (n^3) (show 47 ≤ n by omega)
  have hB : 1 ≤ 2^(n/2) := Nat.pow_pos (by decide)
  have base : 2*n^3+n ≤ n^4/2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at *
    omega
  have a := Nat.mul_le_mul_left (n*2^(n/2)) (show p ≤ n by omega)
  have e := Nat.mul_le_mul_right (2^(n/2)) (show 2*n^2 ≤ n^4 by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at c d f ⊢
    omega)
  have g := Nat.mul_le_mul_left (n^4) hB
  have p1 : n*2^(n/2)*(2*n^3) = 2*(n^4*2^(n/2)) := by
    rw [show n^4 = n^3*n by rfl]
    ac_rfl
  have p2 : n*2^(n/2)*n = n^2*2^(n/2) := by rw [Nat.pow_two];ac_rfl
  rw [Nat.mul_add (n*2^(n/2)),p1]
  rw [p2] at a
  rw [Nat.mul_assoc] at e
  have space : 8*n ≤ 2^n := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at c d
    omega
  have h3 : n^3 = n*n*n := by simp [Nat.pow_succ]
  rw [←h3] at hx
  omega

#print axioms crossing
#print axioms impossible
#print axioms allowance
end RepeatExit

namespace RepeatExit
-- The list contains one occurrence number per discarded edge, in walk
-- order. Each such edge has a distinct layer k+c−1.
theorem discarded (L : List Nat) (n B : Nat)
    (small : ∀ z ∈ L, z < n) (visits : ∀ z, L.count z ≤ B) :
    L.length ≤ n*B := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons h t => exact False.elim (Nat.not_lt_zero h (small _ (by simp)))
  | succ n ih =>
    let K := L.filter (fun z => z != n)
    have lower : ∀ z ∈ K, z < n := by
      intro z hz
      have := List.mem_filter.mp hz
      have hz1 := small z this.1
      have hn : z ≠ n := by simpa using this.2
      omega
    have lowCount : ∀ z, K.count z ≤ B := by
      intro z
      apply Nat.le_trans _ (visits z)
      exact (List.filter_sublist (p:=fun x => x != n) (l:=L)).count_le z
    have split : K.length + L.count n = L.length := by
      clear visits small lower lowCount
      unfold K
      induction L with
      | nil => simp
      | cons x L h =>
        by_cases hx : x=n
        · subst x; simp;omega
        · simp [hx];omega
    have a := ih K lower lowCount
    have b := visits n
    rw [Nat.succ_mul]
    omega

-- At p=9 enough surplus remains even with all discarded U sites.
theorem window (n b q B : Nat) (size : 2 ≤ n)
    (room : 2*n^3+9+q+(n*B)*(2*n^3+9) < 8*b) :
    n*B < (8*b-(9+q))/8 := by
  have : 8 ≤ n^3 := Nat.pow_le_pow_left size 3
  rw [Nat.mul_add] at room
  omega
#print axioms discarded
#print axioms window
end RepeatExit

```
