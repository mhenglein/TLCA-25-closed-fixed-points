# Tail.lean

Historical Lean input for hourly/20261227-0524/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace PaidTail

-- One delivery corner contains a witness for a packet p
-- and m currently remaining old fields. A new printed child
-- costs u≥1 fields. On agreement with a front the input cost
-- is bounded on both sides. No bound on w by the original i.
variable {P : Type} (atPacket : P → Nat → Prop)
  (atInput : P → Nat → Nat → Prop) (floor : Nat)
def OneMove (p : P) (m : Nat) : Prop :=
  (∃ w cost, atInput p w cost ∧ floor ≤ w+1+cost ∧ w+1+cost ≤ m) ∨
  (∃ next u, 1 ≤ u ∧ u ≤ m ∧ atPacket next (m-u) ∧ floor ≤ m-u)

theorem descend (step : ∀ p m, atPacket p m → OneMove atPacket atInput floor p m)
    (H : Nat) (p : P) (start : atPacket p H) :
    ∃ (q : P) (D w cost : Nat), atInput q w cost ∧
        D+floor ≤ H ∧ floor ≤ w+1+cost ∧ D+w+1+cost ≤ H := by
  induction H using Nat.strongRecOn generalizing p with
  | ind H ih =>
    rcases step p H start with ⟨w,c,a,b,d⟩ | ⟨next,u,l,k,m,_⟩
    · exact ⟨p,0,w,c,a,by omega,b,by omega⟩
    · obtain ⟨q,D,w,c,a,b,d,e⟩ := ih (H-u) (by omega) next m
      exact ⟨q,u+D,w,c,a,by omega,d,by omega⟩

-- Number of charged blocks with ≥2 starts in the last floor
-- fields after removing the last block.
def many : List Nat → Nat
 | [] => 0
 | x::xs => (if 2 ≤ x then 1 else 0) + many xs

theorem charges (p : Nat) (xs : List Nat)
    (cap : ∀ x ∈ xs, x ≤ p+1) :
    xs.sum ≤ xs.length + p * many xs := by
  induction xs with
  | nil => simp [many]
  | cons x xs ih =>
    have h := ih (fun y hy => cap y (by simp [hy]))
    have := cap x (by simp)
    rw [List.sum_cons, List.length_cons, many, Nat.mul_add]
    split <;> simp only [Nat.mul_one, Nat.mul_zero] <;> omega

theorem counted {h i r l t p extra last : Nat} {xs : List Nat}
    (marked : r ≤ l) (first : l ≤ h+p+1)
    (exitPaid : h+i+1+r ≤ l+t)
    (blocks : xs.length+1 = r) (cap : ∀ x ∈ xs, x ≤ extra+1)
    (cut : xs.sum+last=min t (h+i+1)) (back : last ≤ p) :
    i ≤ 2*p + extra * many xs := by
  have := charges extra xs cap
  omega

-- At most one pair straddles the boundary. The class list records
-- the side and four actual selection or node numbers per retained pair.
theorem repeated {n i p extra count : Nat} (cost : i ≤ 2*p + extra*count)
    (bound : extra ≤ p) (L : List Nat) (keep : count ≤ L.length+1)
    (idx : ∀ z ∈ L, z < 2*n^4) (K : Nat)
    (small : ∀ z, L.count z ≤ K) :
    i ≤ 3*p + extra*(2*n^4*K) := by
  have lim := RepeatExit.discarded L (2*n^4) K idx small
  have factor := Nat.mul_le_mul_left extra (show count ≤ 2*n^4*K+1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at factor
  omega

-- Last two starts end at a and a', with depth gap ≥2.
theorem oneSplit (start a b split : Nat) (sep : a+2 ≤ b)
    (second : split < start+a) :
    split < start+b-1 := by omega

theorem fit (D f H u : Nat) (kept : D+f ≤ H)
    (tail : H < u+f) : D < u := by omega

theorem capNine (t : Nat) (two : 2 ≤ t)
    (first last : Nat) (f : 1 ≤ first) (l : last ≤ 9)
    (spacing : first+8*(t-1) ≤ last) :
    first=1 ∧ last=9 ∧ t=2 := by omega

#print axioms descend
#print axioms counted
#print axioms repeated
#print axioms oneSplit
#print axioms fit
#print axioms capNine
end PaidTail

```
