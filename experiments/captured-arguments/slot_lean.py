"""Send the local height and block estimates to Lean on stdin."""
print(r"""import Std
set_option autoImplicit false
namespace Slot
-- One interval is bracketed by exterior visits. Counts list successive
-- blocks of d levels. The last terminal is never entered.
def weight (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + b * weight b xs

inductive Cost (A : Nat) : List Nat → Nat → Prop
  | nil : Cost A [] 0
  | layer {x y z : Nat} {xs : List Nat} :
      Cost A xs z → y ≤ A * (x + z) → Cost A (x :: xs) y

variable {A b d r a N H h j y M D : Nat} {xs : List Nat}

theorem charge (ab : A ≤ b) (C : Cost A xs y) : y ≤ A * weight b xs := by
  induction C with
  | nil => simp [weight]
  | @layer x y z xs _ bound ih =>
    exact Nat.le_trans bound (Nat.mul_le_mul_left A (Nat.add_le_add_left
      (Nat.le_trans ih (Nat.mul_le_mul_right _ ab)) x))

-- The skipped initial blocks improve the estimate without an additive
-- constant per iteration.
theorem late (ab : A ≤ b) (C : Cost A xs y) (L R : Nat)
    (pay : b^R * weight b xs ≤ L) : b^R * y ≤ A * L := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (charge ab C))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ pay

-- One terminal visit, traced through period blocks to an ordinary origin.
-- The factor d is positive. The final block may also change height.
inductive Journey (d a : Nat) : Nat → Nat → Nat → Nat → Prop
  | arrives {N H j h : Nat} : N ≤ j → H ≤ h+a → Journey d a N H j h
  | further {N H H' j h : Nat} : H ≤ H'+a → Journey d a (N+d) H' j h → Journey d a N H j h

theorem spent (hd : 0 < d) (ar : a ≤ r) (t : Journey d a N H j h) :
    H + r*N ≤ h + r*j + a := by
  induction t with
  | @arrives N H j h le bound =>
    have s := Nat.mul_le_mul_left r le
    omega
  | @further N H H' j h bound _ ih =>
    rw [Nat.mul_add] at ih
    have step : a ≤ r*d := Nat.le_trans ar (by simpa using Nat.mul_le_mul_left r (show 1 ≤ d from hd))
    omega

theorem below (hd : 0 < d) (ar : a ≤ r) (t : Journey d a N H j h)
    (margin : h + r*j ≤ M+D) : H + r*N ≤ M+D+a := by
  have := spent hd ar t
  omega

theorem notTerminal (hd : 0 < d) (ar : a ≤ r) (t : Journey d a N H j h)
    (margin : h + r*j ≤ M+D) (lag : Nat) (near : M ≤ H+lag)
    (cut : D+a+lag < r*N) : False := by
  have := below hd ar t margin
  omega

-- Upper bound on levels of the pending pushes at an exterior visit.
theorem stackBelow {i c lag : Nat} (margin : H + r*j ≤ M+D)
    (near : M ≤ H+lag) (pending : i ≤ j+c) (cut : D+lag+r*c < r*N) :
    i < N := by
  apply Nat.lt_of_not_ge
  intro le
  have h' := Nat.mul_le_mul_left r (Nat.le_trans le pending)
  rw [Nat.mul_add] at h'
  omega

-- Check the entire interior word, including empty words and boundary
-- peaks. One step erases an optional adjacent peak and an optional lookup
-- immediately before the retained visit to the body or saved operand.
inductive Word : List Nat → List Nat → Prop
  | nil : Word [] []
  | keep {x : Nat} {u v : List Nat} : Word u v → Word (x::u) (x::v)
  | look {x : Nat} {u v : List Nat} : Word u v → Word (x::x::u) (x::v)
  | peak {x : Nat} {u v : List Nat} : Word u v → Word (x::(x+1)::x::u) (x::v)
  | both {x : Nat} {u v : List Nat} : Word u v → Word (x::(x+1)::x::x::u) (x::v)

def above (k : Nat) (u : List Nat) := ∀ i ∈ u, k < i

theorem minimum {u v : List Nat} (k : Nat) (w : Word u v) : above k u ↔ above k v := by
  induction w <;> simp [above] at * <;> grind

theorem heights {u v : List Nat} (w : Word u v) :
    ∀ i ∈ u, ∃ j ∈ v, j ≤ i ∧ i ≤ j + 1 := by
  induction w <;> simp at * <;> grind

theorem lengths {u v : List Nat} (w : Word u v) :
    v.length ≤ u.length ∧ u.length ≤ 4 * v.length := by
  induction w <;> simp only [List.length_cons, List.length_nil] <;> omega

#print axioms minimum
#print axioms heights
#print axioms lengths

#print axioms charge
#print axioms late
#print axioms spent
#print axioms below
#print axioms notTerminal
#print axioms stackBelow
end Slot""")
