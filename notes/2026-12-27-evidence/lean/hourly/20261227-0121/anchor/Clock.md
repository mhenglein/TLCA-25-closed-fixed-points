# Clock.lean

Historical Lean input for hourly/20261227-0121/anchor. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace H27Clock
-- A boolean encodes participation of a round in the single enabled supply.
-- Nonparticipant rounds can contain arbitrary exterior work.
def pulse (b : Bool) : Nat := if b then 1 else 0
def count : List Bool → Nat
 | [] => 0
 | b::s => pulse b + count s

-- The two outgoing round statuses after developing the other round.
-- A common activation cancels. All remaining ones survive.
def passRow (p : Bool) : List Bool → Bool × List Bool
 | [] => (p, [])
 | q::qs =>
    let z := passRow (p && !q) qs
    (z.1,(q && !p)::z.2)

def project : List Bool → List Bool → List Bool
 | [], _ => []
 | p::ps, qs =>
    let z := passRow p qs
    z.1 :: project ps z.2

theorem row (p : Bool) (qs : List Bool) :
    pulse (passRow p qs).1 = pulse p - count qs ∧
    count (passRow p qs).2 = count qs - pulse p := by
  induction qs generalizing p with
  | nil => simp [passRow, count]
  | cons q qs ih =>
    have step := ih (p && !q)
    simp only [passRow, count]
    cases p <;> cases q <;> simp [pulse] at step ⊢ <;> omega

theorem grid (ps qs : List Bool) :
    count (project ps qs) = count ps - count qs := by
  induction ps generalizing qs with
  | nil => simp [project,count]
  | cons p ps ih =>
    simp only [project, count, ih, (row p qs).1, (row p qs).2]
    omega

def starts (n : Nat) := (n+7)/8

theorem serial (ps qs : List Bool) (b : Nat) (complete : count qs = 8*b) :
    starts (count (project ps qs)) = starts (count ps) - b := by
  rw [grid, complete]
  unfold starts
  omega

theorem lengthBound (ps : List Bool) : count ps ≤ ps.length := by
  induction ps with
  | nil => decide
  | cons p ps ih => cases p <;> simp [pulse,count] <;> omega

theorem fullFloor (ps qs : List Bool) {b r i p lost : Nat}
    (complete : count qs = 8*b)
    (floorHit : r+i+1 ≤ b + starts (count (project ps qs)))
    (early : b ≤ i)
    (waste : ps.length + lost ≤ r*p) :
    r+i+1 ≤ starts (count ps) ∧ 8*i+1+lost ≤ r*(p-8) := by
  rw [serial ps qs b complete] at floorHit
  have hc := lengthBound ps
  unfold starts at *
  rw [Nat.mul_sub]
  omega

-- The input 'both' is a lower bound from the nested fields at the
-- residual join. The two paths, each measured at the same source, run
-- at most pr and qk rounds. The upper bound uses the longer path.
theorem diagonal {x y h hnext cut r k p q : Nat}
    (left : x ≤ p*r) (right : y ≤ q*k)
    (both : min cut (hnext+r) ≤ h + starts (max x y))
    (early : h + starts (max (p*r) (q*k)) < cut) :
    hnext + r ≤ h + starts (max (p*r) (q*k)) := by
  unfold starts at *
  omega

#print axioms grid
#print axioms serial
#print axioms fullFloor
#print axioms diagonal
end H27Clock

```
