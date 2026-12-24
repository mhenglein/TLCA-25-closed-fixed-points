"""Do the interval gap and the one-column charge imply the quadratic bound?"""
print(r"""import FrontierResearch
set_option autoImplicit false
namespace Forwarding

-- A partial correspondence on frames, ordered by push visit.
structure OrderMap where
  rel : Nat → Nat → Prop
  strict {x x' y y'} : rel x y → rel x' y' → (x < x' ↔ y < y')

variable {M : OrderMap} {u v w x y z : Nat}

def Adj (M : OrderMap) (x y : Nat) := M.rel x y ∨ M.rel y x

theorem adjFlip (a : Adj M x y) : Adj M y x := Or.symm a

theorem neighbors (a : Adj M x y) (b : Adj M x z) :
    y = z ∨ (y < x ∧ x < z) ∨ (z < x ∧ x < y) := by
  rcases a with a | a <;> rcases b with b | b <;>
    have h := M.strict a b <;> have g := M.strict b a <;> omega

theorem sameLater (a : Adj M x y) (b : Adj M z y)
    (r : y ≤ x) (s : y ≤ z) : x = z := by
  have h := neighbors (adjFlip a) (adjFlip b)
  omega

theorem fixed (a : Adj M x x) (b : Adj M x y) : y = x := by
  have h := neighbors a b
  omega

-- Paths allow either orientation at every step. All go to strictly earlier pushes.
inductive Moves (M : OrderMap) : Nat → Nat → Prop
  | stop (x : Nat) : Moves M x x
  | step {x y z : Nat} : Adj M x y → y < x → Moves M y z → Moves M x z

theorem descend (a : Moves M x y) : y ≤ x := by
  induction a with
  | stop => omega
  | step _ _ _ ih => omega

theorem compose (a : Moves M x y) (b : Moves M y z) : Moves M x z := by
  induction a with
  | stop => exact b
  | step m lt _ ih => exact .step m lt (ih b)

theorem last (a : Moves M x y) :
    x = y ∨ ∃ t, Moves M x t ∧ Adj M t y ∧ y < t := by
  induction a with
  | stop => exact .inl rfl
  | @step x u y m lt h ih =>
    rcases ih with rfl | ⟨t, g, b, h'⟩
    · exact .inr ⟨x,.stop _,m,lt⟩
    · exact .inr ⟨t,.step m lt g,b,h'⟩

theorem merge (a : Moves M x z) (b : Moves M y z) :
    Moves M x y ∨ Moves M y x := by
  suffices ∀ d, x - z = d → Moves M x y ∨ Moves M y x from this _ rfl
  intro d hd
  induction d using Nat.strongRecOn generalizing z with
  | ind d ih =>
    rcases last a with rfl | ⟨t, g, ax, lx⟩
    · exact .inr b
    rcases last b with rfl | ⟨u, h, ay, ly⟩
    · exact .inl a
    have eq := sameLater ax ay (Nat.le_of_lt lx) (Nat.le_of_lt ly)
    subst u
    have le := descend g
    exact ih (x-t) (by omega) g h rfl

-- If two old frames are separated only by high intervals, their orbits at the
-- next lower cut are disjoint, even when opposite orientations were chosen.
def Leaves (M : OrderMap) (low : Nat → Prop) (x : Nat) :=
  ∀ t, Adj M x t → t < x → low t

theorem blocked {low : Nat → Prop}
    (gap : ∀ t, y ≤ t → t < x → ¬low t) (out : Leaves M low x)
    (a : Moves M x y) : x = y := by
  cases a with
  | stop => rfl
  | step m lt b => exact False.elim (gap _ (descend b) lt (out _ m lt))

theorem separate {low : Nat → Prop}
    (gap : ∀ t, min x y ≤ t → t < max x y → ¬low t)
    (ox : Leaves M low x) (oy : Leaves M low y)
    (a : Moves M x z) (b : Moves M y z) : x = y := by
  rcases merge a b with g | g
  · exact blocked (fun t u v => gap t (by omega) (by omega)) ox g
  · exact (blocked (fun t u v => gap t (by omega) (by omega)) oy g).symm

-- Repeating one frame anywhere forces it to be fixed even at the start.
inductive Weak (M : OrderMap) : Nat → Nat → Prop
  | stop (x : Nat) : Weak M x x
  | step {x y z : Nat} : Adj M x y → y ≤ x → Weak M y z → Weak M x z

theorem fixedBack (p : Weak M x y) (e : Adj M y y) : x = y := by
  induction p with
  | stop => rfl
  | step g _ _ ih =>
    have h := ih e
    subst_vars
    exact fixed e (adjFlip g)

theorem weakDescend (p : Weak M x y) : y ≤ x := by
  induction p with
  | stop => omega
  | step _ _ _ ih => omega

theorem uniqueRow (p : Weak M x y) (step : Adj M y u) (s : u ≤ y)
    (rest : Weak M u y) (carry : Nat → Prop) (hy : carry y)
    (initial : carry x → ¬Adj M x x) : False := by
  have h := weakDescend rest
  have r : u = y := by omega
  subst u
  have a := fixedBack p step
  subst x
  exact initial hy step
-- Charge a list of observations against an inventory of actual frames.
-- A repeated frame is charged to the medium class with its allowed multiplicity.
def bill (obs inv : List Nat) := (inv.map fun i => obs.count i).sum

theorem extra (obs inv : List Nat) (i : Nat) :
    bill (i :: obs) inv = bill obs inv + inv.count i := by
  induction inv with
  | nil => simp [bill]
  | cons j inv ih =>
    simp only [bill,List.map_cons,List.sum_cons,List.count_cons] at *
    by_cases e : i = j
    · subst j
      simp at *
      omega
    · have e' : j ≠ i := Ne.symm e
      simp [e,e'] at *
      omega

theorem cover (obs inv : List Nat) (sub : obs ⊆ inv) :
    obs.length ≤ bill obs inv := by
  induction obs with
  | nil => exact Nat.zero_le _
  | cons i obs ih =>
    have po := List.count_pos_iff.mpr (sub (List.mem_cons_self (a:=i) (l:=obs)))
    have h := ih (fun x hx => sub (List.mem_cons_of_mem i hx))
    rw [List.length_cons, extra]
    omega

theorem cap (obs inv : List Nat) (middle : Nat → Bool) (bonus : Nat)
    (bd : ∀ i ∈ inv, obs.count i ≤ 1 + if middle i then bonus else 0) :
    bill obs inv ≤ inv.length + bonus * (inv.filter middle).length := by
  induction inv with
  | nil => simp [bill]
  | cons i inv ih =>
    have h := ih (fun j hj => bd j (List.mem_cons_of_mem i hj))
    have v := bd i (by simp)
    change obs.count i + bill obs inv ≤ _
    cases u : middle i <;> simp [u,Nat.mul_succ] at * <;> omega

theorem interval (obs inv : List Nat) (middle : Nat → Bool) (k L : Nat)
    (sub : obs ⊆ inv)
    (size : obs.length = (k+1)^(L+1) - 1)
    (bd : ∀ i ∈ inv, obs.count i ≤ 1 + if middle i then (k+1)^L-1 else 0) :
    (k+1)^(L+1) - 1 ≤ inv.length + ((k+1)^L-1) * (inv.filter middle).length := by
  rw [← size]
  exact Nat.le_trans (cover _ _ sub) (cap _ _ _ _ bd)

theorem total (ds : List Nat) (b n a : Nat)
    (bound : ∀ d ∈ ds, a ≤ n + b*d) :
    ds.length * a ≤ ds.length * n + b * ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have step := bound d (by simp)
    have recd := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul,Nat.succ_mul,Nat.mul_add]
    omega

theorem square (n b : Nat) (ds : List Nat)
    (nPairs : ds.length = b) (disjoint : ds.sum ≤ n)
    (bound : ∀ d ∈ ds, (b+1)^2 - 1 ≤ n + b*d) :
    b*b + 2*b ≤ 2*n := by
  by_cases e : b = 0
  · simp [e]
  have r := total _ _ _ _ bound
  rw [nPairs] at r
  have u := Nat.mul_le_mul_left b disjoint
  have r' : b * ((b+1)^2 - 1) ≤ b * (2*n) := by
    rw [Nat.two_mul, Nat.mul_add]
    omega
  have h := Nat.le_of_mul_le_mul_left r' (Nat.pos_of_ne_zero e)
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_succ, Nat.succ_mul] at h
  omega

#print axioms neighbors
#print axioms sameLater
#print axioms fixed
#print axioms descend
#print axioms compose
#print axioms last
#print axioms merge
#print axioms blocked
#print axioms separate
#print axioms fixedBack
#print axioms weakDescend
#print axioms uniqueRow
#print axioms extra
#print axioms cover
#print axioms cap
#print axioms interval
#print axioms total
#print axioms square
end Forwarding""")
