# Phase.lean

Historical Lean input for hourly/20261226-2316/phase. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
namespace Phase

-- Does each actual split force a suffix edge on a chosen ordered path?
inductive W (X : Type) where
  | leaf (x : X)
  | cat (l r : W X)
  | box (a : Bool) (inner : W X)

variable {X U : Type}
def sub (f : U → W X) : W U → W X
  | .leaf u => f u
  | .cat l r => .cat (sub f l) (sub f r)
  | .box b w => .box b (sub f w)

inductive Path : W X → List Bool → X → Prop where
  | leaf (x : X) : Path (.leaf x) [] x
  | left {l r s x} : Path l s x → Path (.cat l r) s x
  | right {l r s x} : Path r s x → Path (.cat l r) s x
  | box {w s x b} : Path w s x → Path (.box b w) (b :: s) x

theorem peel (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (w : W U) {s : List Bool} {x : X} (hp : Path (sub a w) s x) :
    ∃ (u : U) (t v : List Bool), s = t ++ v ∧ Path (a u) v x ∧ Path (sub b w) t (dest u) := by
  induction w generalizing s with
  | leaf u => exact ⟨u, [], s, rfl, hp, hb u⟩
  | cat l r il ir =>
    simp only [sub] at hp ⊢
    cases hp with
    | left h =>
      obtain ⟨u,t,v,e,f,g⟩ := il h
      exact ⟨u,t,v,e,f,.left g⟩
    | right h =>
      obtain ⟨u,t,v,e,f,g⟩ := ir h
      exact ⟨u,t,v,e,f,.right g⟩
  | box c w ih =>
    simp only [sub] at hp ⊢
    cases hp with
    | box h =>
      obtain ⟨u,t,v,e,f,g⟩ := ih h
      exact ⟨u,c::t,v,by rw [e]; rfl,f,.box g⟩

-- The certificate is finite for a periodic prefix language with a finite state.
theorem charge (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (allowed : List Bool → Prop)
    (pref : ∀ t v, allowed (t ++ v) → allowed t)
    (pot : X → List Bool → Nat) (K p : Nat) (bound : ∀ x s, pot x s ≤ K)
    (localBound : ∀ u t v x, allowed (t ++ v) → Path (a u) v x →
      v.length + pot x (t ++ v) ≤ 8 + pot (dest u) t)
    (history : Nat → W X)
    (start : ∀ s x, Path (history 0) s x → s.length ≤ p)
    (j : Nat)
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (s : List Bool) (x : X) (valid : allowed s) (hit : Path (history j) s x) :
    s.length + pot x s ≤ 8*j + p + K := by
  induction j generalizing s x with
  | zero =>
    have := start s x hit
    have := bound x s
    omega
  | succ k ih =>
    obtain ⟨w, hw, hw'⟩ := links k (by omega)
    rw [hw] at hit
    obtain ⟨u,t,v,rfl,f,g⟩ := peel a b dest hb w hit
    rw [← hw'] at g
    have left := ih (fun i hi => links i (by omega)) t _ (pref t v valid) g
    have right := localBound u t v x valid f
    rw [List.length_append]
    omega

theorem noSwitch {j r t i d p K len : Nat}
    (cut : j < r) (floor : r+i+1 ≤ d+t) (sizes : p+K < 8*(i+1-d))
    (nested : 8*(t-1) ≤ len) (price : len ≤ 8*j+p+K) : False := by
  omega

theorem budget (n : Nat) (hn : 11 ≤ n) : 16*n*n + 9*n < 8 * 2^n := by
  have shifted : ∀ k : Nat, 16*(11+k)*(11+k) + 9*(11+k) < 8 * 2^(11+k) := by
   intro k
   induction k with
   | zero => decide
   | succ k ih =>
    rw [Nat.add_succ, Nat.pow_succ]
    rw [Nat.succ_eq_add_one (11+k)]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at *
    omega
  simpa only [Nat.add_sub_of_le hn] using shifted (n-11)

theorem fits {p K i d n N : Nat} (hn : 11 ≤ n) (hp : p ≤ n)
    (hs : N ≤ n) (hk : K ≤ 16*N*p) (hh : d ≤ p) (hi : 2^n ≤ i+1) :
    p + K < 8 * (i+1-d) := by
  have b := budget n hn
  have m := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hs) hp
  omega

-- A particular occurrence supports both choices at each previous opening.
-- true is A, false is R.
def block (d : Bool) : List Bool :=
  [true, false, false, d, false, false, true, true]

def demand (choices : List Bool) := choices.flatMap block

theorem size (choices : List Bool) : (demand choices).length = 8*choices.length := by
  induction choices with
  | nil => rfl
  | cons c cs ih =>
    change (block c ++ demand cs).length = 8*(cs.length+1)
    rw [List.length_append, ih]
    have h : (block c).length = 8 := rfl
    omega

theorem branch (old : Nat → W X) (c : X) (zero : Path (old 0) [] c)
    (choices : List Bool)
    (steps : ∀ k, k < choices.length → ∀ s d, Path (old k) s c → Path (old (k+1)) (block d ++ s) c) : Path (old choices.length) (demand choices) c := by
  induction choices with
  | nil => exact zero
  | cons d cs ih =>
    simp only [List.length_cons] at steps
    exact steps cs.length (by omega) _ d (ih (fun k hk => steps k (by omega)))

theorem exclude (a b : U → W X) (dest : U → X) (hb : ∀ u, Path (b u) [] (dest u))
    (allowed : List Bool → Prop)
    (pref : ∀ t v, allowed (t ++ v) → allowed t)
    (pot : X → List Bool → Nat) (K p : Nat) (bound : ∀ x s, pot x s ≤ K)
    (localBound : ∀ u t v x, allowed (t ++ v) → Path (a u) v x →
      v.length + pot x (t ++ v) ≤ 8 + pot (dest u) t)
    (history : Nat → W X)
    (start : ∀ s x, Path (history 0) s x → s.length ≤ p)
    (j r t i d N n : Nat)
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (old : Nat → W X) (c : X) (zero : Path (old 0) [] c)
    (steps : ∀ k, k < t-1 → ∀ s z, Path (old k) s c → Path (old (k+1)) (block z ++ s) c)
    (endpt : old (t-1) = history j) (choices : List Bool)
    (length : choices.length = t-1) (valid : allowed (demand choices))
    (cut : j < r) (floor : r+i+1 ≤ d+t)
    (hn : 11 ≤ n) (hp : p ≤ n) (hs : N ≤ n)
    (hk : K ≤ 16*N*p) (hh : d ≤ p) (hi : 2^n ≤ i+1) : False := by
  have observed := branch old c zero choices (fun k hk => steps k (by omega))
  rw [length,endpt] at observed
  have upper := charge a b dest hb allowed pref pot K p bound localBound history start j links _ c valid observed
  have h := size choices
  rw [length] at h
  exact noSwitch (len := (demand choices).length) cut floor (fits hn hp hs hk hh hi) (by omega) (by omega)

#print axioms size
#print axioms branch
#print axioms exclude
#print axioms budget
#print axioms fits
#print axioms peel
#print axioms charge
#print axioms noSwitch
end Phase

```
