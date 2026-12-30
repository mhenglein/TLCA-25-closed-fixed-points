# Asym.lean

Historical Lean input for hourly/20261227-0017/joint. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Joint
open Phase
variable {X U : Type}
-- Demand is indexed by how many bracket edges are still required INSIDE
-- the chosen edge. The sequence, read backwards, is A A R R * R R A.
def asks (n : Nat) (d : Bool) : Prop :=
  n%8 = 4 ∨ d = decide (n%8 = 0 ∨ n%8 = 1 ∨ n%8 = 7)

def Need : Nat → W X → Prop
 | 0, _ => True
 | n+1, w => ∀ d, asks n d → ∃ y, Entry d y w ∧ Need n y

def Pays (a b : W X) := ∀ (n : Nat) (d : Bool), asks n d →
  ∀ v, Entry d v a → Need (n+8) v → ∃ z, Entry d z b ∧ Need n z

theorem frequency (k : Nat) (d : Bool) : asks (k+8) d ↔ asks k d := by
  simp [asks]

theorem subPay (a b : U → W X) (pays : ∀ u, Pays (a u) (b u))
    (n : Nat) (w : W U) (t : Need (n+8) (sub a w)) : Need n (sub b w) := by
  induction n generalizing w with
  | zero => simp [Need]
  | succ k ih =>
    rw [show k+1+8 = k+8+1 by omega,Need] at t
    rw [Need]
    intro d hd
    obtain ⟨y,e,f⟩ := t d ((frequency k d).mpr hd)
    clear t
    induction w with
    | leaf u => exact pays u k d hd y e f
    | cat l r il ir =>
      simp only [sub] at e ⊢
      cases e with
      | left h =>
        obtain ⟨z,g,bz⟩ := il h
        exact ⟨z,.left g,bz⟩
      | right h =>
        obtain ⟨z,g,bz⟩ := ir h
        exact ⟨z,.right g,bz⟩
    | box d w _ =>
      simp only [sub] at e ⊢
      cases e
      exact ⟨_,.here,ih w f⟩

theorem cost {n p : Nat} {w : W X} (e : Need n w) (f : Hist p w) : n ≤ p := by
  induction n generalizing w p with
  | zero => omega
  | succ n ih =>
    rw [Need] at e
    obtain ⟨_,g,h⟩ := e _ (Or.inr rfl)
    obtain ⟨q,hq,c⟩ := entryDepth g f
    have := ih h c
    omega

theorem paymentChain (a b : U → W X) (pays : ∀ u, Pays (a u) (b u))
    (history : Nat → W X) {p : Nat} (start : Hist p (history 0))
    (j : Nat) (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (n : Nat) (t : Need n (history j)) : n ≤ p+8*j := by
  induction j generalizing n with
  | zero => simpa using cost t start
  | succ j ih =>
    by_cases h : n < 8
    · omega
    obtain ⟨w,hw,hw'⟩ := links j (by omega)
    rw [hw, show n = n-8+8 by omega] at t
    have g := subPay a b pays (n-8) w t
    rw [← hw'] at g
    have := ih (fun k hk => links k (by omega)) _ g
    omega

theorem addEdge {n : Nat} {d : Bool} {v w : W X} (e : Entry d v w)
    (only : ∀ z, asks n z → z = d) (h : Need n v) : Need (n+1) w := by
  rw [Need]
  intro z hz
  obtain rfl := only z hz
  exact ⟨v,e,h⟩

theorem newNeed {n : Nat} {x y : W X} (m : Supply x y)
    (h : Need (8*n) x) : Need (8*(n+1)) y := by
  have b := addEdge m.xHead (n:=8*n) (by simp [asks]) h
  have i := addEdge m.mHead (n:=8*n+1) (by simp [asks, Nat.add_mod]) b
  have l := addEdge m.iOut (n:=8*n+2) (by simp [asks, Nat.add_mod]) i
  have d := addEdge m.lOut (n:=8*n+3) (by simp [asks, Nat.add_mod]) l
  have j : Need (8*n+5) m.dj := by
    rw [Need]
    intro c _
    cases c with
    | false => exact ⟨_,m.dOut,d⟩
    | true => exact ⟨_,m.dUse,d⟩
  have r := addEdge m.jOut (n:=8*n+5) (by simp [asks, Nat.add_mod]) j
  have s := addEdge m.rOut (n:=8*n+6) (by simp [asks, Nat.add_mod]) r
  rw [Nat.mul_succ]
  exact addEdge m.sUse (n:=8*n+7) (by simp [asks, Nat.add_mod]) s

#print axioms newNeed
#print axioms subPay
#print axioms paymentChain
end Joint

namespace Joint
open Phase
variable {X U : Type}
def Deficit (a b : W X) (n : Nat) (d : Bool) :=
  asks n d ∧ (∃ v, Entry d v a ∧ Need (n+8) v) ∧ ¬ ∃ z, Entry d z b ∧ Need n z

theorem overrun {v w : W X} {p n : Nat} {d : Bool}
    (h : Deficit v w n d) (hv : Hist p v) : n+9 ≤ p := by
  obtain ⟨_,⟨y,e,f⟩,_⟩ := h
  obtain ⟨q,hq,g⟩ := entryDepth e hv
  have := cost f g
  omega

theorem violation (a b : U → W X) (history old : Nat → W X)
    {j r t p i d : Nat} (start : Hist p (history 0))
    (labeled : ∀ u, Hist p (a u))
    (links : ∀ k, k < j → ∃ w, history (k+1) = sub a w ∧ history k = sub b w)
    (steps : ∀ k, k < t-1 → Supply (old k) (old (k+1)))
    (endpoint : old (t-1) = history j) (cut : j < r) (floor : r+i+1 ≤ d+t)
    (delay : p < 8*(i+1-d)) : ∃ u n z, n+9 ≤ p ∧ Deficit (a u) (b u) n z := by
  apply Classical.byContradiction
  intro neg
  have pays : ∀ u, Pays (a u) (b u) := by
    intro u n z hz v ev f
    apply Classical.byContradiction
    intro none
    have e : Deficit (a u) (b u) n z := ⟨hz,⟨v,ev,f⟩,none⟩
    exact neg ⟨u,n,z,overrun e (labeled u),e⟩
  have claim : ∀ k, k ≤ t-1 → Need (8*k) (old k) := by
    intro k
    induction k with
    | zero => intro _; simp [Need]
    | succ k ih => intro h; exact newNeed (steps k h) (ih (by omega))
  have g := claim (t-1) (by omega)
  rw [endpoint] at g
  have := paymentChain a b pays history start j links _ g
  omega

theorem nine {v w : W X} {n : Nat} {d : Bool} (k : n+9 ≤ 9) (e : Deficit v w n d) :
    (∃ y, Entry true y v ∧ Need 8 y) ∧ ¬ ∃ z, Entry true z w := by
  have : n = 0 := by omega
  subst n
  obtain ⟨q,h,f⟩ := e
  have : d = true := by simpa [asks] using q
  subst d
  exact ⟨h,fun ⟨z,g⟩ => f ⟨z,g,by simp [Need]⟩⟩

#print axioms violation
#print axioms nine
end Joint

```
