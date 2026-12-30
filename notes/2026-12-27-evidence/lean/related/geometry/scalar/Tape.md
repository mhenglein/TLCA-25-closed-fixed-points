# Tape.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import Std
/- §26.2. The address itself may occur at only one root index.
   A coordinate is either read as a constant or returns the input.
   Check simultaneous comparisons, including a period at any input. -/
namespace Geometry.Tape
set_option autoImplicit false
variable {B A : Type} {r : Nat → B → A → B} {x y u v : B}
  {a : A} {i j s t k l : Nat}

def Shift (r : Nat → B → A → B) (x y : B) (s k : Nat) :=
  ∀ i, k ≤ i → ∀ a, r i x a = r (i+s) y a

def Star (r : Nat → B → A → B) (i : Nat) (a : A) :=
  ∀ b, r i b a = b

def Simple (r : Nat → B → A → B) :=
  ∀ i a, Star r i a ∨ ∀ b c, r i b a = r i c a

def Late (r : Nat → B → A → B) :=
  ∀ k, ∃ i a, k ≤ i ∧ Star r i a

theorem transfer (h : Simple r) (d : r i x a = y) : r i y a = y := by
  rcases h i a with f | f
  · exact f y
  · exact (f y x).trans d

theorem ahead (h : Simple r) (e : Shift r x y s k)
    (lo : k ≤ i) (f : Star r i a) :
    ∀ n, 0 < n → r (i+s*n) y a = x := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    rw [Nat.mul_succ,← Nat.add_assoc,← e _ (by omega)]
    cases n with
    | zero => simpa using f x
    | succ n => exact transfer h (ih (by omega))

theorem behind (h : Simple r) (e : Shift r x y s k)
    (lo : k ≤ i) (f : Star r (i+s*t) a) (pos : 0 < t) :
    r i x a = y := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [e _ lo]
    rw [Nat.mul_succ,Nat.add_comm (s*t),← Nat.add_assoc] at f
    cases t with
    | zero => simpa using f y
    | succ t => exact transfer h (ih (i := i+s) (by omega) f (by omega))

theorem constantAhead (h : Simple r) (e : Shift r x y s k)
    (lo : k ≤ i) (f : Star r i a) (pos : 0 < t) (ne : x ≠ y) :
    ∀ b, r (i+s*t) b a = x := by
  have d := ahead h e lo f t pos
  rcases h (i+s*t) a with g | g
  · exact (ne (d.symm.trans (g y))).elim
  · exact fun b => (g b y).trans d

theorem constantBehind (h : Simple r) (e : Shift r x y s k)
    (lo : k ≤ i) (f : Star r (i+s*t) a) (pos : 0 < t) (ne : x ≠ y) :
    ∀ b, r i b a = y := by
  have d := behind h e lo f pos
  rcases h i a with g | g
  · exact (ne ((g x).symm.trans d)).elim
  · exact fun b => (g b x).trans d

theorem only (h : Simple r) (late : Late r)
    (p : Shift r x y s k) (q : Shift r u v t l)
    (spos : 0 < s) (tpos : 0 < t) (ne : x ≠ y) : u = x ∧ v = y := by
  obtain ⟨i,a,lo,f⟩ := late (k+l+s*t)
  have fwd := ahead h q (i := i) (by omega) f s spos
  rw [Nat.mul_comm t s] at fwd
  have fwd' := constantAhead h p (i := i) (by omega) f tpos ne v
  let b := i-s*t
  have g : Star r (b+s*t) a := by
    have d : b+s*t = i := by dsimp [b]; omega
    exact d.symm ▸ f
  have rev := behind h q (i := b) (t := s) (by dsimp [b]; omega)
    (by rw [Nat.mul_comm t s]; exact g) spos
  have rev' := constantBehind h p (i := b) (by dsimp [b]; omega) g tpos ne u
  exact ⟨fwd.symm.trans fwd', rev.symm.trans rev'⟩

theorem noCollision (h : Simple r) (late : Late r)
    (p : Shift r x y s k) (q : Shift r u u t l) (tpos : 0 < t) : x = y := by
  by_cases eq : s = 0
  · subst s
    obtain ⟨i,a,lo,f⟩ := late k
    exact ((f x).symm.trans (p _ lo a)).trans (f y)
  apply Classical.byContradiction
  intro ne
  obtain ⟨u1,u2⟩ := only h late p q (by omega) tpos ne
  exact ne (u1.symm.trans u2)

theorem oneShift (h : Simple r) (late : Late r)
    (p : Shift r x y s k) (q : Shift r x y t l) (ne : x ≠ y) :
    s = t := by
  have bad : ∀ {m n h1 h2}, Shift r x y n h1 → Shift r x y m h2 → n < m → False := by
    intro m n h1 h2 d e mn
    have loop : Shift r y y (m-n) (h1+h2+n) := by
      intro i lo a
      have u := (d (i-n) (by omega) a).symm.trans (e (i-n) (by omega) a)
      rw [show i-n+n = i from by omega, show i-n+m = i+(m-n) from by omega] at u
      exact u
    exact ne (noCollision h late d loop (by omega))
  exact Nat.le_antisymm (Nat.le_of_not_gt (bad q p)) (Nat.le_of_not_gt (bad p q))

#print axioms only
#print axioms noCollision
#print axioms oneShift
end Geometry.Tape

```
