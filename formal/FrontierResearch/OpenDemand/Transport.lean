import FrontierResearch.OpenDemand.Reserve
import FrontierResearch.DemandedSeeds.Growth

/-! One list of source events. Ordinary events share a test. Marked events
can satisfy the test only on the selected history. -/
namespace FrontierResearch.OpenDemand.Transport
open Reserve DemandedSeeds DemandedSeeds.Balance
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

inductive Source where
  | ordinary (P : Test)
  | special (P : Test)

def eval (first : Bool) : Source → Test
  | .ordinary P => P
  | .special P => if first then P else fun _ _ => False

noncomputable def value (n : Nat) : Source → Event
  | .ordinary P => if score n P = 0 then .other else .hit (score n P)
  | .special P => .mark (score n P)

theorem measured (n : Nat) (s : Bool) (e : Source) :
    date s (value n e) = score n (eval s e) := by
  cases e with
  | ordinary P =>
    by_cases h : score n P = 0
    · simp [value, date, eval, h]
    simp [value, date, eval, h]
  | special P =>
    cases s with
    | true => rfl
    | false =>
      have h : Deleted 0 (fun _ _ => False) := fun _ _ e => e.elim
      exact (Nat.eq_zero_of_le_zero (deleted h n)).symm

inductive Replay (s : Bool) (c : Nat) : List Source → List Test → Prop where
  | done : Replay s c [] []
  | drop {e l r} : Deleted c (eval s e) → Replay s c l r → Replay s c (e::l) r
  | keep {e l r Q} : Kept c (eval s e) Q → Replay s c l r → Replay s c (e::l) (Q::r)

variable {l : List Source} {r z : List Test} {c : Nat}

noncomputable def price (n c : Nat) (Q : Test) := score n Q - c

theorem project (a : Replay s c l r) (n : Nat) :
    Projects s (2*c) (l.map (value n)) (r.map (price n c)) := by
  induction a with
  | done => exact .nil
  | drop e _ ih =>
    apply Projects.drop _ ih
    rw [measured]
    have := deleted e n
    omega
  | keep e _ ih =>
    apply Projects.keep _ _ ih
    · rw [measured]; exact (prices e n).1
    · rw [measured]; exact (prices e n).2

/-- Any property of ordinary events with a proof of cost strictly below
    the ceiling follows at every hit counted in the old lists. -/
theorem witness {e : Source} {d : Nat} (h : value n e = .hit d) :
    ∃ P p q, e = .ordinary P ∧ P p q ∧ p < n ∧ p < q := by
  cases e with
  | special P => cases h
  | ordinary P =>
    by_cases m : score n P = 0
    · simp only [value, m, ↓reduceIte] at h; cases h
    obtain ⟨p,q,k,a,b⟩ := positive (Nat.pos_of_ne_zero m)
    exact ⟨P,p,q,rfl,k,a,b⟩

inductive Seen : List Source → Nat → Prop where
  | zero : Seen [] 0
  | next {l k P} : Seen l k → P 0 (k+1) → Seen (l ++ [.special P]) (k+1)
  | skip {l k e} : Seen l k → Seen (l ++ [e]) k

theorem reached (a : Seen l k) (h : k ≤ n) :
    Growth.Reached (l.map (value n)) k := by
  induction a with
  | zero => exact .zero
  | next a u ih =>
    rw [List.map_append]
    exact .next (ih (by omega)) (initial u h)
  | skip a ih =>
    rw [List.map_append]
    exact .skip (ih h)

theorem quadratic (a : Seen l n) (f : Replay true c l r) (g : Replay false c l (r ++ z)) :
    (n-2*c)*(n-2*c+1) ≤ 2 * (2*c * hits (l.map (value n))) := by
  have u := project g n
  rw [List.map_append] at u
  exact Growth.quadratic (reached a (Nat.le_refl n)) (project f n) u

end FrontierResearch.OpenDemand.Transport
