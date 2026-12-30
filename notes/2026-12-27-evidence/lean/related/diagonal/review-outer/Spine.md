# Spine.lean

Historical Lean input for related/diagonal/review-outer. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Directed.Delay
/- Arity before reaching a clean stage, and the budget for moving a mark
   to the whole root of an early endpoint. Both use the literal Par.
   The final selector is entirely unrestricted. -/
namespace OuterCheck
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.Directed.Budget FrontierResearch.Directed.Delay
set_option autoImplicit false
variable {A : Type}
local infixl:70 " @@ " => T.app

def IsZero (u : T A) := ∀ b, ¬ Red u (lam b)
def held : Nat → T A → Prop
  | 0,u => IsZero u
  | k+1, app l _ => held k l
  | _+1, _ => False

theorem zeroApp {u v : T A} (h : IsZero u) : IsZero (u @@ v) := by
  intro b r
  obtain ⟨_,d⟩ := count r
  obtain ⟨_,_,e,_⟩ := inertApp d (fun m => h _ m)
  cases e

theorem inert {u : T A} {k : Nat} (h : held k u) : IsZero u := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih =>
    cases u with
    | app a b => exact zeroApp (ih h)
    | _ => exact False.elim h

theorem keep {u w : T A} {k : Nat} (h : held k u) (r : Red u w) : held k w := by
  induction k generalizing u w with
  | zero =>
    change IsZero w
    exact fun _ d => inert h _ (r.trans d)
  | succ k ih =>
    cases u with
    | app a b =>
      have ha : held k a := h
      obtain ⟨_,d⟩ := count r
      obtain ⟨_,_,rfl,u,_⟩ := inertApp d (fun m => inert ha _ m)
      exact ih ha (erase u)
    | _ => exact False.elim h

inductive Extends (p : T A) : Nat → T A → Prop
  | start : Extends p 0 p
  | push {j : Nat} {u v : T A} : Extends p j u → Extends p (j+1) (u @@ v)

/-- No equality between a mark with k positive operands and a j-operand
    prefix over a head that can reach a clean stage, j<k. -/
theorem prefixImpossible {p clean w : T A} {j k : Nat}
    (stages : Red p clean) (condition : ¬held 1 clean)
    (e : Extends p j w) (lt : j<k) (z : held k w) : False := by
  induction e generalizing k with
  | start =>
    cases k with
    | zero => omega
    | succ k =>
      have u := keep z stages
      cases clean with
      | app a b => exact condition (inert (u : held k a))
      | _ => exact False.elim u
  | push _ ih =>
    cases k with
    | zero => omega
    | succ => exact ih (by omega) z

def top (j : Nat) (U N C D t : Closed) :=
  chain j (suspend j U) @@ N @@ C @@ D @@ t

/-- At most j rounds from this spine still cannot have a zero operator.
    In particular h=j is allowed. -/
theorem noWhole {U N C D t s J : Closed} {i j k : Nat}
    (a : normal U = true) (b : normal N = true) (c : normal C = true)
    (d : normal D = true) (e : normal t = true)
    (root : ¬IsZero (U @@ N @@ C @@ D @@ t))
    (h : Rounds i (top j U N C D t @@ s) J)
    (budget : i ≤ j) (z : held (k+1) J) : False := by
  induction i generalizing j s with
  | zero =>
    cases h
    apply root
    have r : Red (top j U N C D t) (U @@ N @@ C @@ D @@ t) :=
      ((((strip j U).app .refl).app .refl).app .refl).app .refl
    change held k (top j U N C D t) at z
    exact inert (keep z r)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have q : Tick (top (j+1) U N C D t) (top j U N C D t) :=
        (((((tick (suspendNormal j a)).spine j).arg b).arg c).arg d).arg e
      cases h with
      | more p r =>
        cases p with
        | app l _ =>
          rcases q.2 _ l with h|h
          · rw [h] at r
            exact ih r (by omega)
          · rw [h] at r
            exact ih r (by omega)

theorem advance {m v u : Closed} {h k : Nat}
    (steps : Rounds h m v) (zero : held k v) (later : Red m u) :
    ∃ r, Rounds h u r ∧ held k r := by
  obtain ⟨r,l,p⟩ := rectangle steps later
  exact ⟨r,l,keep zero p⟩
#print axioms prefixImpossible
#print axioms noWhole
#print axioms advance
end OuterCheck

```
