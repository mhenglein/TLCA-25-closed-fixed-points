# erasure-restoration / Scope.lean

[Historical input and replay instructions](../../README.md#replay). Extract with the original name. Some inputs are fragments or failed attempts.

```lean
import FrontierResearch.OpenLabels.Fill
import FrontierResearch.Relevant
/- Restoration through reductions. Use one outside variable b
   and any number of independent closed zero parameters. -/
namespace FrontierResearch.OneState
open T Relevant Bohm OpenLabels.Wait OpenLabels.Fill
variable {A B : Type} {s : A → Option Closed} {m n : T A}

theorem seen (h : Fills s m n) (b : A) (e : s b = none) (w : Uses b m) :
    Uses b n := by
  induction h with
  | v => exact w
  | atZero a _ _ =>
    change _ = _ at w
    subst w
    rw [e] at a
    contradiction
  | ap _ _ ih jh => exact Or.imp (ih b e) (jh b e) w
  | abs _ ih => exact ih (some b) e w

def Loses (b : A) (x : T A) : Prop := ∃ u, Red x u ∧ ¬Uses b u

theorem restore (h : Fills s m n) (b : A) (e : s b = none) (r : Loses b n) :
    Loses b m := by
  obtain ⟨_,u,f⟩ := r
  obtain ⟨_,v,g⟩ := pull h u
  exact ⟨_,v,fun w => f (seen g b e w)⟩

theorem fields {f : A → T A} (ok : ∀ a, Fills s (var a) (f a)) (x : T A) :
    Fills s x (sub f x) := by
  induction x with
  | var => exact ok _
  | app _ _ ih jh => exact .ap (ih ok) (jh ok)
  | lam _ ih =>
    apply Fills.abs
    apply ih
    intro a
    cases a with
    | none => exact .v rfl
    | some a => exact OpenLabels.Fill.rename (ok a) some (fun _ => rfl)

def insert (Z : A → Closed) : Option A → T (Option A)
  | none => var none
  | some i => closedIn (Z i)

theorem oneState (x : T (Option A)) (Z : A → Closed) (hz : ∀ i, Zero (Z i))
    (h : Loses none (sub (insert Z) x)) : Loses none x := by
  let s : Option A → Option Closed := Option.map Z
  apply restore (s := s) _ none rfl h
  apply fields
  intro a
  cases a with
  | none => exact .v rfl
  | some i => exact .atZero rfl (hz i) .refl

end FrontierResearch.OneState

namespace SemigroupProof
universe u
variable {A : Type u} (p : A → A → A)
def shell (x y : A) (d : List A) : A :=
  match d with
  | [] => p x (p x (p x y))
  | a :: l => p a (p (shell x y l) y)

variable {p} (assoc : ∀ a b c, p (p a b) c = p a (p b c))
include assoc

theorem short {x y : A} (r : p (p x y) y = y) :
    p x (p (p x (p x (p x y))) y) = p x (p x (p x y)) := by
  simp only [assoc] at r ⊢
  rw [r]

theorem many (x y : A) (r : p (p x y) y = y) (d : List A)
    (e : ∀ z ∈ d, z = x) : shell p x y d = p x (p x (p x y)) := by
  induction d with
  | nil => rfl
  | cons a l ih =>
    rw [shell, e a (by simp), ih (fun z hz => e z (by simp [hz]))]
    exact short assoc r

theorem diagonal {x y : A} (d : List A) (e : ∀ z ∈ d, z = x)
    (u : shell p x y d = x) (v : p (p (shell p x y d) y) y = y) :
    x = y ∧ p x x = x := by
  rw [u] at v
  rw [many assoc x y v d e] at u
  have t := congrArg (fun q => p q y) u
  simp only [assoc] at t v
  rw [v] at t
  rw [t, t] at u
  rw [← assoc, u, u] at v
  exact ⟨v, by rw [←v] at u; exact u⟩

omit assoc in
theorem realize {x : A} (d : List A) (e : ∀ z ∈ d, z = x)
    (xx : p x x = x) : shell p x x d = x ∧ p (p (shell p x x d) x) x = x := by
  have s : shell p x x d = x := by
    induction d with
    | nil => simp only [shell, xx]
    | cons a l ih =>
      rw [shell, e a (by simp), ih (fun z hz => e z (by simp [hz])), xx, xx]
  rw [s, xx, xx]
  exact ⟨rfl,rfl⟩

def pre (p : A → A → A) : List A → A → A
  | [], t => t
  | a :: l, t => p a (pre p l t)

theorem tailEq (d : List A) (v w : A) : p (pre p d v) w = pre p d (p v w) := by
  induction d with
  | nil => rfl
  | cons a l ih => simp only [pre, assoc, ih]

theorem contiguous (x y : A) (d : List A) : ∃ t, shell p x y d = pre p d t := by
  induction d with
  | nil => exact ⟨_,rfl⟩
  | cons a l ih =>
    obtain ⟨t,h⟩ := ih
    rw [shell, h, tailEq assoc]
    exact ⟨p t y,rfl⟩

theorem collapse (J : A → Prop) (right : ∀ a b, J a → J (p a b))
    (x y : A) (d : List A) (v : A) (h : J (pre p d v)) :
    J (shell p x y (d ++ [v])) ∧ J (p (p (shell p x y (d ++ [v])) y) y) := by
  obtain ⟨t,e⟩ := contiguous assoc x y (d ++ [v])
  have k : pre p (d ++ [v]) t = pre p d (p v t) := by
    clear h e
    induction d with
    | nil => rfl
    | cons a l ih => simp only [List.cons_append, pre, ih]
  rw [e, k, ← tailEq assoc]
  have g := right _ t h
  exact ⟨g, right _ y (right _ y g)⟩

end SemigroupProof

#eval Lean.versionString
namespace FrontierResearch.OneState
open T Relevant Bohm OpenLabels.Wait OpenLabels.Fill
#print FrontierResearch.OpenLabels.Wait.Zero
#print Uses
#print Fills
#check @pull
#print insert
#print Loses
#check @seen
#check @restore
#check @oneState
#print axioms oneState
end FrontierResearch.OneState
namespace SemigroupProof
#check @diagonal
#check @realize
#check @contiguous
#check @collapse
#print axioms diagonal
#print axioms realize
#print axioms collapse

universe v
variable {S : Type v} {mul : S → S → S}
def pos (op : S → S → S) (x : S) : Nat → S
  | 0 => x
  | n+1 => op x (pos op x n)

variable (ha : ∀ a b c, mul (mul a b) c = mul a (mul b c))
include ha
theorem atRight (x : S) (d : Nat) :
    mul (pos mul x d) x = pos mul x (d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pos,ha,ih]
    rfl

theorem word (x y : S) (d : Nat) :
    shell mul x y (List.replicate d x) = mul (pos mul x (d+2)) (pos mul y d) := by
  induction d with
  | zero => simp only [List.replicate_zero,shell,pos,ha]
  | succ d ih =>
    rw [List.replicate_succ,shell,ih,ha _ _ y,atRight ha,← ha x]
    rfl

theorem exactPairs (x y : S) (d : Nat) :
    (mul (pos mul x (d+2)) (pos mul y d) = x ∧
     mul (pos mul x (d+2)) (pos mul y (d+2)) = y) ↔
    x = y ∧ mul x x = x := by
  have v : mul (mul (shell mul x y (List.replicate d x)) y) y =
      mul (pos mul x (d+2)) (pos mul y (d+2)) := by
    rw [word ha,ha (pos mul x (d+2)) (pos mul y d) y,atRight ha,ha _ _ y,atRight ha]
  have e : ∀ z ∈ List.replicate d x, z = x := by
    intro z h
    exact (List.mem_replicate.mp h).2
  rw [← v,← word ha]
  constructor
  · intro a
    exact diagonal ha _ e a.1 a.2
  · rintro ⟨rfl,h⟩
    exact realize _ e h
#check @exactPairs
#print axioms exactPairs
end SemigroupProof

```
