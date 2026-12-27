# erasure / Test.lean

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

namespace InverseTest
universe u v
variable {M : Type u} {X : Type v}

structure Laws (p : M → M → M) (e z : M) : Prop where
  assoc : ∀ a b c, p (p a b) c = p a (p b c)
  el : ∀ a, p e a = a
  er : ∀ a, p a e = a
  zl : ∀ a, p z a = z
  zr : ∀ a, p a z = z
  idem : ∀ a, p a a = a → a = e ∨ a = z
  diff : e ≠ z

def Answers (p : M → M → M) (H : M → X) (W : X → M) (x : X) (y : M) :=
  x = H (p (W x) y) ∧ y = p (p y (W x)) y

variable {p : M → M → M} {e z : M} (h : Laws p e z)
  {H : M → X} {W : X → M} {x : X} {y v : M}

include h

theorem sides {a b : M} (eq : b = p (p b a) b) :
    (p a b = z ∧ b = z) ∨ (p a b = e ∧ p b a = e) := by
  have ab : p (p a b) (p a b) = p a b := by
    rw [h.assoc, ← h.assoc b, ← eq]
  have ba : p (p b a) (p b a) = p b a := by
    rw [← h.assoc, ← eq]
  rcases h.idem _ ab with u|u
  · rcases h.idem _ ba with v|v
    · exact .inr ⟨u,v⟩
    · rw [v,h.zl] at eq
      rw [eq,h.zr] at u
      exact False.elim (h.diff u.symm)
  · rw [h.assoc,u,h.zr] at eq
    exact .inl ⟨u,eq⟩

theorem allAnswers (hi : p (W (H e)) v = e) (lo : p v (W (H e)) = e) :
    Answers p H W x y ↔ (x = H z ∧ y = z) ∨ (x = H e ∧ y = v) := by
  constructor
  · rintro ⟨hx,hy⟩
    rcases sides h hy with ⟨r,d⟩ | ⟨r,_⟩
    · rw [r] at hx
      exact .inl ⟨hx,d⟩
    · rw [r] at hx
      rw [hx] at r
      refine .inr ⟨hx, ?_⟩
      calc
        y = p e y := (h.el y).symm
        _ = p (p v (W (H e))) y := by rw [lo]
        _ = v := by rw [h.assoc, r, h.er]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp only [Answers,h.zr,h.zl,and_self]
    · simp only [Answers,hi,lo,h.el,and_self]

theorem different (hi : p (W (H e)) v = e) : v ≠ z := by
  intro t
  rw [t,h.zr] at hi
  exact h.diff hi.symm

/-- Abstract use of the omission alternative. The lambda theorem
    itself is a stated premise, not part of this verification. -/
theorem survives (hi : p (W (H e)) v = e) (lo : p v (W (H e)) = e)
    (test : X → Prop) (a : X) (u : M) (seen : ¬test (H e))
    (omission : test (H (p (W a) u)) →
      (∀ r s, Answers p H W r s → test r) ∨
      ∃ f : Nat → X × M, (∀ i, Answers p H W (f i).1 (f i).2) ∧
        ∀ i j, f i = f j → i = j) :
    ¬ test (H (p (W a) u)) := by
  intro bad
  rcases omission bad with t|⟨f,sol,inj⟩
  · exact seen (t _ v ((allAnswers h hi lo).mpr (.inr ⟨rfl,rfl⟩)))
  · have d (i : Nat) : f i = (H z,z) ∨ f i = (H e,v) := by
      rcases (allAnswers h hi lo).mp (sol i) with ⟨r,s⟩|⟨r,s⟩
      · exact .inl (Prod.ext r s)
      · exact .inr (Prod.ext r s)
    have n : f 0 ≠ f 1 := fun k => by have := inj 0 1 k; contradiction
    have m : f 0 ≠ f 2 := fun k => by have := inj 0 2 k; contradiction
    have k : f 1 ≠ f 2 := fun q => by have := inj 1 2 q; contradiction
    rcases d 0 with a0|a0 <;> rcases d 1 with a1|a1 <;> rcases d 2 with a2|a2 <;>
      first | exact n (a0.trans a1.symm) | exact m (a0.trans a2.symm) | exact k (a1.trans a2.symm)

end InverseTest

```
