# Renew.lean

Historical Lean input for coordinator/reader. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Recurrence

/- Question: does the prefix redex really regenerate a whole new
   protected call with the original closed last argument, even after
   the old one was changed? Also compare the observable prefixes. -/
namespace LookTest
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
variable {A B : Type} {k a n : Nat} {s t x y z u v g q r : T A}
local infixl:70 " ◃ " => T.app

def I : T A := lam (var none)
def push (t : T A) : Nat → T A
  | 0 => t
  | k+1 => push t k ◃ I
def wait (t : T A) : Nat → T A
  | 0 => t
  | k+1 => const (wait t k)

theorem subI (f : A → T B) : sub f I = I := rfl
theorem subPush (f : A → T B) (t : T A) (k : Nat) :
    sub f (push t k) = push (sub f t) k := by
  induction k <;> simp_all only [push,sub,subI]
theorem subWait (f : A → T B) (t : T A) (k : Nat) :
    sub f (wait t k) = wait (sub f t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wait,wait,← ih]
    simp only [const,sub,subRen,renSub]
    rfl
theorem fire {b : T (Option A)} : Red (lam b ◃ t) (sub (plug t) b) :=
  .step (.root (.refl _) (.refl _)) .refl
theorem erase : Red (const s ◃ t) s := by
  have h := fire (b:=ren some s) (t:=t)
  rw [cancel] at h
  exact h
theorem pushRed (h : Red s t) (k : Nat) : Red (push s k) (push t k) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih.app .refl

theorem drop (s : T A) (k : Nat) : Red (push (wait s k) k) s := by
  induction k generalizing s with
  | zero => exact .refl
  | succ k ih =>
    have e : wait s (k+1) = wait (const s) k := by
      clear ih
      induction k with
      | zero => rfl
      | succ k h => exact congrArg const h
    rw [push,e]
    exact ((ih _).app .refl).trans erase

def D (k : Nat) : T A :=
  wait (lam (wait (var none ◃ I) 4)) (k+2)
def cmd (k : Nat) (s d : T A) :=
  push (push (d ◃ I) (k+1) ◃ s) 4
def C (k : Nat) (s : T A) : T A :=
  lam (wait (cmd k (ren some s) (var none)) (k+4))
def W (k : Nat) (c x : T A) := push (x ◃ c) (k+1)
def K (k : Nat) (d q a x : T A) :=
  push (x ◃ d) (k+1) ◃ q ◃ a
def inner (k : Nat) (d c q t x : T A) :=
  K k d q t x ◃ (push (x ◃ x) k ◃ W k c x)
def raw (k : Nat) (d c q t : T A) :=
  lam (wait (inner k (ren some d) (ren some c) (ren some q)
    (ren some t) (var none)) (k+1))

def P (k : Nat) (q s t : T A) := raw k (D k) (C k s) q t
def R (k : Nat) (q s t b u : T A) :=
  push (P k q s t ◃ P k q s b) k ◃ u
def J (k : Nat) : T A := push I k
def tail (k : Nat) : Nat → T A
  | 0 => I
  | i+1 => J k ◃ tail k i
def U (k : Nat) (q s t : T A) :=
  R k q s t t (tail k k)
def cloak (k : Nat) (g : T A) := push (wait g k) k

theorem Dstep (k : Nat) {m n o p v w : T A} :
    Red (push (D k ◃ m) (k+1) ◃ n ◃ o ◃ p ◃ v ◃ w) (n ◃ I) := by
  unfold D
  have a : ∀ t : T A, Red (wait t (k+2) ◃ m) (wait t (k+1)) :=
    fun _ => erase
  apply Red.trans ((((((pushRed (a _) _).trans (drop _ _)).app .refl).app .refl).app .refl).app .refl |>.app .refl)
  apply Red.trans ((((fire.app .refl).app .refl).app .refl).app .refl)
  rw [subWait,sub,sub,subI,plug]
  exact Red.trans (((erase.app .refl).app .refl).app .refl)
    (Red.trans ((erase.app .refl).app .refl) (Red.trans (erase.app .refl) erase))

theorem waitAdd (t : T A) (k : Nat) :
    wait t (k+4) = wait (wait t 3) (k+1) := by
  induction k with
  | zero => rfl
  | succ i ih => exact congrArg const ih

theorem Cstep (k : Nat) {m n o : T A} :
    Red (push (C k s ◃ D k) (k+1) ◃ m ◃ n ◃ o) (s ◃ I) := by
  unfold C
  apply Red.trans (((pushRed fire _).app .refl).app .refl |>.app .refl)
  simp only [subWait,cmd,subPush,sub,cancel,plug,subI]
  let t := push (push (D (A:=A) k ◃ I) (k+1) ◃ s) 4
  have e := waitAdd t k
  change Red (push (wait t (k+4)) (k+1) ◃ _ ◃ _ ◃ _) _
  rw [e]
  apply Red.trans ((((drop _ _).app .refl).app .refl).app .refl)
  apply Red.trans ((erase.app .refl).app .refl)
  apply Red.trans (erase.app .refl)
  apply Red.trans erase
  exact Dstep k

theorem rawStep (k : Nat) {d c : T A} :
    Red (raw k d c q t ◃ x) (wait (inner k d c q t x) (k+1)) := by
  unfold raw
  apply Red.trans fire
  simp only [subWait,inner,K,W,subPush,sub,cancel,plug]
  exact .refl

theorem ready (k : Nat) :
    Red (push (P k q s t ◃ x) (k+1)) (inner k (D k) (C k s) q t x) :=
  (pushRed (rawStep k) _).trans (drop _ _)

theorem recover (k : Nat) :
    Red (K k (D k) q u (P k q s t)) (q ◃ I) := by
  unfold K
  exact (((ready k).app .refl).app .refl).trans (Dstep k)
theorem renew (k : Nat) :
    Red (W k (C k s) (P k q s t)) (s ◃ I) := by
  unfold W
  exact (ready k).trans (Cstep k)

theorem firstCall (k : Nat) :
    Red (R k q s u t v)
      (wait (inner k (D k) (C k s) q u (P k q s t)) (k+1)
        |> fun m => push m k ◃ v) :=
  (pushRed (rawStep k) _).app .refl

theorem rotate (k : Nat) (e : Red (q ◃ I) (cloak k g)) (f : Red (s ◃ I) (tail k k)) :
    Red (R k q s u t v) (cloak k g ◃ U k q s t) := by
  apply Red.trans (firstCall _)
  let a := inner k (D k) (C k s) q u (P k q s t)
  have w : wait a (k+1) = wait (const a) k := by
    suffices ∀ (i : Nat) (b : T A), wait b (i+1) = wait (const b) i from this k a
    intro i b;induction i with
    | zero => rfl
    | succ _ ih => exact congrArg const ih
  change Red (push (wait a (k+1)) k ◃ v) _
  rw [w]
  apply Red.trans ((drop _ _).app .refl)
  apply Red.trans erase
  exact ((recover k).trans e).app (.app .refl ((renew k).trans f))

theorem fixed {q s t g : Closed} (k : Nat) (e : Red (q ◃ I) (cloak k g))
    (f : Red (s ◃ I) (tail k k)) : Fixed g (U k q s t) :=
  churchRosser.mpr ⟨_,.refl,(rotate k e f).trans ((drop _ _).app .refl)⟩

/-- Prefix comparison down to, but excluding, depth i. -/
def See {A : Type} : Nat → T A → T A → Prop
  | 0, _, _ => True
  | _+1, var u, var v => u = v
  | i+1, lam u, lam v => See i u v
  | i+1, app u x, app v y => See i u v ∧ See i x y
  | _, _, _ => False

theorem agree {A : Type} (x : T A) (i : Nat) : See i x x := by
  induction i generalizing A with
  | zero => trivial
  | succ i ih =>
    cases x with
    | var => exact rfl
    | lam => exact ih _
    | app => exact ⟨ih _,ih _⟩

theorem seePush (x y : T A) (k i : Nat) (e : i ≤ k) :
    See i (push x k) (push y k) := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i;trivial
  | succ k ih =>
    cases i with
    | zero => trivial
    | succ i => exact ⟨ih i (by omega),agree _ _⟩

theorem seeTail (k i j m : Nat) (e : i ≤ j) (f : i ≤ m) :
    See i (tail (A:=A) k j) (tail k m) := by
  induction i generalizing j m with
  | zero => trivial
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases m with
      | zero => omega
      | succ m => exact ⟨agree _ _,ih j m (by omega) (by omega)⟩

def stack (f t : T A) : Nat → T A
  | 0 => t
  | m+1 => f ◃ stack f t m

theorem sameHead (k i j m : Nat) (e : i ≤ k) (f : i ≤ j) :
    See i (stack (cloak k g) (U k q s t) m) (tail k j) := by
  induction i generalizing j m with
  | zero => trivial
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases m with
      | zero =>
        exact ⟨seePush _ _ _ _ (by omega),seeTail k i k j (by omega) (by omega)⟩
      | succ m =>
        exact ⟨seePush _ _ _ _ (by omega),ih j m (by omega) (by omega)⟩

#print axioms firstCall
#print axioms rotate
#print axioms fixed
#print axioms sameHead

end LookTest


```
