# Exact.lean

Historical Lean input for coordinator/numeric. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
/- Can Scott subtraction, multiplication and the half-price calculation
   be evaluated exactly, without traversing each successor in the probe?
   This checks isolated operations. No theorem about the two fixed points. -/
namespace ExactCost
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
local infixl:70 " ◇ " => T.app
abbrev lift {A : Type} (m : T A) := ren some m
def z : Closed := lam (lam (var (some none)))
def S : Closed := lam (lam (lam (var none ◇ var (some (some none)))))
def succ (m : Closed) : Closed := lam (lam (var none ◇ lift (lift m)))
def N : Nat → Closed
  | 0 => z
  | k+1 => succ (N k)
def PlusF : Closed :=
 lam (lam (lam (var (some none) ◇ var none ◇
   lam (lift (lift (lift (lift S))) ◇ (var (some (some (some none))) ◇ var none ◇ var (some none))))))
def plus := point PlusF
def Y : Closed := lam (point (var none))
theorem fire {A : Type} (m : T (Option A)) (n : T A) :
    Red (lam m ◇ n) (sub (plug n) m) := .step (.root (.refl _) (.refl _)) .refl
theorem Yp (f : Closed) : Red (Y ◇ f) (point f) := by
  apply Red.trans (fire _ _)
  exact .refl
theorem openP (f : Closed) : Red (point f) (f ◇ point f) := by
  apply Red.trans (fire _ _)
  simp only [sub, plug, cancel]
  exact .refl
theorem elim0 (a b : Closed) : Red (N 0 ◇ a ◇ b) a := by
  refine Red.trans (Red.app (fire _ _) .refl) ((fire _ _).trans ?_)
  simp only [sub, up, plug, cancel]
  exact .refl
theorem bump {A B : Type} (s : A → T B) (t : T A) :
    sub (up s) (ren some t) = ren some (sub s t) := by
  rw [subRen, renSub]
  rfl
theorem elimS (i : Nat) (a b : Closed) : Red (N (i+1) ◇ a ◇ b) (b ◇ N i) := by
  simp only [N, succ,lift]
  refine Red.trans (Red.app (fire _ _) .refl) ((fire _ _).trans ?_)
  simp only [sub, up, plug, cancel, bump]
  exact .refl
theorem sN (i : Nat) : Red (S ◇ N i) (N (i+1)) := by
  refine (fire _ _).trans ?_
  exact .refl
theorem pstep (a b : Closed) :
    Red (plus ◇ a ◇ b) (a ◇ b ◇ lam (lift S ◇ (lift plus ◇ var none ◇ lift b))) := by
  apply Red.trans (((openP PlusF).app .refl).app .refl)
  apply Red.trans (((fire _ _).app .refl).app .refl)
  simp only [PlusF, sub, up, plug, lift, cancel, bump]
  apply Red.trans ((fire _ _).app .refl)
  apply Red.trans (fire _ _)
  simp only [sub, up, plug, cancel, bump]
  exact .refl

theorem padd (i j : Nat) : Red (plus ◇ N i ◇ N j) (N (i+j)) := by
  induction i with
  | zero =>
    rw [Nat.zero_add]
    exact (pstep _ _).trans (elim0 _ _)
  | succ i ih =>
    rw [Nat.succ_add]
    refine (pstep _ _).trans ((elimS _ _ _).trans ((fire _ _).trans ?_))
    simp only [sub, plug, lift, cancel]
    exact (Red.app .refl ih).trans (sN _)
def MulF : Closed :=
 lam (lam (lam (var (some none) ◇ lift (lift (lift z)) ◇
   lam (lift (lift (lift (lift plus))) ◇ var (some none) ◇
    (var (some (some (some none))) ◇ var none ◇ var (some none))))))
def mul := point MulF
theorem mstep (a b : Closed) :
    Red (mul ◇ a ◇ b) (a ◇ z ◇ lam (lift plus ◇ lift b ◇ (lift mul ◇ var none ◇ lift b))) := by
  apply Red.trans (((openP MulF).app .refl).app .refl)
  apply Red.trans (((fire _ _).app .refl).app .refl)
  simp only [MulF, sub, up, plug, lift, cancel, bump]
  apply Red.trans ((fire _ _).app .refl)
  apply Red.trans (fire _ _)
  simp only [sub, up, plug, cancel, bump]
  exact .refl
theorem pmul (i j : Nat) : Red (mul ◇ N i ◇ N j) (N (i*j)) := by
  induction i with
  | zero =>
    rw [Nat.zero_mul]
    exact (mstep _ _).trans (elim0 _ _)
  | succ i ih =>
    rw [Nat.succ_mul, Nat.add_comm (i*j)]
    refine (mstep _ _).trans ((elimS _ _ _).trans ((fire _ _).trans ?_))
    simp only [sub, plug, lift, cancel]
    exact (Red.app .refl ih).trans (padd _ _)

def Pred : Closed := lam (var none ◇ lift z ◇ lam (var none))
theorem ppred (i : Nat) : Red (Pred ◇ N i) (N (i-1)) := by
  apply Red.trans (fire _ _)
  simp only [sub, plug, lift, cancel, up]
  cases i with
  | zero => exact elim0 _ _
  | succ i => exact (elimS i _ _).trans (fire _ _)
def SubF : Closed :=
 lam (lam (lam (var none ◇ var (some none) ◇
   lam (lift (lift (lift (lift Pred))) ◇ (var (some (some (some none))) ◇ var (some (some none)) ◇ var none)))))
def diff := point SubF
theorem dstep (a b : Closed) :
    Red (diff ◇ a ◇ b) (b ◇ a ◇ lam (lift Pred ◇ (lift diff ◇ lift a ◇ var none))) := by
  apply Red.trans (((openP SubF).app .refl).app .refl)
  apply Red.trans (((fire _ _).app .refl).app .refl)
  simp only [SubF, sub, up, plug, lift, cancel, bump]
  apply Red.trans ((fire _ _).app .refl)
  apply Red.trans (fire _ _)
  simp only [sub, up, plug, cancel, bump]
  exact .refl
theorem pdiff (i j : Nat) : Red (diff ◇ N i ◇ N j) (N (i-j)) := by
  induction j with
  | zero => exact (dstep _ _).trans (elim0 _ _)
  | succ j ih =>
    rw [← Nat.sub_sub]
    refine (dstep _ _).trans ((elimS _ _ _).trans ((fire _ _).trans ?_))
    simp only [sub, plug, lift, cancel]
    exact (Red.app .refl ih).trans (ppred _)
def HalfF : Closed :=
 lam (lam (var none ◇ lift (lift z) ◇ lam (var none ◇ lift (lift (lift z)) ◇
   lam (lift (lift (lift (lift S))) ◇ (var (some (some (some none))) ◇ var none)))))
def half := point HalfF
theorem hstep (a : Closed) : Red (half ◇ a)
  (a ◇ z ◇ lam (var none ◇ lift z ◇ lam (lift (lift S) ◇ (lift (lift half) ◇ var none)))) := by
  apply Red.trans ((openP HalfF).app .refl)
  apply Red.trans ((fire _ _).app .refl)
  simp only [HalfF, sub, up, plug, lift, cancel, bump]
  apply Red.trans (fire _ _)
  simp only [sub, up, plug, cancel, bump]
  exact .refl
theorem phalf (i : Nat) : Red (half ◇ N i) (N (i/2)) := by
  match i with
  | 0 => exact (hstep _).trans (elim0 _ _)
  | k+1 =>
    refine (hstep _).trans ((elimS _ _ _).trans ((fire _ _).trans ?_))
    simp only [sub, up, plug, lift, cancel, bump]
    match k with
    | 0 => exact elim0 _ _
    | j+1 =>
      have he : (j + 1 + 1) / 2 = j/2 + 1 := by omega
      rw [he]
      refine (elimS _ _ _).trans ((fire _ _).trans ?_)
      simp only [sub, plug, cancel]
      exact (Red.app .refl (phalf j)).trans (sN _)

theorem MP {a b : Closed} {i j : Nat} (ha : Red a (N i)) (hb : Red b (N j)) :
    Red (mul ◇ a ◇ b) (N (i*j)) := ((Red.app .refl ha).app hb).trans (pmul _ _)
theorem AP {a b : Closed} {i j : Nat} (ha : Red a (N i)) (hb : Red b (N j)) :
    Red (plus ◇ a ◇ b) (N (i+j)) := ((Red.app .refl ha).app hb).trans (padd _ _)
def sq (a : Closed) := mul ◇ a ◇ a
def fourth (a : Closed) := sq (sq a)
def eighth (a : Closed) := sq (fourth a)
def charge (a : Closed) := mul ◇ (Pred ◇ a) ◇ (half ◇ (Pred ◇ eighth (S ◇ (mul ◇ N 4 ◇ a))))
def bill (a b : Closed) := plus ◇ (plus ◇ a ◇ a) ◇ b
def R (n : Nat) := (n-1)*(((4*n+1)^8-1)/2)
theorem pcharge (i : Nat) : Red (charge (N i)) (N (R i)) := by
  have h := (Red.app .refl (pmul 4 i)).trans (sN _)
  have f := MP h h
  have g := MP f f
  have e : Red (eighth (S ◇ (mul ◇ N 4 ◇ N i))) (N ((4*i+1)^8)) := by
    have r := MP g g
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] at r ⊢
    exact r
  exact MP (ppred _) ((Red.app .refl ((Red.app .refl e).trans (ppred _))).trans (phalf _))
theorem finalBill (i p q : Nat) :
    Red (mul ◇ charge (N i) ◇ bill (N p) (N q)) (N (R i * (p+p+q))) :=
  MP (pcharge _) (AP (padd _ _) .refl)
theorem zeroBill : Red (mul ◇ charge (N 17) ◇ bill (N 0) (N 0)) (N 0) :=
  finalBill 17 0 0
theorem realCharge : R 17 = 4110386995429120 := by decide
theorem positiveBill : Red (mul ◇ charge (N 15) ◇ bill (N 0) (N 1)) (N (R 15)) :=
  finalBill 15 0 1
#print axioms Yp
#print axioms pdiff
#print axioms finalBill
#print axioms realCharge
#print axioms zeroBill
#print axioms positiveBill

end ExactCost

```
