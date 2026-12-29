# An arbitrary finite horizon for a singleton · Lean input

28 December 2026 · [Reproduction](actions-replay.md)

[Argument](actions.md). A fresh operator is built for each horizon. The projected test program can be arbitrary.

SHA-256 `4899d7adb02bddbb8d9d8d3e7131a8ea5e9804098df38f66c0e31c572963f6fe`

```lean
import FrontierResearch.Probes
namespace FrontierResearch.P28Shift
open T Factor BohmSeed
open FrontierResearch.Injective (it itAdd itCongr box fst snd subBox boxCongr fstBox sndBox Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {i n : Nat} {X Y Z : Closed}

def jump : Nat → Closed
  | 0 => const ident
  | n+1 => lam (box (fst (snd (var none))) (ren some (jump n) ·ₗ snd (var none)))
def copies : Nat → Closed → Closed
  | 0,x => box x ident
  | n+1,x => box x (copies n x)

theorem step (n : Nat) (x : Closed) :
    Beta (jump (n+1) ·ₗ x) (box (fst (snd x)) (jump n ·ₗ snd x)) := by
  apply Beta.trans Beta.root
  simp only [subBox,sub,fst,snd,K,const,I,cancel,up]
  exact .refl

theorem tails (n k : Nat) (x : Closed) :
    Beta (snd (it (jump (n+1)) k x)) (it (jump n) k (snd x)) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact ((Beta.app (step n _) .refl).trans (sndBox _ _)).trans (.app .refl ih)

theorem next (n k : Nat) (x : Closed) :
    Beta (it (jump (n+1)) (k+1) x)
      (box (fst (it (jump n) k (snd x))) (it (jump n) (k+1) (snd x))) :=
  (step n _).trans (boxCongr (.app (tails n k x) .refl) (.app .refl (tails n k x)))

theorem earlier (b : i ≤ n) (x : Closed) :
    Beta (fst (it (jump n) i (copies n x))) x := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
    exact fstBox _ _
  | succ n ih =>
    cases i with
    | zero => exact fstBox _ _
    | succ i =>
      refine ((Beta.app (next n i _) .refl).trans (fstBox _ _)).trans ?_
      exact (Beta.app (itCongr .refl i (sndBox _ _)) .refl).trans (ih (by omega))

theorem ends (n : Nat) (x y : Closed) :
    Beta (it (jump n) (n+1) x) (it (jump n) (n+1) y) := by
  induction n generalizing x y with
  | zero => exact (constApply _ _).trans (constApply _ _).symm
  | succ n ih =>
    exact (next n (n+1) x).trans
      ((boxCongr (.app (ih _ _) .refl) (.app .refl (ih _ _))).trans (next n (n+1) y).symm)

theorem stay {F : Closed} (h : Fixed F X) (k : Nat) : Beta (it F k X) X := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans h

theorem singleton (n : Nat) (x y : Closed) (a : Fixed (jump n) x) (b : Fixed (jump n) y) :
    Beta x y := (stay a _).symm.trans ((ends n x y).trans (stay b _))

theorem allEarly (n : Nat) (x : Closed) :
    ∃ z, ∀ i, i ≤ n → ∀ f : Closed, Beta (fst (it (jump n) i z) ·ₗ f) (x ·ₗ f) :=
  ⟨copies n x,fun _ b _ => Beta.app (earlier b _) .refl⟩

#print axioms earlier
#print axioms ends
#print axioms singleton
#print axioms allEarly

end FrontierResearch.P28Shift
```
