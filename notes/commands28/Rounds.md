# Prescribed diagonal depth · Lean input

28 December 2026 · [Reproduction](row-replay.md)

After [Swap](Swap.md). See [challenges](challenges.md). The cycle is given with positive period r+1. The requested depth n can be zero.

SHA-256 `27b54ac73d2a242ef80e3cc4fec7c602cb38e44f773be33580c886329aef5631`

```lean
namespace FrontierResearch.J28Swap
open T Data Data.E
open Injective (fst snd it itCongr times)
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false
variable {V D a b M x y : Closed}

def nextBody (V M : Closed) :=
  c V ⬝ (c M ⬝ v 1 ⬝ v 1) ⬝ (c M ⬝ v 1 ⬝ v 0)

def rounds (V : Closed) : Nat → Closed
  | 0 => fn2 (v 0)
  | n+1 => fn2 (nextBody V (rounds V n))

def Diagonal (V D : Closed) := ∀ t, Beta (V ·ₗ t ·ₗ t) (D ·ₗ t)

theorem diagN (d : Diagonal V D) (n : Nat) (x : Closed) :
    Beta (rounds V n ·ₗ x ·ₗ x) (it D n x) := by
  induction n with
  | zero => exact use2 (v 0) x x
  | succ n ih =>
    exact (use2 (nextBody V (rounds V n)) x x).trans
      ((congr₂ V ih ih).trans (d _))

theorem anchored (d : Diagonal V D) (f : Fixed D a) (n : Nat) :
    Beta (rounds V n ·ₗ a ·ₗ a) a := by
  apply (diagN d n a).trans
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans f

theorem onRow (d : Diagonal V D) (f : Fixed D a) (n : Nat) (b : Closed) :
    Beta (rounds V n ·ₗ a ·ₗ b) (it (V ·ₗ a) n b) := by
  induction n with
  | zero => exact use2 (v 0) a b
  | succ n ih =>
    exact (use2 (nextBody V (rounds V n)) a b).trans
      (congr₂ V (anchored d f n) ih)

def challenge (M a b : Closed) :=
  let A := pack a b
  let w := test M A
  M ·ₗ call M w w A ·ₗ call M w A w

theorem pin (st : Beta (M ·ₗ a ·ₗ a) a) (hit : Beta (M ·ₗ a ·ₗ b) b)
    (k : Beta (M ·ₗ challenge M a b ·ₗ challenge M a b) a) : Beta a b := by
  let A := pack a b
  let w := test M A
  let p := call M w w A
  let q := call M w A w
  have unfoldW : Beta w (pack p q) := expand M A
  have l : Beta (fst w) p := (Beta.app unfoldW .refl).trans (left _ _)
  have r : Beta (snd w) q := (Beta.app unfoldW .refl).trans (right _ _)
  have hp : Beta p a := (run M w w A).trans
    ((congr₂ M (congr₂ M l (show Beta q q from .refl)) (congr₂ M l r)).trans k)
  have hq : Beta q b := (run M w A w).trans
    ((congr₂ M ((congr₂ M (l.trans hp) hp).trans st)
      ((congr₂ M (left a b) (right a b)).trans hit)).trans hit)
  have h : Beta w A := unfoldW.trans (congr₂ (fn3 pairBody) hp hq)
  exact hp.symm.trans ((congr₂ (g M w) h h.symm).trans hq)

def avoid (V a b : Closed) (r n : Nat) := challenge (rounds V ((r+1)*n)) a b

theorem avoids (d : Diagonal V D) (f : Fixed D a) (ne : ¬ Beta a b)
    {r : Nat} (cycle : Beta (it (V ·ₗ a) (r+1) b) b) (n : Nat) :
    ¬ Beta (it D n (avoid V a b r n)) a := by
  let m := (r+1)*n
  intro h
  have bad : Beta (it D m (avoid V a b r n)) a := by
    have e : m = n+r*n := by rw [show m = (r+1)*n from rfl,Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [e,Injective.itAdd]
    apply (itCongr .refl _ h).trans
    exact (diagN d _ a).symm.trans (anchored d f _)
  have g : Beta (rounds V m ·ₗ a ·ₗ b) b := (onRow d f _ _).trans (times cycle n)
  exact ne (pin (anchored d f _) g ((diagN d m _).trans bad))

#print axioms pin
#print axioms avoids
end FrontierResearch.J28Swap
```
