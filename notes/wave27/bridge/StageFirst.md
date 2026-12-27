# StageFirst · Lean input

First proof of splitting a list of arguments. The induction rewrite failed. See [Stage](Stage.md). Expected failure, excluded from the positive results.

[Transcript](../../../results/wave27/bridge/StageFirst.txt) · [Replay](../README.md#replay) · SHA-256 `fa7a19733ec9eb5ef9314c961855e5e6b83c4028f1f338d226efb0af64ecc3f0`

```lean
import FrontierResearch.Injective
/- Literal lambda-beta stage identities for the controlled histories.
   Neither the compiler for numerical waits nor semantic completeness
   of this family is asserted by these local identities. -/
namespace FrontierResearch.Wave27
open T Injective
local infixl:70 " ·ₗ " => T.app

def pass {A : Type} (t v : T A) : Nat → T A
  | 0 => v
  | n+1 => pass t v n ·ₗ t
def pad (v : Closed) : Nat → Closed
  | 0 => v
  | n+1 => const (pad v n)

theorem subPass {A B : Type} (s : A → T B) (t v : T A) (n : Nat) :
    sub s (pass t v n) = pass (sub s t) (sub s v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pass, sub, ih, pass]

theorem passSplit (t v : Closed) (n r : Nat) :
    pass t v (n+r) = pass t (pass t v n) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Nat.add_succ,pass,ih]

theorem passCongr {x y : Closed} (e : Beta x y) (t : Closed) (n : Nat) :
    Beta (pass t x n) (pass t y n) := by
  induction n with
  | zero => exact e
  | succ n ih => exact .app ih .refl

theorem unpad (v t : Closed) (n : Nat) : Beta (pass t (pad v n) n) v := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [show n+1 = 1+n by omega,passSplit,Nat.one_add,pad]
    exact (passCongr (constApply (pad v n) t) t n).trans ih

def u (W : Closed) : Closed := lam (var none ·ₗ ren some (const W) ·ₗ ren some Factor.I)
def ticket (W : Closed) := const (const (u W))
def read (F W : Closed) (n : Nat) : Closed :=
  let v := pass (ren some (ticket W)) (var none) n
  lam (ren some F ·ₗ (fst v ·ₗ snd v))

theorem atRead (F W x : Closed) (n : Nat) :
    let v := pass (ticket W) x n
    Beta (read F W n ·ₗ x) (F ·ₗ (fst v ·ₗ snd v)) := by
  apply Beta.trans Beta.root
  simp only [sub, fst, snd, subPass, plug, cancel, Factor.K, const, Factor.I, ren]
  exact .refl

theorem ordinary (F W A B : Closed) (n : Nat) :
    Beta (read F W n ·ₗ pad (box A B) n) (F ·ₗ (A ·ₗ B)) := by
  have r := unpad (box A B) (ticket W) n
  exact (atRead _ _ _ _).trans (.app .refl
    (.app ((Beta.app r .refl).trans (fstBox _ _)) ((Beta.app r .refl).trans (sndBox _ _))))

theorem halt {F W v : Closed} (h : Fixed F v) (n : Nat) :
    Beta (read F W n ·ₗ pad (box (const v) ident) n) v :=
  (ordinary _ _ _ _ _).trans ((Beta.app .refl (constApply _ _)).trans h)

theorem atU (W x : Closed) : Beta (u W ·ₗ x) (x ·ₗ const W ·ₗ Factor.I) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]; exact .refl

theorem twice (a b c : Closed) : Beta (const (const a) ·ₗ b ·ₗ c) a :=
  (Beta.app (constApply _ _) .refl).trans (constApply _ _)

theorem beyond (W A B : Closed) (n r : Nat) :
    Beta (pass (ticket W) (pad (box A B) n) (n+(r+1))) (u W) := by
  induction r with
  | zero =>
    rw [pass]
    apply Beta.trans (.app (unpad _ _ n) .refl)
    apply Beta.trans Beta.root
    rw [sub,sub,cancel,cancel]
    exact twice _ _ _
  | succ r ih =>
    exact (Beta.app ih .refl).trans ((atU _ _).trans (twice _ _ _))

theorem overflow (W A B y : Closed) (n r : Nat) :
    Beta (fst (pass (ticket W) (pad (box A B) n) (n+(r+1))) ·ₗ y) W := by
  have s := (Beta.app (beyond W A B n r) (Beta.refl (m := Factor.K))).trans (atU _ _)
  have k : Beta (Factor.K ·ₗ const W ·ₗ Factor.I) (const W) :=
    (Beta.app Beta.root .refl).trans (constApply _ _)
  exact (Beta.app (s.trans k) .refl).trans (constApply _ _)

#print axioms ordinary
#print axioms halt
#print axioms overflow
end FrontierResearch.Wave27
```
