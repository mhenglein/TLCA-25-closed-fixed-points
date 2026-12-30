# Moves.lean

Historical Lean input for related/parent-lexical. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Can two controller arguments normalized on opposite arms give the same
   old suffix, with an arbitrary number of later unfoldings, on actual
   syntax? The carrier C used in the ordinary argument is instantiated
   by a closed binary term mounting W in the chosen front. The release
   test and the interval projection are separate ordinary arguments. -/
namespace Moves
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
variable {A : Type}
local infixl:67 " @@ " => T.app
def D : T A := lam (lam (var none @@ (var (some none) @@ var (some none) @@ var none)))
def W (s : T A) := D @@ D @@ s
def g (y : T A) := ren some y
@[simp] theorem cancel (v w : T A) : sub (plug v) (g w) = w :=
  (subRen w some _).trans (subId _)
theorem unfold (s : T A) : Red (W s) (s @@ W s) := by
  refine Red.step (.app (.root (.refl _) (.refl _)) (.refl _)) ?_
  exact .step (.root (.refl _) (.refl _)) .refl

def nest (s : T A) : Nat → T A → T A
  | 0, t => t
  | i+1, t => s @@ nest s i t

theorem many (s : T A) (n : Nat) : Red (W s) (nest s n (W s)) := by
  induction n with
  | zero => exact .refl
  | succ _ h => exact (unfold s).trans (.app .refl h)

theorem alter {a b : T A} (h : Par a b) (n : Nat) :
    Par (nest a n (W a)) (nest b n (W b)) := by
  induction n with
  | zero => exact .app (.refl _) h
  | succ _ f => exact .app h f

theorem both {a b : T A} (h : Par a b) (n : Nat) :
    let same := nest b n (W b)
    Red (W a) (nest a n (W a)) ∧ Par (nest a n (W a)) same ∧
    Par (W a) (W b) ∧ Red (W b) same := by
  exact ⟨many _ _, alter h _, .app (.refl _) h, many _ _⟩

def R (c l : T A) : T A :=
  lam (lam (g (g c) @@ W (var none) @@ (var (some none) @@ var (some none) @@ g (g l))))
def X (c l r : T A) : T A := R c l @@ R c l @@ r

theorem mounts (c l r : T A) : Red (X c l r) (c @@ W r @@ X c l l) := by
  refine Red.step (.app (.root (.refl _) (.refl _)) (.refl _)) ?_
  refine Red.step (.root (.refl _) (.refl _)) ?_
  have z (x y : T A) :
      sub (up (plug x)) (g (g y)) = g y := by
    unfold g
    have f (v : T (Option A)) :
        sub (up (plug x)) (ren some v) = ren some (sub (plug x) v) := by
      rw [subRen, renSub]; rfl
    rw [f]; exact congrArg (ren some) (cancel x y)
  change Red (sub (plug r)
      (sub (up (plug (R c l))) (g (g c) @@ W (var none) @@
       (var (some none) @@ var (some none) @@ g (g l))))) _
  have f (x : T A) : sub (up (plug x)) (var (some none)) = g x := rfl
  have e (x : T A) : sub (up (plug x)) (W (var none)) = W (var none) := rfl
  have t (x : T A) : sub (plug x) (W (var none)) = W x := rfl
  have ap {V U : Type} (s : V → T U) (x y : T V) :
      sub s (x @@ y) = (sub s x) @@ (sub s y) := rfl
  simp only [ap,z,e,t,f,cancel,X]
  exact .refl

theorem old {l r s : T A} (c : T A) (al : Par l s) (br : Par r s) :
    let x := X c l r
    let u := X c l s
    Red x (c @@ W s @@ u) ∧ Par x u ∧ Red u (c @@ W s @@ (X c l l)) := by
  refine ⟨(mounts c l r).trans (.step ?_ .refl),
          .app (.refl _) br, mounts _ _ _⟩
  exact .app (.app (.refl _) (.app (.refl _) br)) (.app (.refl _) al)
#print axioms both
#print axioms old
end Moves


```
