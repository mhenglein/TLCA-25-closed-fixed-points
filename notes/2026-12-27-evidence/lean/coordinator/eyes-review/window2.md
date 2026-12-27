# window2.lean

Historical Lean input for coordinator/eyes-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
open FrontierResearch
namespace EyesReview

-- Depth count i means levels 0,...,i-1 inclusive.
inductive View : Type → Type 1 where
  | hidden {A} : View A
  | var {A} (x : A) : View A
  | app {A} (l r : View A) : View A
  | lam {A} (b : View (Option A)) : View A

variable {A B : Type} {d : Nat}

def see {A : Type} : Nat → T A → View A
  | 0, _ => .hidden
  | _+1, .var x => .var x
  | i+1, .app l r => .app (see i l) (see i r)
  | i+1, .lam b => .lam (see i b)

def renameView {A B : Type} (f : A → B) : View A → View B
  | .hidden => .hidden
  | .var x => .var (f x)
  | .app l r => .app (renameView f l) (renameView f r)
  | .lam b => .lam (renameView (Option.map f) b)

theorem seeRen (i : Nat) (f : A → B) (x : T A) :
    see i (ren f x) = renameView f (see i x) := by
  induction i generalizing A B with
  | zero => rfl
  | succ i ih => cases x <;> simp only [ren, see, renameView, ih]

-- The optional lift at the selected site handles all surrounding binders.
inductive Outside (A : Type) : Type → Nat → Type 1 where
  | site {B : Type} (f : A → B) : Outside A B 0
  | left {B : Type} {n : Nat} (e : Outside A B n) (r : T B) : Outside A B (n+1)
  | right {B : Type} {n : Nat} (l : T B) (e : Outside A B n) : Outside A B (n+1)
  | body {B : Type} {n : Nat} (e : Outside A (Option B) n) : Outside A B (n+1)

def fill {A B : Type} {d : Nat} (x : T A) : Outside A B d → T B
  | .site f => ren f x
  | .left e r => .app (fill x e) r
  | .right l e => .app l (fill x e)
  | .body e => .lam (fill x e)

def decode {A B : Type} {d : Nat} (i : Nat) (p : View A) : Outside A B d → View B
  | .site f => renameView f p
  | @Outside.left _ _ n e r => .app (decode i p e) (see (i+n) r)
  | @Outside.right _ _ n l e => .app (see (i+n) l) (decode i p e)
  | .body e => .lam (decode i p e)

theorem project (e : Outside A B d) (x : T A) (i : Nat) :
    see (i+d) (fill x e) = decode i (see i x) e := by
  induction e with
  | site f => exact seeRen i f x
  | left e r ih => simp only [fill, Nat.add_succ, see, decode, ih]
  | right l e ih => simp only [fill, Nat.add_succ, see, decode, ih]
  | body e ih => simp only [fill, Nat.add_succ, see, decode, ih]

theorem globalView (e : Outside A B d) (j a : Nat) :
    ∃ read : View A → View B, ∀ x : T A,
      see (d+j+a+1) (fill x e) = read (see (j+a+1) x) := by
  refine ⟨fun p => decode (j+a+1) p e, ?_⟩
  intro x
  rw [show d+j+a+1 = j+a+1+d by omega]
  exact project e x _
#print globalView
#print axioms globalView
end EyesReview

```
