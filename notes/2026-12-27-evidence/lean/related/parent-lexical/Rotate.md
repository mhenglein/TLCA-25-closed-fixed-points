# Rotate.lean

Historical Lean input for related/parent-lexical. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Does the rotating supply return to exactly the same x on free steps
   when a changed template unfolds at the operator copy only? Does the
   local wrapper work in both orders, and can aligned projections then
   point back to the same target under the computed address map?
   Free calculus and dummy from the private Shortest check. The address
   map of the actual list and the schedule argument are proved on paper. -/
namespace Rotate
open FrontierResearch FrontierResearch.T
set_option autoImplicit false
local infixl:67 " @@ " => T.app
def I {A : Type} : T A := lam (var none)
inductive Good : {A : Type} → T A → Prop where
  | id {A : Type} : Good (I : T A)
  | two {A : Type} {v : T (Option (Option A))} : Good (lam (lam v))

inductive Free : {A : Type} → T A → T A → Prop where
  | same {A : Type} {m : T A} : Free m m
  | left {A : Type} {m n p : T A} : Free m n → Free (m @@ p) (n @@ p)
  | right {A : Type} {m n p : T A} : Free m n → Free (p @@ m) (p @@ n)
  | under {A : Type} {m n : T (Option A)} : Free m n → Free (lam m) (lam n)
  | fire {A : Type} {m : T (Option A)} {p : T A} :
      Good (lam m) ∨ Good p → Free (lam m @@ p) (sub (plug p) m)
  | comp {A : Type} {m n p : T A} : Free m n → Free n p → Free m p

theorem Free.red {A : Type} {m n : T A} (f : Free m n) : Red m n := by
  induction f with
  | same => exact .refl
  | left _ h => exact .app h .refl
  | right _ h => exact .app .refl h
  | under _ h => exact .lam h
  | fire => exact .step (.root (.refl _) (.refl _)) .refl
  | comp _ _ f g => exact f.trans g

abbrev Body := T (Option Empty)
theorem dummy {A : Type} (b : T (Option A)) (z : T A) :
    Free (lam (lam (ren some b)) @@ z @@ I) (sub (plug z) b) := by
  refine Free.comp (.left (.fire (.inl .two))) ?_
  have e : sub (up (plug z)) (ren some b) = ren some (sub (plug z) b) := by
    rw [subRen,renSub]; rfl
  rw [sub,e]
  exact Free.comp (.fire (.inr .id)) (by rw [cancel]; exact .same)


variable {A : Type}
def g (x : T A) := ren some x
def frame (x : T A) (c : Body) := sub (fun _ => x) c

theorem gPlug (x y : T A) : sub (plug y) (g x) = x := cancel x y

theorem gUp {B : Type} (x : T A) (s : A → T B) :
    sub (up s) (g x) = g (sub s x) := by
  unfold g
  rw [subRen, renSub]
  rfl

theorem frameSub {B : Type} (s : A → T B) (x : T A) (c : Body) :
    sub s (frame x c) = frame (sub s x) c := by
  unfold frame
  rw [subSub]

def recCall (b a : T A) := b @@ b @@ a @@ I

def op (c : Body) : Closed :=
  lam (lam (lam (frame (recCall (var (some none)) (var (some (some none)))) c)))

theorem unroll (c : Body) (b : Closed) :
    Free (op c @@ b @@ b @@ I) (frame (recCall b b) c) := by
  refine Free.comp (.left (.left (.fire (.inl .two)))) ?_
  simp only [sub, frameSub, recCall, up, plug, I]
  refine Free.comp (.left (.fire (.inl .two))) ?_
  have h {B C : Type} (s : B → T C) (y : T B) :
      sub (up s) (ren some y) = ren some (sub s y) := gUp _ _
  simp only [sub, frameSub, up, plug, h, cancel]
  refine Free.comp (.fire (.inr .id)) ?_
  simp only [sub, frameSub, up, cancel]
  exact .same

theorem rotate {D : Closed} {c : Body} (opStep : Free D (op c)) :
    Free (recCall D D) (frame (recCall D D) c) :=
  Free.comp (.left (.left (.left opStep))) (unroll _ _)

def pack (k x : T A) := lam (var none @@ g k @@ g x)
def arg (k b : T A) :=
    lam (lam (g (pack (g k) (recCall (g b) (var none)))))
def slot (l t a : T A) :=
    lam (lam (g (g l @@ (g t @@ var none @@ I)))) @@ a @@ I

theorem packSub {B : Type} (s : A → T B) (k x : T A) :
    sub s (pack k x) = pack (sub s k) (sub s x) := by
  simp only [pack, sub, up, gUp]
theorem supply (k b a : T A) :
    Free (arg k b @@ a @@ I) (pack k (recCall b a)) := by
  refine Free.comp (dummy (pack (g k) (recCall (g b) (var none))) a) ?_
  simp only [packSub, sub, recCall, gPlug, plug, up, I]
  exact .same
theorem direct (l k b a : T A) :
    Free (slot l (arg k b) a) (l @@ pack k (recCall b a)) := by
  refine Free.comp (dummy (g l @@ (g (arg k b) @@ var none @@ I)) a) ?_
  simp only [sub, gPlug, up, plug, I]
  exact .right (supply _ _ _)

theorem underFirst (l k b a : T A) :
    Free (slot l (arg k b) a) (l @@ pack k (recCall b a)) := by
  have h2 : Free (g (g (arg k b) @@ var none @@ I))
      (g (pack (g k) (recCall (g b) (var none)))) := by
    have q := supply (g (g k)) (g (g b)) (g (var none))
    simpa only [arg, g, pack, recCall, ren, I, renRen, Option.map] using q
  refine Free.comp (.left (.left (.under (.under (.right h2))))) ?_
  refine Free.comp (dummy (g l @@ pack (g k) (recCall (g b) (var none))) a) ?_
  simp only [sub, gPlug, packSub, recCall, I, up, plug]
  exact .same

inductive Pos where | root | operator | first | last
  deriving DecidableEq

def prev : Pos → Pos
  | .root => .operator
  | .operator => .last
  | .first => .last
  | .last => .first
def project (p : Pos) : Nat → Pos
  | 0 => p
  | n+1 => prev (project p n)
theorem noSame (p : Pos) (t : Nat) : project p t ≠ project p (t+1) := by
  simp only [project]
  cases project p t <;> decide

def lastGroup : Pos → Bool
  | .last => true
  | _ => false

theorem opposed (p : Pos) (t : Nat) :
    lastGroup (project p (t+1)) ≠ lastGroup (project p (t+2)) := by
  simp only [project]
  cases project p t <;> decide

#print axioms Free.red
#print axioms rotate
#print axioms direct
#print axioms underFirst
#print axioms noSame
#print axioms opposed
end Rotate

```
