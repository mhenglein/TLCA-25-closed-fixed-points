# Shortest.lean

Historical Lean input for related/diagonal/review-opposed. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch

/- Questions:
1. Does the unrolling for the modified switch use only free steps with the
   actual dummy binder? Are A, B and the second unrolling literal?
2. Can the two-choice lower bound be used without assuming H(U) < L?
3. At a minimizing return, how much padding prevents an early print? -/
namespace Shortest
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
def ctrl (b : Body) : Closed := lam (lam (ren some b))
def R (l : Closed) : Closed :=
  lam (lam (var none @@ (var (some none) @@ var (some none) @@ ren some (ren some l)) @@ I))
def run (l s : Closed) := R l @@ R l @@ s
def fill (b : Body) (z : Closed) := sub (plug z) b

theorem dummy {A : Type} (b : T (Option A)) (z : T A) :
    Free (lam (lam (ren some b)) @@ z @@ I) (sub (plug z) b) := by
  refine Free.comp (.left (.fire (.inl .two))) ?_
  have e : sub (up (plug z)) (ren some b) = ren some (sub (plug z) b) := by
    rw [subRen,renSub]; rfl
  rw [sub,e]
  exact Free.comp (.fire (.inr .id)) (by rw [cancel]; exact .same)

theorem start (l s : Closed) (good : Good s) :
    Free (run l s) (s @@ run l l @@ I) := by
  refine Free.comp (.left (.fire (.inl .two))) ?_
  have e : sub (up (plug (R l))) (ren some (ren some l)) = ren some l := by
    rw [subRen,subRen]
    change sub (fun y => var (some y)) l = _
    exact (subRen l some var).symm.trans (subId _)
  simp only [sub,up,plug,e]
  apply Free.comp (Free.fire (.inr good))
  simp only [sub,plug,cancel]
  exact .same

theorem square {l r : Closed} {b : Body} (good : Good r)
    (a : Free l (ctrl b)) (d : Free r (ctrl b)) :
    let X := run l r
    let U := run l (ctrl b)
    let Z := run l l
    Free X U ∧ Free Z U ∧ Free U (fill b Z) ∧ Free X (fill b U) := by
  refine ⟨.right d,.right a,(start _ _ .two).comp (dummy _ _),?_⟩
  apply (start _ _ good).comp
  apply Free.comp (Free.left (Free.left d))
  apply Free.comp (Free.left (Free.right (Free.right a)))
  exact dummy _ _

theorem exactHeight {L r d : Nat} (top : r ≤ L) (upper : d ≤ r)
    (lower : 1+min (L-1) (min (r-1) d) ≤ d) : d=r := by omega

theorem small (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem record {p q i : Nat} (index : 2^(p+q) ≤ i+1) : q*(p+1) ≤ i := by
  rw [Nat.pow_add] at index
  have a := Nat.mul_le_mul (small p) (small q)
  rw [Nat.mul_add, Nat.mul_comm (p+1) q] at a
  omega

theorem beforePrint {h L t p q i j : Nat}
    (minim : L=h+i+2) (returned : t ≤ (q+7)/8)
    (bound : q*(p+1) ≤ i) (jpos : 1 ≤ j) (early : j ≤ t) :
    h+t-j+(j*p+7)/8 < L-1 := by
  have cap : j ≤ q := by omega
  have w := Nat.mul_le_mul_right p cap
  rw [Nat.mul_add] at bound
  omega

#print axioms Free.red
#print axioms square
#print axioms exactHeight
#print axioms record
#print axioms beforePrint
end Shortest

```
