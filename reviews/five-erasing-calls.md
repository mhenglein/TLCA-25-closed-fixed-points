# Review of five erasing calls

19 December 2026 · [Argument](../notes/five-erasing-calls.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/163#issuecomment-7868411504) · base 0d00af5e8ecc208a4998e0d488f8bb5c7992f375.

## What is checked

* An independent reviewer read the five original terms, verified M = x at the self-call, both maps on fixed classes, the reductions, the need to consume only **old** arguments and the simultaneous treatment of all open copies. In row 1 the new t is inside the i new binders. In row 5 there is one old argument to consume once the first wrapper is present. Neither can be cancelled before the full development. In row 2 the extra t after the initial step must be included.
* The [replay](../experiments/five-erasing-calls/replay.py) starts with the [126 original inputs](../experiments/small-census/unsettled-13.txt) at Git blob d42676327c10a58075ff7b20fe707666368d717f. Its step-zero formulas are built separately and checked against both the previous transfer and reconstruction of each original. The named complete development of [returns.py](../experiments/unreadable-cycles/returns.py) is followed by breadth-first de Bruijn reductions of depth at most four, for 12 transitions per row. It repeats the calculation with a reducible abstraction in the slot. It also checks the two known one-class controls by actual erasure. No random inputs.
* The Lean calculation below uses the [repository development](../formal/FrontierResearch/FastestPoint/Development.lean) and [pure β reduction](../formal/FrontierResearch.lean). The operator b in one has i extra vacuous arguments. The theorem holds for arbitrary i,j and arbitrary t, producing a developed t. Theorems two through five check the open core at a variable x with all the binders expanded, and closeKs consumes a vacuous binder. An early proof script tried an extra contraction in four after both children were already b4. The parallel step on those children finishes it. No change to the mathematical transition.
* The cofinal sequence, the no-closed-subterm argument, transfer of [the ordinary injection theorem](../notes/unreadable-cycles.md#3-a-stronger-injection-and-a-directional-consequence) and infinitude for the five originals are ordinary proofs. The Lean statements do not quantify over the entire sequences, and a bounded calculation cannot establish cofinality.

## Replay

From the repository root, with the existing pinned dependencies. Python 3.12.4 and Lean 4.33.1.

```sh
python3.12 -B experiments/five-erasing-calls/replay.py
export LEAN_NUM_THREADS=1
cd formal
awk '/^```lean$/ {yes=1; next} /^```$/ {yes=0} yes' ../reviews/five-erasing-calls.md | lake env lean --stdin
```

Both checks passed. The numbers of further single contractions after development were as follows, in row order.

```text
87  1 1 2 3 2 2 2 2 2 2 2 2
89  0 4 3 3 3 3 3 3 3 3 3 3
14  3 3 3 3 3 3 3 3 3 3 3 3
21  4 4 4 4 4 4 4 4 4 4 4 4
30  0 1 1 1 1 1 1 1 1 1 1 1
```

Lines 90 and 111 lose the input at power two. The six printed dependency lists use only propext and Quot.sound.

```lean
import FrontierResearch.FastestPoint.Development
import FrontierResearch.FiniteSections.Tag
import FrontierResearch.Guard
open FrontierResearch T Factor BohmSeed Bohm Probes Generator Relevant
open Recurrence Directed.Budget FastestPoint.Development
namespace Erasing
local infixl:70 " ⋅ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n : T A}

def ks (n : Nat) (t : T A) : T A :=
  match n with
  | 0 => t
  | i+1 => const (ks i t)

theorem subK (t : T A) (f : A → T B) : sub f (const t) = const (sub f t) := by
  simp only [const,sub,subRen,renSub,up]

theorem renK (t : T A) (f : A → B) : ren f (const t) = const (ren f t) := by
  simp only [const,ren,renRen]
  rfl

theorem devK (t : T A) : dev (const t) = const (dev t) := by
  rw [const,dev,devRen]; rfl

theorem redK (h : Red m n) : Red (const m) (const n) :=
  .lam (renameRed h some)

theorem redKs (i : Nat) (h : Red m n) : Red (ks i m) (ks i n) := by
  induction i with
  | zero => exact h
  | succ i ih => exact redK ih

theorem subKs (t : T A) (i : Nat) (f : A → T B) : sub f (ks i t) = ks i (sub f t) := by
  induction i <;> simp_all only [ks, subK]

theorem devKs (t : T A) (i : Nat) : dev (ks i t) = ks i (dev t) := by
  induction i <;> simp_all only [ks, devK]

def L (y : T A) := lam (const (ren some y ⋅ₗ var none))
def b (i : Nat) (t : T A) :=
  lam (ks i (var none ⋅ₗ L (var none) ⋅ₗ ren some t))

theorem liftL (u : T (Option A)) : Red (L (lam u)) (lam (const u)) := by
  apply Red.lam
  apply redK
  apply Red.trans fire
  rw [subRen]
  have e : (fun i => plug (var (none : Option A)) (Option.map some i)) = var := by
    funext i; cases i <;> rfl
  rw [e,subId]
  exact .refl

theorem one (i j : Nat) (t : T A) :
    Red (dev (b i t ⋅ₗ b j t))
      (ks i (b j (dev t) ⋅ₗ b (j+1) (dev t) ⋅ₗ dev t)) := by
  have e (k : Nat) : dev (b k t) = b k (dev t) := by
    unfold b
    rw [dev,devKs]
    simp only [dev,devRen]
    rfl
  unfold b at e ⊢
  rw [dev,e,devKs,subKs]
  apply redKs
  simp only [dev,devRen,sub]
  rw [cancel]
  have s (w : T A) :
      sub (plug w) (dev (L (var none))) = L w := by
    change sub (plug w) (L (var none)) = L w
    rw [L,sub,subK,sub,subRen]
    rfl
  rw [s]
  exact .app (.app .refl (liftL _)) .refl

abbrev Body := T (Option Empty)
def x : Body := var none
def H (m : T A) := lam (const (var none ⋅ₗ ren some m))
def b2 : Body := lam (var none ⋅ₗ H (var none) ⋅ₗ var (some none))
def b3 : Body := lam (const (var none ⋅ₗ (var none ⋅ₗ const (var none) ⋅ₗ var (some none))))
def b4 : Body := lam (const (var none ⋅ₗ const (var none) ⋅ₗ (var none ⋅ₗ var (some none))))
def b5 : Body := lam (const (var none ⋅ₗ var none ⋅ₗ var (some none) ⋅ₗ const (var none)))

theorem two : Red (dev (b2 ⋅ₗ b2)) (b2 ⋅ₗ H b2) ∧
    Red (dev (b2 ⋅ₗ H b2)) (const (b2 ⋅ₗ H b2)) := by
  have h : Red (dev (b2 ⋅ₗ H b2)) (const (b2 ⋅ₗ H b2)) := by
    apply Red.trans (Red.app fire .refl)
    apply Red.trans fire
    exact fire
  refine ⟨?_,h⟩
  change Red (b2 ⋅ₗ H b2 ⋅ₗ x) _
  apply Red.trans (Red.app (Red.trans (.step (all _) .refl) h) .refl)
  exact fire

theorem three : Red (dev (b3 ⋅ₗ b3)) (const (b3 ⋅ₗ b3)) := by
  change Red (const (b3 ⋅ₗ (b3 ⋅ₗ const b3 ⋅ₗ x))) _
  apply redK
  apply Red.app .refl
  apply Red.trans (Red.app fire .refl)
  apply Red.trans fire
  exact fire

theorem four : Red (dev (b4 ⋅ₗ b4)) (const (b4 ⋅ₗ b4)) := by
  change Red (const (b4 ⋅ₗ const b4 ⋅ₗ (b4 ⋅ₗ x))) _
  apply redK
  apply Red.trans (Red.app fire .refl)
  apply Red.trans fire
  exact Red.app fire fire

theorem five :
    dev (b5 ⋅ₗ b5) = const (b5 ⋅ₗ b5 ⋅ₗ x ⋅ₗ const b5) := rfl

theorem closeKs (i : Nat) (t u : T A) :
    Red (ks (i+1) t ⋅ₗ u) (ks i t) := by
  apply Red.trans fire
  rw [cancel]
  exact .refl

#print axioms one
#print axioms two
#print axioms three
#print axioms four
#print axioms five
#print axioms closeKs
end Erasing
```
