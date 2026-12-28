# Model · Lean input

28 December 2026 · [ordinary argument](../../reviews/descent28/waits.md) · [axioms](../../results/descent28/Model.txt)

A two-element model of the abstract path assumptions in the previous wave. The definitions are specialized to this type. This is a counterexample to a proposed inference about an abstract interface, with no λ implementation.

SHA-256 `ab4a7242a78c80455ddfbd77882107b6d9ec45487a8b547ac82c60547ac4f0f6`

```lean
import FrontierResearch

/- A finite sanity check for the proposed depth/descent interface.
   This is deliberately an abstract relation model, not a lambda result:
   it tests whether the interface alone can separate two stationary points. -/
namespace S28Counter

inductive Walk (T C : Bool → Bool) (Z : Bool → Prop) : Bool → Bool → Prop where
  | stay (x : Bool) : Walk T C Z x x
  | fixed {x y : Bool} : T x = x → T y = y → C x = C y → Walk T C Z x y
  | wait {x y : Bool} : Z x → Z y → Walk T C Z x y
  | advance {x y : Bool} : C x = C y → Walk T C Z (T x) (T y)
  | append {x y z : Bool} : Walk T C Z x y → Walk T C Z y z → Walk T C Z x z

structure Data (T C H : Bool → Bool) (Z : Bool → Prop) : Prop where
  paths : ∀ {x y}, C x = C y → Walk T C Z x y
  miss : ∀ {z}, Z z → ¬ (∃ y, T y = z)
  short : ∀ {z w}, Z z → (∃ y, T y = w) → T z ≠ T w
  inject : ∀ {a b}, (∃ y, T y = a) → (∃ y, T y = b) → T a = T b → a = b
  law : ∀ x, H (C x) = C (T x)
  allCodes : ∀ z, ∃ w, H z = C w

def T : Bool → Bool := id
def C : Bool → Bool := fun _ => true
def H : Bool → Bool := fun _ => true
def Z : Bool → Prop := fun _ => False

theorem data : Data T C H Z where
  paths := by
    intro x y _
    exact .fixed rfl rfl rfl
  miss := by
    intro z hz
    exact hz.elim
  short := by
    intro z w hz _
    exact hz.elim
  inject := by
    intro a b _ _ h
    exact h
  law := by
    intro x
    rfl
  allCodes := by
    intro z
    exact ⟨false, rfl⟩

theorem collapse : C false = C true := by rfl

theorem walked : Walk T C Z false true := by
  exact .fixed rfl rfl rfl

end S28Counter
#print axioms S28Counter.data
#print axioms S28Counter.collapse
#print axioms S28Counter.walked
```
