import FrontierResearch.Arity.Support

/-! Two abstract controls. The second has just two fixed elements but
    does not satisfy the finite-range property for the test. -/
namespace FrontierResearch.Arity.Controls
open Masks Support

def fst (x _ : Bool × Bool) := x
def swap (x : Bool × Bool) := (x.2,x.1)
def cross (x y : Bool × Bool) := (x.1,y.2)
def pair (x : Bool → Bool × Bool) := ((x true).1,(x false).2)

/-- When m selects its first argument, the candidate yields the partner. -/
theorem projection :
    (∀ x, fst (Dual swap fst (swap x) x) (swap x) = swap x) ∧
    (∀ x, test fst (Dual swap fst) swap (false,false) x = (false,false)) ∧
    ¬ Essential (node fst (fun f : Unit → Bool × Bool => f ())) (false,()) := by
  refine ⟨fun x => rfl,fun x => rfl,?_⟩
  rintro ⟨x,y,e,h⟩
  exact h (e (true,()) (by decide))

theorem product :
    (∀ x, pair (fun _ => x) = x) ∧
    Selects pair cross (fun i => i) ∧
    Selects pair (Dual swap cross) (!·) ∧
    (∀ x, swap x = x ↔ x = (false,false) ∨ x = (true,true)) ∧
    (∀ x, test cross (Dual swap cross) swap (false,false) x = (x.1,x.1)) ∧
    cross (Dual swap cross (swap (false,true)) (false,true)) (swap (false,true)) ≠
      swap (false,true) := by
  refine ⟨fun x => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,fun x => rfl,by decide⟩
  rintro ⟨x,y⟩
  cases x <;> cases y <;> decide

end FrontierResearch.Arity.Controls
