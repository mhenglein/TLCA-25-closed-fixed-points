import FrontierResearch.GuardedOccurrences.Copies
import FrontierResearch.Relevant

/-! One non-erasing representative modulo the ignored arguments forces
    agreement at all deep inputs. It need not be a fixed point. -/
namespace FrontierResearch.GuardedOccurrences.Relevant
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic Cut Exterior Separation Copies Generator FiniteSections.Live
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

open FrontierResearch.Relevant (Uses LambdaI preserve)
variable {V Z : Closed} {c : T Unit}

theorem noK (h : Outside C K m) (l : LambdaI m) : False := by
  induction h with
  | here =>
    have u : none = some (none : Option _) := l.2.1
    cases u
  | left _ ih => exact ih l.1
  | right _ _ ih => exact ih l.2
  | under _ ih => exact ih l.2

theorem after (h : LambdaI m) (r : Red m n) : LambdaI n := by
  induction r with
  | refl => exact h
  | step p _ ih => exact ih (preserve p h).1

theorem misses (h : LambdaI m) : ¬ Prints C K m := by
  rintro ⟨_,r,t⟩
  exact noK t (after h r)

theorem missingTerm {D : Closed} (fin : ¬ Infinite F) (g : Guard C) (p : twiceDeep F X)
    (v : Agree C V (useAt c X)) (h : ¬ Prints C D V) : ∃ k, At C F c k := by
  have t := Change.avoidAgree g v (omitOne g F h 0)
  have a : ¬ Infinite (pad F D) := by
    rintro ⟨f,w,d⟩
    exact fin ⟨f,fun i => unpadFixed (w i),d⟩
  obtain ⟨k,u⟩ := Collision.uniform a g (changeF (constApply F D).symm p) t
  refine ⟨k,Hidden.move u g (FiniteSections.Tag.cong c ?_)⟩
  clear u
  induction k with
  | zero => exact .refl
  | succ _ ih => exact .app (weaken (constApply F D).symm Empty.elim) ih

theorem power (fin : ¬ Infinite F) (g : Guard C) (p : twiceDeep F X)
    (v : Agree C V (useAt c X)) (h : LambdaI V) : ∃ k, At C F c k :=
  missingTerm fin g p v (misses h)

theorem allDeep (fin : ¬ Infinite F) (g : Guard C) (p : twiceDeep F X)
    (v : Agree C V (useAt c X)) (h : LambdaI V) (a : deep F Y) (b : deep F Z) :
    Agree C (useAt c Y) (useAt c Z) := by
  obtain ⟨_,t⟩ := power fin g p v h
  exact deepAgree t g a b

theorem fixed (g : Guard C) (x : Fixed F X) (y : Fixed F Y)
    (v : Agree C V X) (h : LambdaI V) (d : ¬ Agree C X Y) : Infinite F :=
  Classical.byContradiction fun fin => misses h (onFixed fin g x y d v K)

end FrontierResearch.GuardedOccurrences.Relevant
