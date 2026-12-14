import FrontierResearch.SlotReturns.Limit

/-! A failed prediction test on prescribed windows is compatible with every finite test. -/
namespace FrontierResearch.SlotReturns.Schedule
open T Factor Projection Slots SwapLabels SlotEvaluation Action Route Completion Forecast
open FiniteInterpolation Thin ZeroReturn.Sequence ZeroReturn.Probes Pace Units Demand Avoid Limit
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open FiniteInterpolation.Sequence (Runs)
variable {v : Nat → Nat → Closed} {s : Nat → Nat → Nat}

def Ready (C : Closed) (q : Nat → Closed) (v : Nat → Nat → Closed) :=
  ∀ j, Late fun i => ∀ n ≥ i, InRange C (q n ·ₗ probe (v j i))

theorem prepare (a : Trial.FiniteTests C) (v : Nat → Nat → Closed) :
    ∃ q, Stable q ∧ Runs C q ∧ Ready C q v := by
  obtain ⟨q,u,h⟩ := FiniteInterpolation.Sequence.forward a
  let T := fun j i n => InRange C (q n ·ₗ probe (v j i))
  have all (j i) : Late (T j i) := by
    obtain ⟨k,b⟩ := FiniteInterpolation.Sequence.constant h (probe (v j i))
    exact ⟨k,fun n e => (b n e).1.1⟩
  have p (m) : Late fun n => ∀ j ≤ m, ∀ i ≤ m, T j i n :=
    many (P := fun j n => ∀ i ≤ m, T j i n) m
      (fun j _ => many (P := T j) m (fun i _ => all j i))
  let f := fun m => Classical.choose (p m) + m
  have b : Tends f := above (fun m => Nat.le_add_left _ _)
  refine ⟨fun i => q (f i),fun A t => (u A t).imp (pull b) (pull b),
    fun t => pull b (h t),?_⟩
  exact fun j => ⟨j,fun i e m d => Classical.choose_spec (p m) (f m)
    (Nat.le_add_right _ _) j (Nat.le_trans e d) i d⟩

theorem noReturn (r : Realizes n C) (a : ∀ j, Universal (v j)) (h : Runs C q)
    (d : Ready C q v) (u : ¬ ∃ R, Retracts C R) (s : Nat → Nat → Nat) :
    Misses q v s := by
  intro j H
  apply Classical.byContradiction
  intro e
  apply u
  apply (Forecast.iffReturn r (a j)).mp
  refine ⟨H,?_⟩
  intro Z v N
  obtain ⟨k,b⟩ := d j
  obtain ⟨l,g⟩ := Count.agrees h v
  apply Classical.byContradiction
  intro f
  exact e ⟨N+k+l,fun i w n p _ t => f ⟨i,by omega,q n,b i (by omega) n p,
    g n (by omega),(afterApply _ _).symm.trans t⟩⟩

/-- The bridge to units is an explicit premise, supplied for the two-anchor
case by the ordinary proof in A062. The right side does not assert a return. -/
theorem criterion (r : Realizes n C) (u : ∀ R, Retracts C R → Units C)
    (a : ∀ j, Universal (v j)) (s : Nat → Nat → Nat) :
    Trial.FiniteTests C ↔ ∃ q, Stable q ∧ Runs C q ∧ Main.CountAt C q n ∧
      Ready C q v ∧ Misses q v s := by
  constructor
  · intro h
    have p : ∃ q, Stable q ∧ Runs C q ∧ Ready C q v ∧ Misses q v s := by
      by_cases d : ∃ R, Retracts C R
      · obtain ⟨R,d⟩ := d
        obtain ⟨q,f,g,m⟩ := defeat r d (u _ d) a s
        exact ⟨_,f,runs g,passes g _,m⟩
      obtain ⟨q,f,g,b⟩ := prepare h v
      exact ⟨_,f,g,b,noReturn r a g b d s⟩
    obtain ⟨q,f,g,b,m⟩ := p
    exact ⟨_,f,g,⟨Count.separate r q,Count.exhaust r f g⟩,b,m⟩
  rintro ⟨_,_,h,_⟩
  exact FiniteInterpolation.Sequence.back h

end FrontierResearch.SlotReturns.Schedule
