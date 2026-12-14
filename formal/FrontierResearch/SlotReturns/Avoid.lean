import FrontierResearch.SlotReturns.Pace
import FrontierResearch.SlotEvaluation.Completion

/-! A map with a different slot action eventually disagrees at every universal probe. -/
namespace FrontierResearch.SlotReturns.Avoid
open T Factor Projection Slots SwapLabels SlotEvaluation Action Route Completion Forecast
open FiniteInterpolation Thin ZeroReturn.Sequence ZeroReturn.Probes Pace
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open RepresentedActions
open TestPair (Code first lit)
variable {w : Nat → Closed}

theorem search (F H : Closed) :
    Histories.Search fun x => Beta (F ·ₗ probe x) (H ·ₗ probe x) := by
  have f : Code fun x _ => probe x :=
    TestPair.app (TestPair.app (lit (Slots.w ·ₗ Slots.w))
      (TestPair.app first (lit _))) (TestPair.app first (lit _))
  obtain ⟨p,h,v⟩ := TestPair.eq (TestPair.app (lit F) f) (TestPair.app (lit H) f)
  exact ⟨fun x d => p (Data.D.p x x) d,h.two (.pair (.left .input) (.left .input))
    (.right .input),fun x => v x x⟩

theorem loses (k : Universal w) (h : ¬ SameSlots F H) :
    Late fun i => ¬ Beta (F ·ₗ probe (w i)) (H ·ₗ probe (w i)) := by
  obtain ⟨X,e⟩ := Classical.not_forall.mp h
  obtain ⟨a,b⟩ := Classical.not_imp.mp e
  obtain ⟨u,v,d⟩ := a
  refine k.2.2 _ ⟨search F H,Injective.box u v,?_⟩
  intro x t p
  have r := (ZeroReturn.Probes.cong t).trans ((cover _ _).trans d.symm)
  exact b ((Beta.app .refl r.symm).trans (p.trans (.app .refl r)))

def Misses (q : Nat → Closed) (w : Nat → Nat → Closed)
    (s : Nat → Nat → Nat) :=
  ∀ j H, Late fun i => ∀ n, i ≤ n → n ≤ s j i →
    ¬ Beta (after (q n) ·ₗ probe (w j i)) (H ·ₗ probe (w j i))

variable {v : Nat → Nat → Closed} {s : Nat → Nat → Nat}

def Free (q : Nat → Closed) :=
  ∀ i k, k ≤ i → ¬ SameSlots (after (q i)) (prog k)

theorem bound (a : ∀ j, Universal (v j)) (d : Free q) (m : Nat) :
    Late fun i => ∀ j ≤ m, ∀ k ≤ m,
      ¬ Beta (after (q m) ·ₗ probe (v j i)) (prog k ·ₗ probe (v j i)) := by
  apply Pace.many m (P := fun j i => ∀ k ≤ m,
    ¬ Beta (after (q m) ·ₗ probe (v j i)) (prog k ·ₗ probe (v j i)))
  intro j _
  exact Pace.many (P := fun k i =>
    ¬ Beta (after (q m) ·ₗ probe (v j i)) (prog k ·ₗ probe (v j i))) m
      (fun k e => loses (a _) (d _ k e))

theorem thin (a : ∀ j, Universal (v j)) (d : Free q) :
    ∃ g, Tends g ∧ Stable (fun i => q (g i)) ∧ Misses (fun i => q (g i)) v s := by
  obtain ⟨t,u,h⟩ := settle q
  let p := fun i => q (t i)
  have f : Free p := fun i j e => d _ _ (Nat.le_trans e (u i))
  let N := fun m => Classical.choose (bound a f m)
  obtain ⟨g,y,z⟩ := slow s N
  refine ⟨fun i => t (g i),fun k => pull (T := fun i => k ≤ t i) y (above u k),?_,?_⟩
  · intro A l
    exact (h A l).imp (pull y) (pull y)
  intro j H
  obtain ⟨k,e⟩ := FiniteInterpolation.Sequence.listed H
  obtain ⟨M,c⟩ := y (k+j+1)
  refine ⟨M,fun i r n l b h' => ?_⟩
  have w := c n (Nat.le_trans r l)
  have o := z j i n (by omega) b
  exact Classical.choose_spec (bound a f (g n)) i o j (by omega) k (by omega)
    (h'.trans (.app e.symm .refl))

theorem denies (a : Misses q v s) (j : Nat) (H : Closed) {u : Nat → Nat}
    (b : Late fun i => i ≤ u i ∧ u i ≤ s j i) : ¬ Agrees q (v j) u H := by
  intro e
  obtain ⟨k,h⟩ := bothLate (a j H) b
  obtain ⟨i,c,t⟩ := e k
  obtain ⟨d,l,r⟩ := h i c
  exact d _ l r t

end FrontierResearch.SlotReturns.Avoid
