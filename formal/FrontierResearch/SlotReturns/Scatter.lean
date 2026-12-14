import FrontierResearch.SlotReturns.Selector

/-! A closed family changing at even one slot can avoid all late selections of prescribed probes. -/
namespace FrontierResearch.SlotReturns.Scatter
open T Factor Projection Slots SwapLabels SlotEvaluation Action Route Completion Forecast
open FiniteInterpolation Thin ZeroReturn.Sequence ZeroReturn.Probes Pace Fiber Genuine Demand
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {a b : Closed} {v : Nat → Nat → Closed} {w : Nat → Closed}

def Diff (F a b X : Closed) := ¬ Beta (F ·ₗ a ·ₗ X) (F ·ₗ b ·ₗ X)

def Family (C F : Closed) := ∀ t, Retracts C (F ·ₗ t)

theorem differs (s : ¬ Quiet C X) : ∃ F a b, Family C F ∧ Diff F a b X := by
  apply Classical.byContradiction
  intro e
  exact s (fun F d a b => Classical.byContradiction (fun h => e ⟨F,a,b,d,h⟩))

theorem spreads (k : Universal w) (x : Slot X) (p : Diff F a b X) :
    Late fun i => Diff F a b (probe (w i)) :=
  Avoid.loses k (fun e => p (e X x))

theorem reject (k : Universal w) (p : Diff F a b X) (Y : Closed) :
    Late fun i => ¬ Beta (F ·ₗ w i ·ₗ X) Y := by
  have h : ∃ t, ¬ Beta (F ·ₗ t ·ₗ X) Y := by
    by_cases e : Beta (F ·ₗ a ·ₗ X) Y
    · exact ⟨b,fun g => p (e.trans g.symm)⟩
    exact ⟨a,e⟩
  obtain ⟨t,h⟩ := h
  exact k.2.2 _ ⟨Fiber.test _ _ _,t,fun _ j e => h ((Beta.app (.app .refl j.symm) .refl).trans e)⟩

def Exclude (F a b X H t : Closed) :=
  Diff F a b X → ¬ Beta (F ·ₗ t ·ₗ X) (L ·ₗ (H ·ₗ X))

theorem finitely (F a b : Closed) (v : Nat → Nat → Closed) (k : Universal w) (m : Nat) :
    Late fun n => ∀ j ≤ m, ∀ i ≤ m, ∀ h ≤ m, Exclude F a b (probe (v j i)) (prog h) (w n) := by
  let P := fun j i h n => Exclude F a b (probe (v j i)) (prog h) (w n)
  have u (j i h) : Late (P j i h) := by
    by_cases e : Diff F a b (probe (v j i))
    · obtain ⟨l,r⟩ := reject k e (L ·ₗ (prog h ·ₗ probe (v j i)))
      exact ⟨l,fun n g _ => r n g⟩
    exact ⟨0,fun _ _ d => (e d).elim⟩
  have z (j i) := Pace.many (P := P j i) m (fun h _ => u j i h)
  have y (j) := Pace.many (P := fun i n => ∀ h ≤ m, P j i h n) m (fun i _ => z j i)
  exact Pace.many (P := fun j n => ∀ i ≤ m, ∀ h ≤ m, P j i h n) m (fun j _ => y j)

def Lost (q : Nat → Closed) (X : Closed) :=
  ∀ H, Late fun i => ¬ Beta (after (q i) ·ₗ X) (H ·ₗ X)

def AllLate (q : Nat → Closed) (v : Nat → Nat → Closed) :=
  ∀ j H, Late fun i => ∀ n ≥ i,
    ¬ Beta (after (q n) ·ₗ probe (v j i)) (H ·ₗ probe (v j i))

theorem undo (d : Retracts C Q) (e : Beta (after Q ·ₗ X) (H ·ₗ X)) :
    Beta (Q ·ₗ X) (L ·ₗ (H ·ₗ X)) :=
  (involution (d.1 _)).2.symm.trans (.app .refl ((afterApply _ _).symm.trans e))

theorem scatter (k : ∀ j, Universal (v j)) (x : Slot X) (s : ¬ Quiet C X) :
    ∃ q, Stable q ∧ Actual C q ∧ Lost q X ∧ AllLate q v := by
  obtain ⟨F,a,b,d,p⟩ := differs s
  obtain ⟨w,h⟩ := ZeroReturn.Sequence.sequence
  let choose := fun m => Classical.choose (finitely F a b v h m) + m
  let g := fun m => F ·ₗ w (choose m)
  obtain ⟨t,u,z⟩ := settle g
  have m (i) : i ≤ choose (t i) := Nat.le_trans (u i) (Nat.le_add_left _ _)
  have actual : Actual C (fun i => g (t i)) := fun i => d _
  refine ⟨_,z,actual,?_,?_⟩
  · intro H
    obtain ⟨l,r⟩ := reject h p (L ·ₗ (H ·ₗ X))
    exact ⟨l,fun i e v => r _ (Nat.le_trans e (m i)) (undo (actual i) v)⟩
  intro j H
  obtain ⟨l,r⟩ := spreads (k j) x p
  obtain ⟨c,e⟩ := FiniteInterpolation.Sequence.listed H
  refine ⟨l+j+c,fun i o n y f => ?_⟩
  have bnd := u n
  have w' := Classical.choose_spec (finitely F a b v h (t n)) (choose (t n))
    (Nat.le_add_right _ _) j (by omega) i (by omega) c (by omega)
  exact w' (r i (by omega)) (undo (actual n) (f.trans (.app e.symm .refl)))

theorem noRepresentative (a : Lost q X) : ¬ ∃ H, Main.Represents q H := by
  rintro ⟨H,h⟩
  obtain ⟨k,w⟩ := a H
  obtain ⟨i,b,e⟩ := h X k
  exact w i b e

theorem noSchedule (a : AllLate q v) (j : Nat) {s : Nat → Nat} (h : ∀ i, i ≤ s i)
    (H : Closed) : ¬ Agrees q (v j) s H :=
  Avoid.denies (s := fun _ => s) (fun j H => by
    obtain ⟨k,b⟩ := a j H
    exact ⟨k,fun i u n t _ => b i u n t⟩) j H
    ⟨0,fun _ _ => ⟨h _,Nat.le_refl _⟩⟩

theorem runs (a : Actual C q) : FiniteInterpolation.Sequence.Runs C q := by
  intro t
  exact ⟨0,fun i _ => ⟨⟨(a i).1 _,(a i).2 _ ⟨_,.refl⟩⟩,
    (a i).2 _ (involution ((a i).1 _)).1⟩⟩

open Perturb Selector

theorem alternative (r : Realizes n C) (d : Retracts C R) (u : AllUnits C) (H : Closed) :
    (∀ X, Fixed (feedback C R H) X ↔ Beta X (alpha C)) ∨
    ∃ X, Fixed (feedback C R H) X ∧ ¬ Beta X (alpha C) ∧ ¬ Scarce C (source C X) ∧
      ∀ v, (∀ j, Universal (v j)) → ∃ q, Stable q ∧ Actual C q ∧
        (∀ i, Exactly (Fixed (after (q i))) (n+1)) ∧ Lost q (source C X) ∧ AllLate q v := by
  by_cases f : ∀ X, Fixed (feedback C R H) X → Beta X (alpha C)
  · exact .inl fun X => ⟨f X,whenAlpha r d⟩
  obtain ⟨X,b⟩ := Classical.not_forall.mp f
  obtain ⟨e,p⟩ := Classical.not_imp.mp b
  have z := manyAnswers r d u e p
  refine .inr ⟨X,e,p,fun a => z (quiet a),?_⟩
  intro v k
  obtain ⟨q,t,a,l,m⟩ := scatter k ⟨_,_,.refl⟩ z
  exact ⟨_,t,a,fun i => unrestricted r (a i),l,m⟩

end FrontierResearch.SlotReturns.Scatter
