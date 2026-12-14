import FrontierResearch.SlotReturns.Genuine

/-! Finite choices even at a single slot would make every closed family constant there. -/
namespace FrontierResearch.SlotReturns.Fiber
open T Factor Projection Slots SwapLabels SlotEvaluation Action Route Completion Forecast
open FiniteInterpolation Thin ZeroReturn.Sequence ZeroReturn.Probes Pace Genuine Demand
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open RepresentedActions
open TestPair (Code first lit)
variable {f : Program.Exp}

def Scarce (C X : Closed) :=
  ∃ l : List Closed, ∀ R, Retracts C R → ∃ Y ∈ l, Beta (R ·ₗ X) Y

theorem scarce (h : Few C) (v : Slot X) : Scarce C X := by
  obtain ⟨l,u⟩ := h
  refine ⟨l.map (fun H => L ·ₗ (H ·ₗ X)),?_⟩
  intro R d
  obtain ⟨H,m,g⟩ := u _ d
  exact ⟨_,List.mem_map_of_mem m,(involution (d.1 _)).2.symm.trans
    (.app .refl ((afterApply _ _).symm.trans (g _ v)))⟩

theorem test (F X Y : Closed) : Histories.Search fun t => Beta (F ·ₗ t ·ₗ X) Y := by
  obtain ⟨p,h,v⟩ := TestPair.eq (TestPair.app (TestPair.app (lit F) first) (lit X)) (lit Y)
  exact ⟨fun x d => p (Data.D.p x x) d,h.two (.pair (.left .input) (.left .input))
    (.right .input),fun x => v x x⟩

theorem constant (s : Scarce C X) (a : ∀ t, Retracts C (F ·ₗ t)) (t u : Closed) :
    Beta (F ·ₗ t ·ₗ X) (F ·ₗ u ·ₗ X) := by
  obtain ⟨l,v⟩ := s
  obtain ⟨w,k⟩ := ZeroReturn.Sequence.sequence
  apply Classical.byContradiction
  intro e
  have late (Y : Closed) : Late fun i => ¬ Beta (F ·ₗ w i ·ₗ X) Y := by
    have m : ∃ z, ¬ Beta (F ·ₗ z ·ₗ X) Y := by
      by_cases b : Beta (F ·ₗ t ·ₗ X) Y
      · exact ⟨u,fun p => e (b.trans p.symm)⟩
      exact ⟨t,b⟩
    obtain ⟨z,b⟩ := m
    exact k.2.2 _ ⟨test _ _ _,z,fun _ j p => b ((Beta.app (.app .refl j.symm) .refl).trans p)⟩
  obtain ⟨i,h⟩ := Thin.finite (T := fun Y i => ¬ Beta (F ·ₗ w i ·ₗ X) Y) l (fun Y _ => late Y)
  obtain ⟨Y,b,p⟩ := v _ (a (w i))
  exact h _ (Nat.le_refl i) _ b p

def Quiet (C X : Closed) := ∀ F, (∀ t, Retracts C (F ·ₗ t)) →
  ∀ t u : Closed, Beta (F ·ₗ t ·ₗ X) (F ·ₗ u ·ₗ X)

theorem quiet (s : Scarce C X) : Quiet C X := fun _ a => constant s a

theorem invariant (s : Quiet C X) (c : Program.Code f)
    (a : ∀ t Y, InRange C (f t Y)) (b : ∀ t Y, InRange C Y → Beta (f t Y) Y)
    (t u : Closed) : Beta (f t X) (f u X) := by
  obtain ⟨M,h⟩ := c
  let F := Program.feed (lam M)
  have v (t Y) : Beta (F ·ₗ t ·ₗ Y) (f t Y) :=
    (Program.feedAt _ _ _).trans (Beta.root.trans (h _ _))
  have d (t) : Retracts C (F ·ₗ t) :=
    ⟨fun Y => (a _ _).transport (v t Y),fun Y m => (v t Y).trans (b t Y m)⟩
  exact (v _ _).symm.trans ((s F d t u).trans (v _ _))

end FrontierResearch.SlotReturns.Fiber
