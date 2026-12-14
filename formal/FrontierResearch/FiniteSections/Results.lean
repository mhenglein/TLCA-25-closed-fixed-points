import FrontierResearch.FiniteSections.Menu

/-! A free variable that survives every reduction, yet can be filled
independently at all its occurrences after any reduction. -/
namespace FrontierResearch.FiniteSections.Results
open T Factor BohmSeed Bohm Probes Tail FiniteIterates Tag Guard Live Refine Menu Projection FiniteInterpolation
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Trial (FiniteTests)
variable {m : T Unit} {c : T Unit} {l : List Closed}

def Immune (W : Closed) :=
  ∃ m, Retained m ∧ ∀ a, Red m a → Independent W a

def Allows (W : Closed) (l : List Closed) :=
  ∃ m, Retained m ∧ ∀ a, Red m a → ∀ {B : Type} (b : T B), ren (fun _ => ()) b = a →
    ∀ s : B → Closed, (∀ j, s j ∈ l) → Beta (sub s b) W

theorem specialize (v : Beta (useAt c (sol F 0)) W)
    (p : Red (useAt c (call F (var ()))) m) :
    Beta (useAt m (tag 0)) W := by
  have t := subRed (fun _ => (tag 0 : Closed)) p
  rw [changed,callSub,sub,literal] at t
  exact t.sound.symm.trans v

theorem immune (f : ¬ Infinite F) (d : varies F H) (p : twiceDeep F X)
    (b : Beta (H ·ₗ X) W) : Immune W := by
  have h : Beta (sol F 0) (sol F 1) := by
    rw [← literal,← literal]
    exact Tag.same f _ _
  obtain ⟨c,g,v⟩ := atSolution h (by decide) d p b
  exact ⟨_,needs g,fun _ q =>
    allNames f (along (secure F c) q) (specialize v q)⟩

theorem infinite (d : varies F H) (p : twiceDeep F X)
    (b : Beta (H ·ₗ X) W) (n : ¬ Immune W) : Infinite F :=
  Classical.byContradiction (fun h => n (immune h d p b))

theorem fromMenu (a : SameOn F (tag 1 :: l)) (d : varies F H) (p : twiceDeep F X)
    (b : Beta (H ·ₗ X) W) : Allows W l := by
  have h : Beta (sol F 0) (sol F 1) := by
    rw [← literal,← literal]
    exact (a _ List.mem_cons_self).symm
  obtain ⟨c,g,v⟩ := atSolution h (by decide) d p b
  refine ⟨_,needs g,?_⟩
  intro y q B t j s e
  have w := specialize v q
  rw [← j,useAt,subRen] at w
  apply Beta.trans _ w
  apply independent (along (secure F c) q) j (fun _ n => (n rfl).elim)
  exact fun i _ => ⟨s i,tag 0,(closedSelf _).symm,(closedSelf _).symm,
    a _ (List.mem_cons_of_mem _ (e i))⟩

theorem data (a : SwapLabels.Realizes n C) (c : FiniteTests C) (x : InRange C X)
    (y : InRange C Y) (e : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) (b : Beta (H ·ₗ X) W)
    (l : List Closed) : Allows W l := by
  have t : ∀ w ∈ [X,Y], InRange C w := by
    intro w m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> assumption
  obtain ⟨_,_,g,p⟩ := onData a c (tag 1 :: l) t []
  have h := periodDeep (p X (by simp))
  have k := periodDeep (p Y (by simp))
  exact fromMenu g (Deep.variesOn (once h) (once k) e) h b

theorem label (a : SwapLabels.Realizes n C) (c : FiniteTests C)
    (e : ¬ Beta (H ·ₗ SwapLabels.label C u v) (H ·ₗ SwapLabels.label C x y))
    (b : Beta (H ·ₗ SwapLabels.label C u v) W) (l : List Closed) : Allows W l := by
  obtain ⟨M,r,s⟩ := Labels.extract a c u v x y
  have p := (DeedBox.Missed.applyPost H M (out C u v)).trans (.app .refl r)
  have q := (DeedBox.Missed.applyPost H M (out C x y)).trans (.app .refl s)
  exact data a c (onRange C u v) (onRange C x y) (H := DeedBox.Missed.post H M)
    (fun z => e (p.symm.trans (z.trans q))) (p.trans b) l

end FrontierResearch.FiniteSections.Results
