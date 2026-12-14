import FrontierResearch.FeedbackReturn.Delay

/-! Alternating or mixing the steps. Count all fixed classes. A separate closed
    retraction is available despite unbounded delay. -/
namespace FrontierResearch.FeedbackReturn.Count
open T Factor Slots Projection SwapLabels Orbit Range Delay
local infixl:70 " ·ₗ " => T.app

open Injective (it box boxCongr project subBox)
variable {J X Y : Closed} {seq : Nat → Closed}

def Path (J X : Closed) : Nat → Closed → Prop
  | 0, Y => Beta Y X
  | k+1, Y => ∃ Z, Path J X k Z ∧ (Beta Y (step J Z) ∨ Beta Y (L ·ₗ step J Z))

theorem pathOp (J X : Closed) (k : Nat) : Path J X k (it (op J) k X) := by
  induction k with
  | zero => exact .refl
  | succ _ t => exact ⟨_,t,.inl (applyOp _ _)⟩

theorem pathAfter (J X : Closed) (k : Nat) : Path J X k (it (after (op J)) k X) := by
  induction k with
  | zero => exact .refl
  | succ _ t => exact ⟨_,t,.inr ((afterApply _ _).trans (.app .refl (applyOp _ _)))⟩

theorem oriented {k : Nat} (t : Path J X k Y) :
    Beta Y (run J k X) ∨ (Slot (run J k X) ∧ Beta Y (L ·ₗ run J k X)) := by
  induction k generalizing Y with
  | zero => exact .inl t
  | succ n ih =>
    obtain ⟨Z,p,d⟩ := t
    have s : Slot (run J (n+1) X) := slotStep _ _
    rcases ih p with u|⟨v,u⟩
    · rcases d with f|f
      · exact .inl (f.trans (stepCongr _ u))
      exact .inr ⟨s,f.trans (.app .refl (stepCongr _ u))⟩
    · have g := (stepCongr J u).trans (comm v J)
      rcases d with f|f
      · exact .inr ⟨s,f.trans g⟩
      exact .inl (f.trans ((Beta.app .refl g).trans s.turn.2))

theorem pathWide {k : Nat} (t : Path J X k Y) : Wide J Y ↔ Wide J (run J k X) := by
  rcases oriented t with u|⟨s,u⟩
  · exact ⟨fun w => w.move u.symm,fun w => w.move u⟩
  exact ⟨fun w => (w.move u.symm).turn.move s.turn.2.symm,fun w => w.turn.move u⟩

theorem allPaths (h : Clock J seq) (X : Closed) :
    ∃ n, ∀ k, n ≤ k → ∀ Y, Path J X k Y → Wide J Y := by
  obtain ⟨n,w⟩ := allReach h X
  refine ⟨n,fun k l _ t => (pathWide t).mpr ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [plus]
  exact w.move (w.stays h i)

theorem noBound (h : Clock J seq) (n : Nat) :
    ∃ m, ∀ j, m ≤ j → ∀ k, k ≤ n → ∀ Y, Path J (base j) k Y → ¬ Wide J Y := by
  obtain ⟨m,a⟩ := unbounded h n
  exact ⟨m,fun j l k f _ t w => a j l k f ((pathWide t).mp w)⟩

theorem fixedAfter (h : Clock J seq) :
    Fixed (after (op J)) X ↔ Wide J X ∧ Fixed L X := by
  constructor
  · intro f
    have same (k : Nat) : Beta (it (after (op J)) k X) X := by
      induction k with
      | zero => exact .refl
      | succ _ u => exact (Beta.app .refl u).trans f
    obtain ⟨n,g⟩ := allPaths h X
    have w := (g n (by omega) _ (pathAfter J X n)).move (same n).symm
    exact ⟨w,(Beta.app .refl ((fixed h).mpr w).symm).trans ((afterApply _ _).symm.trans f)⟩
  · rintro ⟨w,f⟩
    exact (afterApply _ _).trans ((Beta.app .refl ((fixed h).mpr w)).trans f)

theorem turnHit (h : Clock J seq) (s : Slot X) {k : Nat}
    (e : Beta (run J k X) (L ·ₗ X)) : Fixed L X := by
  cases k with
  | zero => exact e.symm
  | succ k =>
    have p := (runCongr J (k+1) e).trans
      ((commRun s J _).trans ((Beta.app .refl e).trans s.turn.2))
    rw [← plus] at p
    have w := periodic h p
    exact e.symm.trans (w.stays h _)

theorem fixedSource (h : Clock J seq) (s : Slot X) :
    Fixed (after (op J)) (finish J X) ↔ Fixed L X := by
  rw [fixedAfter h]
  constructor
  · rintro ⟨_,f⟩
    have e := (project (recover ((swap _ _).symm.trans f)).1).1
    rcases kernel.mp e with ⟨i,d⟩ | ⟨i,d⟩
    · exact turnHit (k := i) h s ((runCongr J i s.turn.2.symm).trans
        ((commRun s.turn.1 J i).trans (.app .refl d)))
    exact turnHit h s d
  · intro e
    exact ⟨⟨_,s,.refl⟩,(commFinish s J).symm.trans (finishCongr J e)⟩

theorem allFixed (h : Clock J seq) :
    Fixed (after (op J)) Y ↔ ∃ a, Beta Y (finish J (enc a a)) := by
  have transfer {A B : Closed} (e : Beta A B) (p : Fixed (after (op J)) A) :
      Fixed (after (op J)) B := (Beta.app .refl e.symm).trans (p.trans e)
  constructor
  · intro p
    obtain ⟨X,s,e⟩ := ((fixedAfter h).mp p).1
    have f := (fixedSource h s).mp (transfer e p)
    obtain ⟨a,b,u⟩ := s
    have t := (recover ((swap _ _).symm.trans ((Beta.app .refl u.symm).trans (f.trans u)))).1
    exact ⟨a,e.trans (finishCongr J (u.trans (encCongr .refl t)))⟩
  · rintro ⟨a,e⟩
    exact transfer e.symm ((fixedSource h ⟨_,_,.refl⟩).mpr (fixedControl a))

theorem diagonalDistinct (J : Closed) {i j : Nat}
    (e : Beta (finish J (base i)) (finish J (base j))) : i = j :=
  separate J (project (recover e).1).1

/-- Freeze the test on both sides after taking a single step to a slot. -/
def freeze (J : Closed) : Closed := lam (enc
  (box (ren some (call J) ·ₗ (ren some (op J) ·ₗ var none)) (ren some (tick J)))
  (box (ren some (call J) ·ₗ (L ·ₗ (ren some (op J) ·ₗ var none))) (ren some (tick J))))

theorem applyFreeze (J X : Closed) : Beta (freeze J ·ₗ X) (finish J (step J X)) := by
  apply Beta.trans Beta.root
  rw [encSub,subBox,subBox]
  simp only [sub,cancel]
  exact finishCongr _ (applyOp J X)

theorem retract (h : Clock J seq) : Retracts (wide J) (freeze J) := by
  constructor
  · exact fun X => rangeWide.mpr ⟨_,slotStep _ _,applyFreeze _ _⟩
  · intro X w
    have t := rangeWide.mp w
    exact (applyFreeze J X).trans ((finishCongr _ (t.fixed h)).trans (t.finish h))

end FrontierResearch.FeedbackReturn.Count
