import FrontierResearch.FeedbackReturn.Orbit

/-! Data, commuting on slots, and the exact clock hypothesis. -/
namespace FrontierResearch.FeedbackReturn.Range
open T Factor Slots Projection SwapLabels Orbit
local infixl:70 " ·ₗ " => T.app

open Injective (box boxCongr subBox fst snd fstBox sndBox project)
variable {J X Y Z a b : Closed} {seq : Nat → Closed}

def Slot (X : Closed) := ∃ a b, Beta X (enc a b)
def tick (J : Closed) := J ·ₗ ident
def labelAt (J X : Closed) := box (call J ·ₗ X) (tick J)
def finish (J X : Closed) := enc (labelAt J X) (labelAt J (L ·ₗ X))
def Wide (J Y : Closed) := ∃ X, Slot X ∧ Beta Y (finish J X)

def wide (J : Closed) : Closed := lam (box
  (ren some (call J) ·ₗ enc (fst (var none)) (snd (var none))) (ren some (tick J)))
def op (J : Closed) : Closed := lam (step (ren some J) (var none))

theorem applyWide (J a b : Closed) :
    Beta (label (wide J) a b) (labelAt J (enc a b)) := by
  apply Beta.trans Beta.root
  rw [subBox,sub,cancel,cancel,encSub]
  exact boxCongr (.app .refl (encCongr (fstBox a b) (sndBox a b))) .refl

theorem applyOp (J X : Closed) : Beta (op J ·ₗ X) (step J X) := by
  apply Beta.trans Beta.root
  rw [step,stateSub,cancel]
  simp only [call,half,sub,blockSub,BohmSeed.shift,cancel]
  exact .refl

theorem labelCongr (J : Closed) (e : Beta X Y) :
    Beta (labelAt J X) (labelAt J Y) :=
  boxCongr (.app .refl e) .refl

theorem finishCongr (J : Closed) (e : Beta X Y) :
    Beta (finish J X) (finish J Y) :=
  encCongr (labelCongr J e) (labelCongr J (.app .refl e))

theorem onPair (J a b : Closed) : Beta (out (wide J) a b) (finish J (enc a b)) :=
  encCongr (applyWide _ _ _) ((applyWide _ _ _).trans (labelCongr J (swap _ _).symm))

theorem rangeWide : InRange (wide J) Y ↔ Wide J Y := by
  rw [rangeIff]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨_,⟨a,b,.refl⟩,e.trans (onPair _ _ _)⟩
  · rintro ⟨_,⟨a,b,f⟩,e⟩
    exact ⟨a,b,e.trans ((finishCongr J f).trans (onPair _ _ _).symm)⟩

theorem slotStep (J X : Closed) : Slot (step J X) := ⟨_,_,.refl⟩
theorem slotRun (s : Slot X) (J : Closed) (i : Nat) : Slot (run J i X) := by
  cases i
  · exact s
  · exact slotStep _ _

theorem Slot.turn (s : Slot X) : Slot (L ·ₗ X) ∧ Beta (L ·ₗ (L ·ₗ X)) X := by
  obtain ⟨a,b,e⟩ := s
  have t := (Beta.app (Beta.refl (m := L)) e).trans (swap _ _)
  exact ⟨⟨_,_,t⟩,(Beta.app .refl t).trans ((swap _ _).trans e.symm)⟩

theorem comm (s : Slot X) (J : Closed) : Beta (step J (L ·ₗ X)) (L ·ₗ step J X) :=
  (encCongr .refl (boxCongr (.app .refl s.turn.2) (.app .refl s.turn.2))).trans (swap _ _).symm

theorem commRun (s : Slot X) (J : Closed) (n : Nat) :
    Beta (run J n (L ·ₗ X)) (L ·ₗ run J n X) := by
  induction n with
  | zero => exact .refl
  | succ i h => exact (stepCongr _ h).trans (comm (slotRun s J i) J)

theorem commFinish (s : Slot X) (J : Closed) :
    Beta (finish J (L ·ₗ X)) (L ·ₗ finish J X) :=
  (encCongr .refl (labelCongr J s.turn.2)).trans (swap _ _).symm

theorem stable (s : Slot X) (J : Closed) (n : Nat) :
    Beta (finish J X) (finish J (run J n X)) :=
  encCongr (boxCongr (advances _ _ _).sound .refl)
    (boxCongr ((advances _ _ n).sound.trans (.app .refl (commRun s J n))) .refl)

def Due (J : Closed) (seq : Nat → Closed) (X : Closed) :=
  ∃ i, Beta X (run J (i+1) (seq i)) ∨ Beta X (L ·ₗ run J (i+1) (seq i))

/-- An effective witness is supplied separately by a single enumerable block.
    No tail injectivity of the test and no decidable membership are premises. -/
structure Clock (J : Closed) (seq : Nat → Closed) : Prop where
  covers : ∀ X, Slot X → ∃ i, Beta X (seq i)
  hit : ∀ X, Beta (J ·ₗ X) (tick J) ↔ Beta X ident ∨ Wide J X ∨ Due J seq X

theorem scheduled (h : Clock J seq) (i : Nat) :
    Beta (run J (i+2) (seq i)) (finish J (run J (i+1) (seq i))) :=
  encCongr (boxCongr .refl ((h.hit _).mpr (.inr (.inr ⟨i,.inl .refl⟩))))
    (boxCongr .refl ((h.hit _).mpr (.inr (.inr ⟨i,.inr .refl⟩))))

theorem reaches (h : Clock J seq) (s : Slot X) :
    ∃ n, Beta (run J n X) (finish J X) := by
  obtain ⟨i,e⟩ := h.covers X s
  exact ⟨i+2,(runCongr J _ e).trans ((scheduled h i).trans
    ((finishCongr J (runCongr J (i+1) e.symm)).trans (stable s J _).symm))⟩

theorem allReach (h : Clock J seq) (X : Closed) : ∃ n, Wide J (run J n X) := by
  obtain ⟨i,e⟩ := reaches h (slotStep J X)
  exact ⟨i+1,_,slotStep J X,(tailEq J X i).symm ▸ e⟩

theorem Wide.move (w : Wide J X) (e : Beta Y X) : Wide J Y :=
  rangeWide.mp ((rangeWide.mpr w).transport e)

theorem Wide.turn (w : Wide J X) : Wide J (L ·ₗ X) :=
  rangeWide.mp (involution (rangeWide.mpr w)).1

theorem Wide.slot (w : Wide J X) : Slot X := by
  obtain ⟨_,_,f⟩ := w
  exact ⟨_,_,f⟩

theorem Wide.finish (w : Wide J X) (h : Clock J seq) : Beta (Range.finish J X) X := by
  obtain ⟨Y,s,e⟩ := w
  obtain ⟨i,t⟩ := reaches h s
  exact (finishCongr _ (e.trans t.symm)).trans ((stable s J i).symm.trans e.symm)

theorem Wide.fixed (w : Wide J X) (h : Clock J seq) : Beta (step J X) X :=
  (encCongr (boxCongr .refl ((h.hit _).mpr (.inr (.inl w))))
    (boxCongr .refl ((h.hit _).mpr (.inr (.inl w.turn))))).trans (w.finish h)

theorem Wide.stays (w : Wide J X) (h : Clock J seq) (n : Nat) : Beta (run J n X) X := by
  induction n with
  | zero => exact .refl
  | succ _ e => exact (stepCongr _ e).trans (w.fixed h)

theorem fixed (h : Clock J seq) : Fixed (op J) X ↔ Wide J X := by
  constructor
  · intro f
    have b : Beta (step J X) X := (applyOp _ _).symm.trans f
    have k (i : Nat) : Beta (run J i X) X := by
      induction i with
      | zero => exact .refl
      | succ _ e => exact (stepCongr _ e).trans b
    obtain ⟨i,e⟩ := allReach h X
    exact e.move (k i).symm
  exact fun w => (applyOp _ _).trans (w.fixed h)

end FrontierResearch.FeedbackReturn.Range
