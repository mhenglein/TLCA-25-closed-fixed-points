import FrontierResearch.WideTest.Mixed
import FrontierResearch.LiteralReturn.Escapes

/-! A reversal passing every asymmetry conclusion even without a hit.
    The original literal list has exact labels but misses all its escapes. -/
namespace FrontierResearch.WideTest.Limit
open T Factor Slots Projection SwapLabels Stages LiteralReturn
open Injective (box it)
open FeedbackReturn.General (power powerApply Acts Reaches)
open FeedbackReturn.Cutoff (FixPair powersAnchor)
open CycleInputs (Guard testInput)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Stages.Data} {X Z : Closed}

/-- Comparing the two output slots compares tags 1 and 2. The first
    tag cannot leave by the direct equality case in readTag. -/
theorem fromSymmetry (s : Script c) (f : Fixed L (candidate c ·ₗ X)) :
    InRange (op c 0) X := by
  have e := candidateApply c X
  have t := recover ((swap _ _).symm.trans
    ((Beta.app .refl e.symm).trans (f.trans e)))
  obtain ⟨_,l,r⟩ := churchRosser.mp t.1
  have ne : box X (witness 1) ≠ box X (witness 2) :=
    fun h => witnessNe (i := 1) (j := 2) (by decide)
      (by rw [(separateBox h).2]; exact .refl)
  rcases readTag s (by decide) ne l r with ⟨u,_⟩ | ⟨a,b,_,p,q,_⟩
  · cases u
  · exact rangeIff.mpr ⟨_,_,p.sound.trans (q.sound.symm.trans (outs c a b).symm)⟩

theorem symmetric (s : Script c) (g : Covers c) (k : Nat) :
    Fixed L (it (candidate c) (k+1) X) ↔ InRange (op c 0) X ∧ Fixed L X := by
  have step (Y : Closed) (f : Fixed L (candidate c ·ₗ Y)) :
      InRange (op c 0) Y ∧ Fixed L Y := by
    have m := fromSymmetry s f
    have e := onData g m
    exact ⟨m,e.symm.trans (f.symm.trans ((Beta.app .refl e).trans (involution m).2))⟩
  constructor
  · induction k with
    | zero => exact step X
    | succ k ih => exact fun f => ih (step _ f).2
  · rintro ⟨m,f⟩
    have p : Fixed (candidate c) X := (onData g m).trans f
    have q := Injective.times (m := 1) p (k+1)
    rw [Nat.one_mul] at q
    exact (Beta.app .refl q).trans (f.trans q.symm)

theorem acts (g : Covers c) : Acts (op c 0) (candidate c) true :=
  fun _ m => onData g m

/-- No hypothesis of a hit at any test input. -/
theorem everyFamily (s : Script c) (g : Covers c) (z : Guard 1 (op c 0) Z)
    {a b : Fin 2} (d : a ≠ b) (k : Nat) (K u v : Closed)
    (p : Beta (it (candidate c) (k+1) (K ·ₗ u)) (pointAt (op c 0) a))
    (q : Beta (it (candidate c) (k+1) (K ·ₗ v)) (pointAt (op c 0) b)) :
    ¬ Fixed L (it (candidate c) (k+1) (K ·ₗ Z)) := by
  intro f
  have m := ((symmetric s g k).mp f).1
  have t := FeedbackReturn.General.advanceRange (acts g) (k := 0) (m := k+1)
    (X := K ·ₗ Z) m (Nat.zero_le _)
  obtain ⟨w,h⟩ := t
  let G := power (candidate c) (k+1)
  have e := powerApply (candidate c) (K ·ₗ Z) (k+1)
  exact Two.impossible (kernel s g) z d (K ·ₗ Z) (K ·ₗ Z) G K u v w .refl
    ⟨e.trans h,.refl,(powerApply _ _ _).trans p,(powerApply _ _ _).trans q,
      (Beta.app .refl e).trans (f.trans e.symm)⟩

theorem mixed (s : Script c) (g : Covers c) (z : Guard 1 (op c 0) Z)
    {a b : Fin 2} (d : a ≠ b) (k i : Nat) (K : Closed)
    (p : FixPair (op c 0) K a b) :
    ¬ Fixed L (it (candidate c) (k+1) (K ·ₗ testInput (op c 0) Z i)) := by
  let F := Mixed.family (op c 0) i
  obtain ⟨u,h⟩ := Mixed.covers (op c 0) i a
  obtain ⟨v,j⟩ := Mixed.covers (op c 0) i b
  let M := ZeroReturn.Probes.compose K F
  have hit (r : Fin 2) (t : Closed) (e : Beta (F ·ₗ t) (pointAt (op c 0) r))
      (f : Fixed K (pointAt (op c 0) r)) :
      Beta (it (candidate c) (k+1) (M ·ₗ t)) (pointAt (op c 0) r) := by
    have eq := (ZeroReturn.Probes.comp K F t).trans ((Beta.app .refl e).trans f)
    exact (powerApply _ _ _).symm.trans
      ((Beta.app .refl eq).trans (powersAnchor (kernel s g) (acts g) r (k+1)))
  have e := Injective.itCongr (Beta.refl (m := candidate c)) (k+1)
    ((ZeroReturn.Probes.comp K F Z).trans (Beta.app .refl (Mixed.atZ _ _ _)))
  exact fun f => everyFamily s g z d k M u v (hit a u h p.1) (hit b v j p.2)
    ((Beta.app .refl e).trans (f.trans e.symm))

theorem reflectsEntry (s : Script c) (k : Nat)
    (w : InRange (op c 0) (it (candidate c) k X)) : InRange (op c 0) X := by
  induction k with
  | zero => exact w
  | succ k ih =>
    obtain ⟨a,b,t⟩ := rangeIff.mp w
    have m := (recover ((candidateApply c _).symm.trans t)).2
    exact ih (offImage s ((applyOp c 1 _).trans m))

theorem noEntry (s : Script c) : ¬ Reaches (op c 0) (candidate c) := by
  intro h
  obtain ⟨k,e⟩ := h (escape c 0)
  have p := Injective.times (m := 1) (fixedEscape c 0) k
  rw [Nat.one_mul] at p
  exact outside s 0 (e.transport p.symm)

end FrontierResearch.WideTest.Limit
