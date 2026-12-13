import FrontierResearch.GeneralReturn.Tests

/-! Syntax checks for the two alternatives in the adaptive argument.
    No assumption about the behavior of a totalizer on divergence. -/
namespace FrontierResearch.GeneralReturn.Anchors
open T Slots Factor SwapLabels TwoClasses.Return TwoClasses.Range
open Injective (box fst snd fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
variable {W H X Y Z a b c d : Closed}

theorem tagEq (i : Nat) : (BohmSeed.tag i : Closed) = witness i := rfl

def Inert (W : Closed) : Prop := ∀ u, ¬ Red W (lam u)

theorem keep (z : Inert W) (r : Red (W ·ₗ X) Z) :
    ∃ m t, Z = m ·ₗ t ∧ Red W m ∧ Red X t := by
  generalize e : W ·ₗ X = k at r
  induction r generalizing W X with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | step p _ ih =>
    cases e
    cases p with
    | root => exact (z _ .refl).elim
    | app l r =>
      obtain ⟨_,_,w,j,k⟩ := ih (fun _ t => z _ (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step r k⟩

theorem noSlot (z : Inert W) (s : ∀ x y, ¬ Beta X (box x y)) :
    ¬ Beta (W ·ₗ X) (pairSlot H a b) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl,_,j⟩ := keep z l
  obtain ⟨_,_,k,t⟩ := last r
  obtain ⟨_,rfl⟩ := T.app.inj k
  rcases t with t | ⟨_,_,w,t⟩
  · exact s _ _ (j.sound.trans t.sound.symm)
  exact s _ _ (j.sound.trans (t.sound.symm.trans (w.symm.trans (flipStep _ _ _))))

theorem selector {v : T (Option (Option Empty))} (a b : Closed) :
    ¬ Beta (lam (lam v)) (box a b) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,t⟩ := Shorten.binder l
  obtain ⟨_,z,w⟩ := Shorten.binder r
  cases T.lam.inj z
  obtain ⟨_,j,_⟩ := Shorten.binder t
  obtain ⟨_,_,k,_,_⟩ := Payload.aRed w
  cases j.symm.trans k

theorem outsideBoth (z : Inert W) :
    ¬ Beta (enc (fst W) (snd W)) (showPair H a b) ∧
    ¬ Beta (enc (snd W) (fst W)) (showPair H a b) := by
  constructor
  · exact fun e => noSlot z (selector (v := var (some none))) (recover e).1
  · exact fun e => noSlot z (selector (v := var none)) (recover e).1

theorem omegaControlBoth (H a b : Closed) :
    ¬ Beta (enc (fst omegaTerm) (snd omegaTerm)) (showPair H a b) ∧
    ¬ Beta (enc (snd omegaTerm) (fst omegaTerm)) (showPair H a b) := by
  apply outsideBoth
  intro u r
  cases omegaControl.2.1 _ r

/-- When W returns a pair, both simultaneous orientations convert. -/
theorem both (e : Beta W (box a b)) :
    Beta (enc (fst W) (snd W)) (enc a b) ∧
    Beta (enc (snd W) (fst W)) (enc b a) := by
  have l : Beta (fst W) a := (Beta.app e .refl).trans (fstBox a b)
  have r : Beta (snd W) b := (Beta.app e .refl).trans (sndBox a b)
  exact ⟨encCongr l r,encCongr r l⟩

/-- The incompatible pair used in the classifier-independent test. -/
theorem wrongPair {C : Closed} (r : Realizes 1 C) :
    ¬ Projection.InRange C (enc (rep C (0 : Fin 2)) (rep C (1 : Fin 2))) := by
  intro h
  obtain ⟨u,v,e⟩ := Projection.rangeIff.mp h
  have l := (recover e).1
  have w : Beta (rep C (0 : Fin 2)) (rep C (1 : Fin 2)) :=
    (SwapLabels.reverse (a := witness 0) (b := witness 0) (d := u) (e := v) r l).trans
      (recover e).2.symm
  exact (by decide : (0 : Fin 2) ≠ 1) (distinct r w)

end FrontierResearch.GeneralReturn.Anchors
