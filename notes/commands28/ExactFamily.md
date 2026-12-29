# An exact classifier with a prescribed component · Lean input

28 December 2026 · [Reproduction](section-replay.md) · [Scope](sections.md)

The separate lifting argument is specialized and joined with the existential statement in [Together](Together.md).

SHA-256 `80d06b1a8f8883b73e4cf807c36631aa242fe593b72cd13a6ed5830f3245b474`

```lean
import FrontierResearch.ClosedChoices.Main

namespace J28Wrapped
open FrontierResearch FrontierResearch.T FrontierResearch.Histories
open FrontierResearch.ClosedChoices
open FrontierResearch.Injective (box fst snd fstBox sndBox boxCongr project)
open FrontierResearch.JointImages.Test
open FrontierResearch.JointImages.Block (Exact)
local infixl:70 " ·ₗ " => T.app

def readApply : Closed := lam (lam (var (some none) ·ₗ Factor.K ·ₗ var none))
def marker (F0 k : Closed) : Closed := box F0 k
def selector (f k : Closed) : Closed :=
  lam (ren some f ·ₗ box (var none) (ren some k))
def rowMap (C H z : Closed) : Closed :=
  lam (ren some (C ·ₗ H) ·ₗ box (ren some z) (var none))

def frameClass (J : Closed) : Closed :=
  lam (lam ((ren (Option.map some) (ren some J)) ·ₗ
    box
      (ren (Option.map some) (ren some base))
      (box (var (some none)) (var none))))
def cwrapFrame (F0 J : Closed) : Closed :=
  lam (lam (box
    (ren (Option.map some) (ren some F0))
    ((ren (Option.map some) (ren some (frameClass J))) ·ₗ
      var (some none) ·ₗ var none)))

theorem sub_closed (s : Empty → T Empty) (m : Closed) : sub s m = m := by
  have e : s = (var : Empty → T Empty) := by
    funext a
    exact nomatch a
  rw [e, subId]

theorem readApply_apply (w z : Closed) :
    Beta (readApply ·ₗ w ·ₗ z) (fst w ·ₗ z) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub, up, plug]
  rw [cancel]
  exact Beta.refl

theorem selector_apply (f k rho : Closed) :
    Beta (selector f k ·ₗ rho) (f ·ₗ box rho k) := by
  apply Beta.trans Beta.root
  simp only [sub, plug, Injective.subBox, cancel]
  exact Beta.refl

theorem rowMap_apply (C H z w : Closed) :
    Beta (rowMap C H z ·ₗ w) (C ·ₗ H ·ₗ box z w) := by
  apply Beta.trans Beta.root
  simp only [sub, plug, Injective.subBox, cancel]
  exact Beta.refl

theorem frameClass_apply (J h x : Closed) :
    Beta (frameClass J ·ₗ h ·ₗ x) (J ·ₗ raw base h x) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  rw [subSub]
  simp only [sub, up, plug, Injective.subBox]
  simp only [subRen]
  rw [sub_closed, sub_closed, sub_closed]
  exact Beta.refl

theorem cwrapFrame_apply (F0 J h x : Closed) :
    Beta (cwrapFrame F0 J ·ₗ h ·ₗ x)
      (box F0 (frameClass J ·ₗ h ·ₗ x)) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  rw [subSub]
  simp only [sub, up, plug, Injective.subBox]
  simp only [subRen]
  rw [sub_closed, sub_closed, sub_closed]
  exact Beta.refl

theorem frameClass_kernel (J : Closed) (hJ : Exact accept J)
    (h x h' x' : Closed) :
    Beta (frameClass J ·ₗ h ·ₗ x) (frameClass J ·ₗ h' ·ₗ x') ↔
      Beta (box h x) (box h' x') ∨ (Fixed h x ∧ Fixed h' x') := by
  have eout :
      Beta (frameClass J ·ₗ h ·ₗ x) (frameClass J ·ₗ h' ·ₗ x') ↔
        Beta (J ·ₗ raw base h x) (J ·ₗ raw base h' x') := by
    constructor
    · intro p
      exact (frameClass_apply J h x).symm.trans
        (p.trans (frameClass_apply J h' x'))
    · intro p
      exact (frameClass_apply J h x).trans
        (p.trans (frameClass_apply J h' x').symm)
  have rawEq :
      Beta (raw base h x) (raw base h' x') ↔
        Beta (box h x) (box h' x') := by
    unfold raw
    constructor
    · intro p
      exact (project p).2
    · intro p
      exact boxCongr .refl p
  have accEq (a b : Closed) :
      accept (raw base a b) ↔ Fixed a b := by
    rw [reads]
    constructor
    · intro p; exact p.1
    · intro p; exact ⟨p, always b⟩
  rw [eout, hJ]
  constructor
  · intro p
    rcases p with p | ⟨p,q⟩
    · exact .inl (rawEq.mp p)
    · exact .inr ⟨(accEq h x).mp p, (accEq h' x').mp q⟩
  · intro p
    rcases p with p | ⟨p,q⟩
    · exact .inl (rawEq.mpr p)
    · exact .inr ⟨(accEq h x).mpr p, (accEq h' x').mpr q⟩

theorem cwrapFrame_kernel (F0 J : Closed) (hJ : Exact accept J)
    (h x h' x' : Closed) :
    Beta (cwrapFrame F0 J ·ₗ h ·ₗ x)
      (cwrapFrame F0 J ·ₗ h' ·ₗ x') ↔
      Beta (box h x) (box h' x') ∨ (Fixed h x ∧ Fixed h' x') := by
  have eout :
      Beta (cwrapFrame F0 J ·ₗ h ·ₗ x)
        (cwrapFrame F0 J ·ₗ h' ·ₗ x') ↔
      Beta (frameClass J ·ₗ h ·ₗ x)
        (frameClass J ·ₗ h' ·ₗ x') := by
    constructor
    · intro p
      have q := (cwrapFrame_apply F0 J h x).symm.trans
        (p.trans (cwrapFrame_apply F0 J h' x'))
      exact (project q).2
    · intro p
      exact (cwrapFrame_apply F0 J h x).trans
        ((boxCongr (Beta.refl (m := F0)) p).trans
          (cwrapFrame_apply F0 J h' x').symm)
  rw [eout]
  exact frameClass_kernel J hJ h x h' x'

theorem cwrapFrame_marker (F0 J : Closed) :
    Beta (cwrapFrame F0 J ·ₗ ident ·ₗ ident)
      (marker F0 (J ·ₗ raw base ident ident)) := by
  exact (cwrapFrame_apply F0 J ident ident).trans
    (boxCongr .refl (frameClass_apply J ident ident))

theorem wrapped_obstruction (k : Closed) :
    ∃ F0 V z : Closed, Beta (V ·ₗ marker F0 k ·ₗ z) z ∧
      ¬ ∃ f : Closed, Beta (f ·ₗ marker F0 k) z ∧
        ∀ w : Closed, Beta (V ·ₗ w ·ₗ (f ·ₗ w)) (f ·ₗ w) := by
  obtain ⟨C,hInf,hDef,hAll⟩ := Main.pointwise
  obtain ⟨u,hu,hsep⟩ := hInf
  by_cases h0 : Beta (u 0) (Stages.Y ·ₗ C)
  · have h1 : ¬ Beta (u 1) (Stages.Y ·ₗ C) := by
      intro h
      have e : (0 : Nat) = 1 := hsep 0 1 (h0.trans h.symm)
      exact Nat.zero_ne_one e
    refine ⟨C,readApply,u 1,?_ ,?_⟩
    · have a := readApply_apply (marker C k) (u 1)
      have b := Beta.app (fstBox C k) (Beta.refl (m := u 1))
      exact a.trans (b.trans (hu 1))
    intro bad
    obtain ⟨f,fk,hf⟩ := bad
    let g := selector f k
    have hr : ∀ F : Closed, Repeats F (g ·ₗ F) := by
      intro F
      refine ⟨0,0,?_⟩
      have a := (hf (box F k)).symm.trans
        (readApply_apply (box F k) (f ·ₗ box F k))
      have b := Beta.app (fstBox F k)
        (Beta.refl (m := f ·ₗ box F k))
      have c := Beta.app (Beta.refl (m := F))
        (selector_apply f k F).symm
      simpa only [Injective.it, Nat.zero_add] using
        (selector_apply f k F).trans (a.trans (b.trans c))
    exact h1 (((selector_apply f k C).trans fk).symm.trans (hAll g hr))
  · refine ⟨C,readApply,u 0,?_ ,?_⟩
    · have a := readApply_apply (marker C k) (u 0)
      have b := Beta.app (fstBox C k) (Beta.refl (m := u 0))
      exact a.trans (b.trans (hu 0))
    intro bad
    obtain ⟨f,fk,hf⟩ := bad
    let g := selector f k
    have hr : ∀ F : Closed, Repeats F (g ·ₗ F) := by
      intro F
      refine ⟨0,0,?_⟩
      have a := (hf (box F k)).symm.trans
        (readApply_apply (box F k) (f ·ₗ box F k))
      have b := Beta.app (fstBox F k)
        (Beta.refl (m := f ·ₗ box F k))
      have c := Beta.app (Beta.refl (m := F))
        (selector_apply f k F).symm
      simpa only [Injective.it, Nat.zero_add] using
        (selector_apply f k F).trans (a.trans (b.trans c))
    exact h0 (((selector_apply f k C).trans fk).symm.trans (hAll g hr))

theorem wrapped_exact_example :
    ∃ F0 J V z C' : Closed,
      (∀ h x h' x', Beta (C' ·ₗ h ·ₗ x) (C' ·ₗ h' ·ₗ x') ↔
        Beta (box h x) (box h' x') ∨ (Fixed h x ∧ Fixed h' x')) ∧
      Beta (C' ·ₗ ident ·ₗ ident)
        (marker F0 (J ·ₗ raw base ident ident)) ∧
      Beta (V ·ₗ marker F0 (J ·ₗ raw base ident ident) ·ₗ z) z ∧
      ¬ ∃ f : Closed, Beta
          (f ·ₗ marker F0 (J ·ₗ raw base ident ident)) z ∧
        ∀ w : Closed, Beta
          (V ·ₗ w ·ₗ (f ·ₗ w)) (f ·ₗ w) := by
  obtain ⟨J,hJ⟩ := classifier
  obtain ⟨F0,V,z,hfix,hno⟩ :=
    wrapped_obstruction (J ·ₗ raw base ident ident)
  refine ⟨F0,J,V,z,cwrapFrame F0 J,?_,?_,hfix,?_⟩
  · intro h x h' x'
    exact cwrapFrame_kernel F0 J hJ h x h' x'
  · exact cwrapFrame_marker F0 J
  · exact hno

theorem lift_all
    (F0 C H : Closed)
    (hC : ∀ h x : Closed, ∃ q : Closed, Beta (C ·ₗ h ·ₗ x) (box F0 q))
    (hH : ∀ X : Closed, Beta (H ·ₗ X)
      (box (readApply ·ₗ (snd X) ·ₗ (fst X)) (C ·ₗ H ·ₗ X))) :
    ∀ z : Closed, Fixed F0 z → ∃ w : Closed, Fixed H (box z w) := by
  intro z hz
  let W := point (rowMap C H z)
  have wEq : Beta W (C ·ₗ H ·ₗ box z W) := by
    exact (pointFixed (rowMap C H z)).symm.trans (rowMap_apply C H z W)
  obtain ⟨q,cEq⟩ := hC H (box z W)
  have leftEq : Beta (fst W) F0 := by
    exact (Beta.app wEq (Beta.refl (m := Factor.K))).trans
      ((Beta.app cEq (Beta.refl (m := Factor.K))).trans
        (fstBox F0 q))
  have fstEq : Beta (fst (box z W)) z := fstBox z W
  have sndEq : Beta (snd (box z W)) W := sndBox z W
  have fstS : Beta (fst (snd (box z W))) F0 := by
    exact (Beta.app sndEq (Beta.refl (m := Factor.K))).trans leftEq
  have vEq : Beta
      (readApply ·ₗ snd (box z W) ·ₗ fst (box z W)) (F0 ·ₗ z) := by
    exact (readApply_apply _ _).trans
      ((Beta.app fstS (Beta.refl (m := fst (box z W)))).trans
        (Beta.app (Beta.refl (m := F0)) fstEq))
  have secondEq : Beta (C ·ₗ H ·ₗ box z W) W := wEq.symm
  refine ⟨W,?_⟩
  exact (hH (box z W)).trans
    ((boxCongr vEq secondEq).trans (boxCongr hz .refl))

theorem wrapped_lift_all (F0 J H : Closed)
    (hH : ∀ X : Closed, Beta (H ·ₗ X)
      (box (readApply ·ₗ (snd X) ·ₗ (fst X))
        (cwrapFrame F0 J ·ₗ H ·ₗ X))) :
    ∀ z : Closed, Fixed F0 z → ∃ w : Closed, Fixed H (box z w) :=
  lift_all F0 (cwrapFrame F0 J) H
    (fun h x => ⟨frameClass J ·ₗ h ·ₗ x, cwrapFrame_apply F0 J h x⟩) hH

#print axioms wrapped_exact_example
#print axioms wrapped_obstruction
#print axioms lift_all
#print axioms wrapped_lift_all
end J28Wrapped
```
