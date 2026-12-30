# fixed.lean

Historical Lean input for coordinator/a4-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
-- Can an arbitrary closed feedback solution escape the prescribed first
-- coordinate, or make decoding commute despite that coordinate moving?
import FrontierResearch.Injective
namespace A4Review
open FrontierResearch FrontierResearch.T
open FrontierResearch.Injective (box fst snd subBox boxCongr fstBox sndBox project)
local infixl:70 " ·ₗ " => T.app
def op (T Q : Closed) : Closed :=
  lam (box (ren some T ·ₗ fst (var none)) (ren some Q ·ₗ snd (var none)))
def gate (s : Closed) : Closed := lam (box (ren some (fst s)) (snd (var none)))
def comp (r F : Closed) : Closed := lam (ren some r ·ₗ (ren some F ·ₗ var none))

theorem opAt (T Q x : Closed) :
    Beta (op T Q ·ₗ x) (box (T ·ₗ fst x) (Q ·ₗ snd x)) := by
  apply Beta.trans Beta.root
  rw [subBox,sub,sub,cancel,cancel]
  exact .refl
theorem gateAt (s x : Closed) :
    Beta (gate s ·ₗ x) (box (fst s) (snd x)) := by
  apply Beta.trans Beta.root
  rw [subBox,cancel]
  exact .refl
theorem compAt (r F x : Closed) : Beta (comp r F ·ₗ x) (r ·ₗ (F ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact .refl

variable {T Q m k u : Closed}
theorem atPair (T Q m k : Closed) :
    Beta (op T Q ·ₗ box m k) (box (T ·ₗ m) (Q ·ₗ k)) :=
  (opAt _ _ _).trans (boxCongr (.app .refl (fstBox _ _)) (.app .refl (sndBox _ _)))
theorem reset (m k x : Closed) :
    Beta (gate (box m k) ·ₗ box x k) (box m k) :=
  (gateAt _ _).trans (boxCongr (fstBox _ _) (sndBox _ _))
theorem idem (s x : Closed) : Fixed (gate s) (gate s ·ₗ x) :=
  (gateAt _ _).trans ((boxCongr .refl
    ((Beta.app (gateAt s x) .refl).trans (sndBox _ _))).trans (gateAt _ _).symm)
theorem feedback (T Q m k u : Closed) :
    Beta (comp (gate (box m k)) (op T Q) ·ₗ u) (box m (Q ·ₗ snd u)) :=
  (compAt _ _ _).trans ((gateAt _ _).trans (boxCongr (fstBox _ _)
    ((Beta.app (opAt T Q u) .refl).trans (sndBox _ _))))
theorem allInputs (hk : Fixed Q k) (only : ∀ v, Fixed Q v → Beta v k) :
    Fixed (comp (gate (box m k)) (op T Q)) u ↔ Beta u (box m k) := by
  constructor
  · intro h
    have e := h.symm.trans (feedback _ _ _ _ _)
    have f : Fixed Q (snd u) := ((Beta.app e .refl).trans (sndBox _ _)).symm
    exact e.trans (boxCongr .refl (f.trans (only _ f)))
  · intro e
    have g : Beta (snd u) k := (Beta.app e .refl).trans (sndBox _ _)
    exact (feedback _ _ _ _ _).trans
      ((boxCongr .refl ((Beta.app .refl g).trans hk)).trans e.symm)

theorem fails (hk : Fixed Q k) (only : ∀ v, Fixed Q v → Beta v k)
    (moves : ¬ Fixed T m) (h : Fixed (comp (gate (box m k)) (op T Q)) u) :
    Fixed (gate (box m k)) u ∧
    ¬ Beta (gate (box m k) ·ₗ (gate (box m k) ·ₗ (op T Q ·ₗ u)))
      (op T Q ·ₗ (gate (box m k) ·ₗ u)) := by
  have e := (allInputs hk only).mp h
  have g : Beta (gate (box m k) ·ₗ u) (box m k) :=
    (Beta.app .refl e).trans (reset _ _ _)
  have f := (compAt _ _ _).symm.trans h
  refine ⟨g.trans e.symm, fun h' => moves ?_⟩
  have eq := (atPair T Q m k).symm.trans ((Beta.app .refl g.symm).trans
     (h'.symm.trans ((Beta.app .refl f).trans g)))
  exact (project eq).1

theorem noDecoder {r F d : Closed} {level : Closed → Prop}
    (empty : ∀ v, level v → ¬ Fixed F v)
    (land : ∀ v, Fixed (comp r F) v → level (d ·ₗ v)) :
    ¬ ∀ v, Fixed (comp r F) v → Beta (d ·ₗ (r ·ₗ (F ·ₗ v))) (F ·ₗ (d ·ₗ v)) := by
  intro commute
  have h := pointFixed (comp r F)
  exact empty _ (land _ h) ((commute _ h).symm.trans
    (Beta.app .refl ((compAt _ _ _).symm.trans h)))

#print axioms allInputs
#print axioms fails
#print axioms noDecoder
#check allInputs
#check fails
#check noDecoder
end A4Review

```
