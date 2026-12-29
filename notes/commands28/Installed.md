# All lifts with restricted selection · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

After [Simultaneous](Simultaneous.md) and [Together](Together.md). See the [installation](restricted.md) and the [review](../../reviews/commands28/restricted.md).

SHA-256 `8cbdfb11158d1757a867da2de0f6b0159380a40a4e2e74b7d3ad7429ff299e08`

```lean
namespace FrontierResearch.CrossSeed.Install
open T Factor J28Wrapped
open Injective (box fst snd fstBox sndBox boxCongr project it)
open JointImages.Test (classifier accept)
open JointImages.Block (Exact)
open OpenLabels.Wait (Zero slotZero)
open ZeroReturn.Sequence (cancelBoth)
open Data Data.E
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false
variable {J h x g y u a z t : Closed}

def ExactFrames (J : Closed) := ∀ h x g y,
  Beta (J ·ₗ h ·ₗ x) (J ·ₗ g ·ₗ y) ↔ Beta (box h x) (box g y) ∨ (Fixed h x ∧ Fixed g y)

def pairOp : Closed := lam (lam (box (var (some none)) (var none)))
theorem pairEq (x y : Closed) : Beta (pairOp ·ₗ x ·ₗ y) (box x y) := by
  apply Beta.trans (Beta.app .root .refl)
  apply Beta.trans .root
  simp only [sub, Injective.subBox, up, plug, cancel]
  exact .refl

def mark (J h x : Closed) := omegaTerm ·ₗ (J ·ₗ h ·ₗ x)
def key (J : Closed) := mark J ident ident
def target (J : Closed) := box (key J) (key J)
def check (J h x : Closed) := mark J (const (snd (h ·ₗ x))) (snd x)
def payload (J h x : Closed) := box (check J h x) (mark J h x)

def wrapper (J : Closed) :=
  let r := c (const I)
  c pairOp ⬝ (c omegaTerm ⬝
    (c J ⬝ (c K ⬝ (v 1 ⬝ v 0 ⬝ r)) ⬝ (v 0 ⬝ r))) ⬝
    (c omegaTerm ⬝ (c J ⬝ v 1 ⬝ v 0))

def C (J : Closed) := fn2 (wrapper J)
def H (J : Closed) := install (C J) readApply

theorem emit (J h x : Closed) : Beta (C J ·ₗ h ·ₗ x) (payload J h x) := by
  have e : Beta (K ·ₗ snd (h ·ₗ x)) (const (snd (h ·ₗ x))) := .root
  have g : Beta (omegaTerm ·ₗ (J ·ₗ (K ·ₗ snd (h ·ₗ x)) ·ₗ snd x)) (check J h x) :=
    .app .refl (.app (.app .refl e) .refl)
  exact (use2 (wrapper J) h x).trans
    ((Beta.app (Beta.app .refl g) .refl).trans (pairEq _ (mark J h x)))

theorem inert : Zero omegaTerm := ClosedChoices.Peel.inert
theorem markZero (J h x : Closed) : Zero (mark J h x) := slotZero inert _
theorem checkZero (J h x : Closed) : Zero (check J h x) := markZero _ _ _

theorem marker (m : ExactFrames J) :
    Beta (mark J h x) (key J) ↔ Fixed h x := by
  constructor
  · intro e
    rcases (m _ _ _ _).mp (cancelBoth inert inert e).2 with p | a
    · obtain ⟨l,r⟩ := project p
      exact (Spectrum.fixedCongr l r).mpr (identFixed _)
    · exact a.1
  · intro p
    exact .app .refl ((m _ _ _ _).mpr (.inr ⟨p,identFixed _⟩))

theorem projection (m : ExactFrames J) :
    Beta (check J h x) (key J) ↔ Beta (snd (h ·ₗ x)) (snd x) := by
  rw [check, marker m]
  exact ⟨fun p => (constApply _ _).symm.trans p,fun p => (constApply _ _).trans p⟩

theorem output (m : ExactFrames J) (p : Fixed h x) :
    Beta (C J ·ₗ h ·ₗ x) (target J) :=
  (emit J h x).trans (boxCongr ((projection m).mpr (.app p .refl)) ((marker m).mpr p))

theorem exactC (m : ExactFrames J) : ExactFrames (C J) := by
  intro h x g y
  constructor
  · intro p
    have d := (emit J h x).symm.trans (p.trans (emit J g y))
    exact (m _ _ _ _).mp (cancelBoth inert inert (project d).2).2
  · rintro (e|⟨p,q⟩)
    · obtain ⟨d,r⟩ := project e
      exact .app (.app .refl d) r
    · exact (output m p).trans (output m q).symm

#print axioms emit
#print axioms projection
#print axioms exactC
end FrontierResearch.CrossSeed.Install

namespace FrontierResearch.CrossSeed.Install
open T Factor J28Wrapped
open Injective (box fst snd fstBox sndBox boxCongr project it)
open JointImages.Test (classifier accept)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {J z x t s : Closed}

theorem leftEquation (J z t : Closed) :
    Beta (H J ·ₗ box z t) (box (fst t ·ₗ z) (C J ·ₗ H J ·ₗ box z t)) :=
  (installLaw (C J) readApply _).trans
    (boxCongr ((readApply_apply _ _).trans (.app (.app (sndBox z t) .refl) (fstBox z t))) .refl)

theorem secondTest (m : ExactFrames J) :
    Beta (check J (H J) (box z t)) (key J) ↔ Beta (C J ·ₗ H J ·ₗ box z t) t := by
  have d : Beta (snd (H J ·ₗ box z t)) (C J ·ₗ H J ·ₗ box z t) :=
    (Beta.app (leftEquation J z t) .refl).trans (sndBox _ _)
  rw [projection m]
  exact ⟨fun p => d.symm.trans (p.trans (sndBox z t)),
    fun p => d.trans (p.trans (sndBox z t).symm)⟩

theorem forced (m : ExactFrames J) (old : Fixed (key J) z)
    (w : Beta (C J ·ₗ H J ·ₗ box z t) t) :
    Fixed (H J) (box z t) ∧ Beta t (target J) := by
  have f : Beta (fst t) (key J) := (Beta.app w.symm .refl).trans
    ((Beta.app (emit J _ _) .refl).trans
      ((fstBox _ _).trans ((secondTest m).mpr w)))
  have b : Fixed (H J) (box z t) :=
    (leftEquation J z t).trans (boxCongr ((Beta.app f .refl).trans old) w)
  exact ⟨b,w.symm.trans (output m b)⟩

theorem lift (m : ExactFrames J) (old : Fixed (key J) z) :
    Fixed (H J) (box z (target J)) := by
  let g := rowMap (C J) (H J) z
  have w : Beta (C J ·ₗ H J ·ₗ box z (point g)) (point g) :=
    (rowMap_apply _ _ _ _).symm.trans (pointFixed g)
  obtain ⟨f,e⟩ := forced m old w
  exact (Spectrum.fixedCongr .refl (boxCongr .refl e)).mp f

theorem sharp (m : ExactFrames J) (old : Fixed (key J) z) :
    Beta (check J (H J) (box z t)) (key J) ↔ Beta t (target J) := by
  rw [secondTest m]
  refine ⟨fun p => (forced m old p).2,fun e => ?_⟩
  have f : Fixed (H J) (box z t) :=
    (Spectrum.fixedCongr .refl (boxCongr .refl e)).mpr (lift m old)
  exact (output m f).trans e.symm

theorem allPoints (m : ExactFrames J) (x : Closed) :
    Fixed (H J) x ↔ ∃ z, Fixed (key J) z ∧ Beta x (box z (target J)) := by
  constructor
  · intro p
    have e := (installLaw (C J) readApply x).symm.trans p
    have l := (fstBox _ _).symm.trans (Beta.app e .refl)
    have r := ((sndBox _ _).symm.trans (Beta.app e .refl)).symm.trans (output m p)
    have f : Beta (fst (snd x)) (key J) :=
      (Beta.app r .refl).trans (fstBox _ _)
    refine ⟨fst x,?_,e.symm.trans (boxCongr l (output m p))⟩
    exact (Beta.app f.symm .refl).trans ((readApply_apply _ _).symm.trans l)
  · rintro ⟨z,h,b⟩
    exact (Spectrum.fixedCongr .refl b).mpr (lift m h)

#print axioms forced
#print axioms sharp
#print axioms allPoints
end FrontierResearch.CrossSeed.Install

namespace FrontierResearch.CrossSeed.Install
open T Factor J28Wrapped
open Injective (box fst snd fstBox sndBox boxCongr project it itCongr)
open JointImages.Test (classifier)
open OpenLabels.Wait (Zero finalArg)
open ZeroReturn.Sequence (cancelBoth)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {J z x t s : Closed} {i : Nat}

theorem distinct (J : Closed) : ¬ Fixed (key J) (key J) := by
  intro p
  have b : Beta (key J) omegaTerm := (cancelBoth (markZero J ident ident) inert p).1
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  rw [Bohm.omegaRigid.eq r] at l
  obtain ⟨_,_,e,w,_⟩ := finalArg inert l
  rw [Bohm.omegaRigid.eq w] at e
  cases (T.app.inj e).1

theorem other (m : ExactFrames J) :
    ¬ Beta (C J ·ₗ H J ·ₗ omegaTerm) (target J) := by
  intro p
  have e := (emit J _ _).symm.trans p
  have f : Fixed (H J) omegaTerm := (marker m).mp (project e).2
  obtain ⟨_,_,b⟩ := (allPoints m _).mp f
  exact stays inert b _ .refl

def receiver (J z t : Closed) := C J ·ₗ H J ·ₗ box z t

def Limit (J z : Closed) := ∀ s : Closed, Beta (s ·ₗ target J) z →
  ∃ n, ∀ t y : Closed, Beta (s ·ₗ receiver J z t) (it (fst (receiver J z t)) (n+1) y) →
    Beta t (target J)

theorem limited (m : ExactFrames J) (i : Nat) : Limit J (value (key J) i) := by
  intro s p
  have u : Zero (key J) := markZero _ _ _
  have ok : Batch.Allowed (value (key J) i) (key J) :=
    ⟨u,fun h => distinct J ((Spectrum.fixedCongr .refl h).mp (solves _ _))⟩
  obtain ⟨n,d⟩ := Batch.pairCost u ok ok p
  let z := value (key J) i
  refine ⟨n, ?_⟩
  intro t y e
  let a := check J (H J) (box z t)
  let b := mark J (H J) (box z t)
  have f : Beta (receiver J z t) (box a b) := emit _ _ _
  have l : Beta (fst (receiver J z t)) a := (Beta.app f .refl).trans (fstBox _ _)
  have r : Beta (s ·ₗ box a b) (it a (n+1) y) :=
    (Beta.app .refl f.symm).trans (e.trans (itCongr l _ .refl))
  have g : Beta (key J) a :=
    d a b a y (checkZero _ _ _) (markZero _ _ _) (checkZero _ _ _) r
  exact (sharp m (solves _ i)).mp g.symm

theorem exclude (d : Limit J z) (p : Beta (s ·ₗ target J) z)
    (c : Fixed (readApply ·ₗ receiver J z t) (s ·ₗ receiver J z t)) :
    Beta t (target J) := by
  obtain ⟨n,e⟩ := d s p
  have h : Fixed (fst (receiver J z t)) (s ·ₗ receiver J z t) :=
    (readApply_apply _ _).symm.trans c
  exact e t _ (Tail.fixedIter h _).symm

theorem actual :
    ∃ J : Closed, ExactFrames (C J) ∧ Beta (C J ·ₗ ident ·ₗ ident) (target J) ∧
      (∀ X, Beta (H J ·ₗ X) (stepFrame (C J) readApply (H J) X)) ∧
      (∀ z, Fixed (readApply ·ₗ target J) z ↔ Fixed (key J) z) ∧
      (∀ X, Fixed (H J) X ↔ ∃ z, Fixed (key J) z ∧ Beta X (box z (target J))) ∧
      ¬ Beta (C J ·ₗ H J ·ₗ omegaTerm) (target J) ∧
      ∃ a : Nat → Closed, (∀ i j, Beta (a i) (a j) → i = j) ∧
        ∀ i, Fixed (key J) (a i) ∧ Fixed (H J) (box (a i) (target J)) ∧ Limit J (a i) := by
  obtain ⟨G,hG⟩ := classifier
  let J := frameClass G
  have m : ExactFrames J := frameClass_kernel G hG
  refine ⟨J,exactC m,output m (identFixed _),installLaw _ _,?_,allPoints m,other m,
    value (key J),fun _ _ h => inject (markZero J ident ident) h,
    fun i => ⟨solves _ _,lift m (solves _ _),limited m i⟩⟩
  intro z
  have e : Beta (readApply ·ₗ target J ·ₗ z) (key J ·ₗ z) :=
    (readApply_apply _ _).trans (Beta.app (fstBox _ _) .refl)
  exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩

#print axioms limited
#print axioms exclude
#print axioms actual
end FrontierResearch.CrossSeed.Install
```
