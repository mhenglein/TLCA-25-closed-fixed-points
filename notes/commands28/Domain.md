# Restriction to a classifier image · Lean input

28 December 2026 · [Reproduction](section-replay.md) · [Scope](sections.md)

Independent instantiation for the accepted packet classifier. The last implication tests an extra premise for a variant storing the parameter. See the [limits](../../reviews/commands28/sections.md).

SHA-256 `7ac16276a97f22ceea7584b770965c5b7b801ac11736656004a6ba072d9fb8ec`

```lean
import FrontierResearch.Injective
import FrontierResearch.JointImages.Test

namespace RestrictedImage
open FrontierResearch T Factor Injective
open FrontierResearch.JointImages.Test
open FrontierResearch.JointImages.Block (Exact)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {V f k C : Closed}

/- Actual lambda terms modulo beta.  `box` is the Church pair and `const` is
   the K-constant used by the proposed V0 test. -/

def V0 (C : Closed) : Closed :=
  lam (lam (ren some (ren some C) ·ₗ
    box (const (var (some none))) (var none)))

theorem V0Apply (C w z : Closed) :
    Beta (V0 C ·ₗ w ·ₗ z) (C ·ₗ box (const w) z) := by
  unfold V0
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  simp only [sub, subBox, up, plug, BohmSeed.shift, cancel, const]
  exact .refl

def Collapse (C k : Closed) :=
  ∀ h x, Fixed h x → Beta (C ·ₗ box h x) k

def Image (C : Closed) (t : Closed) : Prop :=
  ∃ h x, Beta (C ·ₗ box h x) t

/- A diagonal point for the proposed section.  This is a genuine closed
   lambda term, not a polynomial or a meta-level function. -/
def nextChoice (V f : Closed) := lam
  (ren some V ·ₗ var none ·ₗ (ren some f ·ₗ var none))

theorem diagonalRestricted (dom : Closed → Prop)
    (into : ∀ t z x, Beta (V ·ₗ t ·ₗ z) x → dom x)
    (only : ∀ t, Fixed (V ·ₗ t) t → Beta t k)
    (s : ∀ t, dom t → Fixed (V ·ₗ t) (f ·ₗ t)) :
    Beta (f ·ₗ k) k := by
  let g := nextChoice V f
  let t := point g
  have u : Beta (g ·ₗ t) (V ·ₗ t ·ₗ (f ·ₗ t)) := by
    refine Beta.trans Beta.root ?_
    simp only [sub, plug, cancel]
    exact .refl
  have e := u.symm.trans (pointFixed g)
  have d := s _ (into _ _ _ e)
  have a : Beta (f ·ₗ t) t := d.symm.trans e
  have et := only t ((Beta.app .refl a.symm).trans e)
  exact (Beta.app .refl et).symm.trans (a.trans et)

/- Main result: the restriction to `Image C` does not evade the diagonal
   marker constraint for V0.  Every image-restricted section has value k at k. -/
theorem imageSectionForcesMarker {C k f : Closed}
    (collapse : Collapse C k)
    (s : ∀ t, Image C t → Fixed (V0 C ·ₗ t) (f ·ₗ t)) :
    Beta (f ·ₗ k) k := by
  apply diagonalRestricted (V := V0 C) (f := f) (k := k) (dom := Image C)
  · intro t z x e
    exact ⟨const t, z, (V0Apply C t z).symm.trans e⟩
  · intro t p
    exact p.symm.trans ((V0Apply C t t).trans
      (collapse (const t) t (constApply t t)))
  · exact s

/- A concrete control: the pointwise selector exists globally for V0, so the
   result is a necessity theorem for a prescribed value, not a claim that V0
   has no section. -/
def globalSelector (C : Closed) : Closed :=
  let body : T (Option (Option Empty)) :=
    ren some (ren some (V0 C)) ·ₗ var none ·ₗ
      (var (some none) ·ₗ var none)
  point (lam (lam body))

theorem globalSelectorLaw (C t : Closed) :
    Fixed (V0 C ·ₗ t) (globalSelector C ·ₗ t) := by
  unfold globalSelector
  let g : Closed := lam (lam (
    ren some (ren some (V0 C)) ·ₗ var none ·ₗ
      (var (some none) ·ₗ var none)))
  change Beta (V0 C ·ₗ t ·ₗ ((point g) ·ₗ t)) ((point g) ·ₗ t)
  have e : Beta ((g ·ₗ point g) ·ₗ t)
      (V0 C ·ₗ t ·ₗ ((point g) ·ₗ t)) := by
    unfold g
    apply Beta.trans (Beta.app Beta.root .refl)
    apply Beta.trans Beta.root
    simp only [sub, up, plug, BohmSeed.shift, cancel]
    exact .refl
  exact e.symm.trans (Beta.app (pointFixed g) .refl)

/- If C collapses fixed frames, the section's value at k cannot be a distinct
   z even though the unrestricted global selector still supplies one section. -/
theorem imageSectionNotDistinct {C k f z : Closed}
    (collapse : Collapse C k)
    (atMarker : Beta (f ·ₗ k) z)
    (sectionOnImage : ∀ t, Image C t → Fixed (V0 C ·ₗ t) (f ·ₗ t)) :
    Beta z k :=
  atMarker.symm.trans (imageSectionForcesMarker collapse sectionOnImage)

/- A unary wrapper around the genuine C021 classifier.  Its one argument is
   unpacked as a Church pair before feeding the actual C021 raw packet. -/
def upClosed (m : Closed) : T (Option Empty) :=
  ren (some : Empty → Option Empty) m

def rawOpen (t h x : T (Option Empty)) := box t (box h x)

theorem sub_closed (s : Empty → T Empty) (m : Closed) : sub s m = m := by
  have e : s = (var : Empty → T Empty) := by
    funext a
    exact nomatch a
  rw [e, subId]

def fstOpen (x : T (Option Empty)) : T (Option Empty) :=
  x ·ₗ upClosed K

def sndOpen (x : T (Option Empty)) : T (Option Empty) :=
  x ·ₗ upClosed (const I)

def frameUnary (J : Closed) : Closed :=
  lam (upClosed J ·ₗ rawOpen (upClosed base)
    (fstOpen (var none))
    (sndOpen (var none)))

theorem frameUnaryApply (J h x : Closed) :
    Beta (frameUnary J ·ₗ box h x) (J ·ₗ raw base h x) := by
  apply Beta.trans Beta.root
  simp only [rawOpen, upClosed, fstOpen, sndOpen, sub, subBox, plug,
    Injective.subBox, cancel]
  apply Beta.app (Beta.refl (m := J))
  exact boxCongr .refl (boxCongr (fstBox h x) (sndBox h x))

/- The abstract collapse premise is exactly supplied by the genuine C021
   classifier: every fixed frame is accepted, and `Exact` identifies all
   accepted inputs with the base marker. -/
theorem c021UnaryCollapse {J : Closed} (hJ : Exact accept J) :
    Collapse (frameUnary J) (J ·ₗ raw base ident ident) := by
  intro h x hx
  exact (frameUnaryApply J h x).trans
    ((hJ (raw base h x) (raw base ident ident)).mpr
      (.inr ⟨(reads _ _ _).mpr ⟨hx, always x⟩,
        (reads _ _ _).mpr ⟨identFixed _, always _⟩⟩))

theorem c021ImageSectionForcesMarker {J f : Closed}
    (hC : Exact accept J)
    (s : ∀ t, Image (frameUnary J) t →
      Fixed (V0 (frameUnary J) ·ₗ t) (f ·ₗ t)) :
    Beta (f ·ₗ (J ·ₗ raw base ident ident))
      (J ·ₗ raw base ident ident) := by
  exact imageSectionForcesMarker (c021UnaryCollapse hC) s

theorem c021NoImageSectionAtDistinct {J z : Closed}
    (hJ : Exact accept J)
    (ne : ¬ Beta z (J ·ₗ raw base ident ident)) :
    ¬ ∃ f : Closed,
      Beta (f ·ₗ (J ·ₗ raw base ident ident)) z ∧
      ∀ t, Image (frameUnary J) t →
        Fixed (V0 (frameUnary J) ·ₗ t) (f ·ₗ t) := by
  rintro ⟨f, atMarker, sectionOnImage⟩
  apply ne
  exact atMarker.symm.trans (c021ImageSectionForcesMarker hJ sectionOnImage)

/- A protected-label variant shows the remaining gap rather than hiding it in
   a polynomial model.  It stores the row parameter in the first component:
   Vstore(k,w,z) = <w,k>.  Its diagonal fixed point exists by actual Curry
   self-application, but the marker-only premise needed by diagonalRestricted
   would already force the unexplained equation <k,k> =beta k. -/
def Vstore (k : Closed) : Closed :=
  lam (lam (box (var (some none))
    (ren (Option.map some) (ren some k))))

theorem VstoreApply (k w z : Closed) :
    Beta (Vstore k ·ₗ w ·ₗ z) (box w k) := by
  unfold Vstore
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  rw [subSub]
  simp only [sub, subBox, up, plug, Injective.subBox]
  simp only [subRen]
  rw [sub_closed, sub_closed]
  exact boxCongr .refl .refl

def storeDiag (k : Closed) : Closed :=
  point (lam (ren some (Vstore k) ·ₗ var none ·ₗ var none))

theorem storeDiagFixed (k : Closed) :
    Fixed (Vstore k ·ₗ storeDiag k) (storeDiag k) := by
  unfold storeDiag
  let g : Closed := lam (ren some (Vstore k) ·ₗ var none ·ₗ var none)
  change Beta (Vstore k ·ₗ point g ·ₗ point g) (point g)
  have e : Beta (g ·ₗ point g)
      (Vstore k ·ₗ point g ·ₗ point g) := by
    unfold g
    apply Beta.trans Beta.root
    simp only [sub, plug, cancel]
    exact .refl
  exact e.symm.trans (pointFixed g)

theorem storeOnlyImpliesMarkerPair {k : Closed}
    (only : ∀ t, Fixed (Vstore k ·ₗ t) t → Beta t k) :
    Beta (box k k) k := by
  let t := storeDiag k
  have d : Beta t k := only t (storeDiagFixed k)
  have q0 := storeDiagFixed k
  change Beta (Vstore k ·ₗ t ·ₗ t) t at q0
  have q : Beta (box t k) t :=
    (VstoreApply k t t).symm.trans q0
  exact (boxCongr d .refl).symm.trans (q.trans d)

#print axioms V0Apply
#print axioms diagonalRestricted
#print axioms imageSectionForcesMarker
#print axioms globalSelectorLaw
#print axioms imageSectionNotDistinct
#print axioms c021ImageSectionForcesMarker
#print axioms c021NoImageSectionAtDistinct
#print axioms VstoreApply
#print axioms storeDiagFixed
#print axioms storeOnlyImpliesMarkerPair
end RestrictedImage
```
