# Selection and lifting on the same closed terms · Lean input

28 December 2026 · [Reproduction](section-replay.md) · [Scope](sections.md)

After [ExactFamily](ExactFamily.md). Quantifies over all closed solutions and all closed global sections. The choice of an infinite subsequence in the ordinary argument is external.

SHA-256 `be20fbe1102a91dc6471d39ba65083e3bf349234b8d33d8bfcc67ecfb66ed79e`

```lean
/- Package the very same V and H. All closed fixed points lift,
but the values of closed global sections form just one class. -/
namespace J28Wrapped
open FrontierResearch T Histories ClosedChoices
open Injective (box fst snd fstBox sndBox boxCongr project subBox)
open JointImages.Test
open JointImages.Block (Exact)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α β : Type}

def stepFrame (C V H x : T α) := box (V ·ₗ snd x ·ₗ fst x) (C ·ₗ H ·ₗ x)
def body (C V H : T α) :=
  lam (stepFrame (ren some C) (ren some V) (ren some H) (var none))
def install (C V : Closed) :=
  point (lam (body (ren some C) (ren some V) (var none)))

theorem frameSub (σ : α → T β) (C V H x : T α) :
    sub σ (stepFrame C V H x) = stepFrame (sub σ C) (sub σ V) (sub σ H) (sub σ x) := by
  simp only [stepFrame,subBox,sub,fst,snd,Factor.K,Factor.I,up,ren,const]; rfl

theorem bodySub (σ : α → T β) (C V H : T α) :
    sub σ (body C V H) = body (sub σ C) (sub σ V) (sub σ H) := by
  rw [body,sub,frameSub,BohmSeed.shift,BohmSeed.shift,BohmSeed.shift]
  rfl

theorem installLaw (C V X : Closed) :
    Beta (install C V ·ₗ X) (stepFrame C V (install C V) X) := by
  apply Beta.trans (.app (pointFixed (lam (body (ren some C) (ren some V) (var none)))).symm .refl)
  apply Beta.trans (.app Beta.root .refl)
  rw [bodySub,cancel,cancel]
  apply Beta.trans Beta.root
  rw [frameSub,cancel,cancel,cancel]
  exact .refl

def Section (f : Closed) := ∀ w, Fixed (readApply ·ₗ w) (f ·ₗ w)

theorem everySection (F k f : Closed)
    (test : ∀ g, (∀ ρ, Repeats ρ (g ·ₗ ρ)) → Beta (g ·ₗ F) (Stages.Y ·ₗ F))
    (hf : Section f) : Beta (f ·ₗ marker F k) (Stages.Y ·ₗ F) := by
  refine (selector_apply f k F).symm.trans (test (selector f k) ?_)
  intro ρ
  refine ⟨0,0,?_⟩
  have a := (hf (box ρ k)).symm.trans
    (readApply_apply (box ρ k) (f ·ₗ box ρ k))
  have b := Beta.app (fstBox ρ k) (Beta.refl (m := f ·ₗ box ρ k))
  have c := Beta.app (Beta.refl (m := ρ)) (selector_apply f k ρ).symm
  simpa only [Injective.it, Nat.zero_add] using
    (selector_apply f k ρ).trans (a.trans (b.trans c))

theorem allTogether :
    ∃ C H F k : Closed,
      (∀ h x h' x', Beta (C ·ₗ h ·ₗ x) (C ·ₗ h' ·ₗ x') ↔
        Beta (box h x) (box h' x') ∨ (Fixed h x ∧ Fixed h' x')) ∧
      Beta (C ·ₗ ident ·ₗ ident) k ∧
      (∀ X, Beta (H ·ₗ X) (stepFrame C readApply H X)) ∧
      (∀ z, Fixed (readApply ·ₗ k) z ↔ Fixed F z) ∧
      (∀ X, Fixed H X ↔ ∃ z, Fixed F z ∧ Beta X (box z k)) ∧
      (∀ f, Section f → Beta (f ·ₗ k) (Stages.Y ·ₗ F)) ∧
      ∃ u : Nat → Closed, (∀ i, Fixed F (u i) ∧ Fixed H (box (u i) k) ∧
        ¬ ∃ f, Section f ∧ Beta (f ·ₗ k) (u i)) ∧
        (∀ i j, Beta (u i) (u j) → i = j) := by
  classical
  obtain ⟨J,hJ⟩ := classifier
  obtain ⟨F,⟨u,fix,sep⟩,_,test⟩ := Main.pointwise
  let C := cwrapFrame F J
  let H := install C readApply
  let d := J ·ₗ raw base ident ident
  let k := marker F d
  have c (h x : Closed) (hx : Fixed h x) : Beta (C ·ₗ h ·ₗ x) k :=
    ((cwrapFrame_kernel F J hJ h x ident ident).mpr
      (.inr ⟨hx,identFixed ident⟩)).trans (cwrapFrame_marker F J)
  have old (z : Closed) : Fixed (readApply ·ₗ k) z ↔ Fixed F z := by
    have e := (readApply_apply k z).trans (Beta.app (fstBox F d) .refl)
    exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩
  have law (X : Closed) : Beta (H ·ₗ X) (stepFrame C readApply H X) :=
    installLaw C _ X
  have shape (X : Closed) (p : Fixed H X) :
      Fixed F (fst X) ∧ Beta X (box (fst X) k) := by
    have e := (law X).symm.trans p
    have a := (fstBox _ _).symm.trans (Beta.app e .refl)
    have b := ((sndBox _ _).symm.trans (Beta.app e .refl)).symm.trans (c H X p)
    exact ⟨(old _).mp ((Beta.app (Beta.app .refl b.symm) .refl).trans a),
           e.symm.trans (boxCongr a (c H X p))⟩
  have lift (z : Closed) (hz : Fixed F z) : Fixed H (box z k) := by
    obtain ⟨w,p⟩ := wrapped_lift_all F J H law z hz
    have e := (shape _ p).2.trans (boxCongr (fstBox z w) .refl)
    exact (Beta.app .refl e.symm).trans (p.trans e)
  have chosen := everySection F d
  refine ⟨C,H,F,k,cwrapFrame_kernel F J hJ,cwrapFrame_marker F J,law,old,?_,
    fun f => chosen f test,?_⟩
  · intro X
    constructor
    · intro p
      exact ⟨_,shape X p⟩
    rintro ⟨z,hz,e⟩
    exact (Beta.app .refl e).trans ((lift z hz).trans e.symm)
  let idx (i : Nat) := if Beta (u (2*i)) (Stages.Y ·ₗ F) then 2*i+1 else 2*i
  refine ⟨fun i => u (idx i),?_,?_⟩
  · intro i
    refine ⟨fix _,lift _ (fix _),?_⟩
    rintro ⟨f,s,e⟩
    have h : Beta (u (idx i)) (Stages.Y ·ₗ F) := e.symm.trans (chosen f test s)
    unfold idx at h
    split at h
    · next q => have := sep _ _ (q.trans h.symm); omega
    · contradiction
  intro i j e
  have p := sep (idx i) (idx j) e
  unfold idx at p
  split at p <;> split at p <;> omega

#print axioms installLaw
#print axioms everySection
#print axioms allTogether
end J28Wrapped
```
