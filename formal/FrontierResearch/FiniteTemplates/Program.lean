import FrontierResearch.FiniteTemplates.Term

/-! All printed endpoints enter their pack before interpreting the
    chosen template. The pending argument differs from each escape tag. -/
namespace FrontierResearch.FiniteTemplates.Program
open T WeakHead Bohm BohmSeed Recurrence Address Guard Stages Term
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

open Canonical (box subBox)
variable {M N : Closed} {m₀ : Stages.Data}

def key (t : T α) := const (const t)
def strip (x : T α) := x ·ₗ tag 0 ·ₗ tag 0

def wrap (f : Closed) : Closed := lam (key (w f ·ₗ strip (var none)))

theorem keySub (s : α → T δ) (t : T α) : sub s (key t) = key (sub s t) := by
  simp only [key,const,sub,BohmSeed.shift]

theorem stripSub (s : α → T δ) (t : T α) : sub s (strip t) = strip (sub s t) := by
  simp only [strip,sub,tagSub]

theorem openKey (h : Beta M (key N)) : Beta (strip M) N :=
  (Beta.app (Beta.app h .refl) .refl).trans
    ((Beta.app (constApply _ _) .refl).trans (constApply _ _))

theorem wrapped (F : Closed) (h : Beta M (key N)) :
    Beta (wrap F ·ₗ M) (key (F ·ₗ N)) := by
  apply Beta.trans Beta.root
  rw [keySub,sub,w,cancel,stripSub,sub,plug]
  exact .lam (.lam (Factor.weaken (Factor.weaken (.app .refl (openKey h)) some) (Option.map some)))

theorem mismatch (h : Beta M (key N)) (j : Nat) : ¬ Red M (witness j) := by
  intro r
  obtain ⟨_,l,t⟩ := churchRosser.mp (r.sound.symm.trans h)
  rw [Rigid.eq (rigidLam (rigidSpine _ _)) l] at t
  obtain ⟨_,e,a⟩ := Shorten.binder t
  obtain ⟨_,v,_⟩ := Shorten.binder a
  cases j with
  | zero => cases (T.lam.inj e).trans v
  | succ j => cases (T.lam.inj e).trans v

def record (i : Nat) (e s d t p : T α) :=
  box (p ·ₗ operator i e s d t ·ₗ shell i e s d t (box (tag 0)) ·ₗ
    shell i e s d t (seed i e s d t 0))

theorem recordSub (σ : α → T δ) (i : Nat) (e s d t p : T α) :
    sub σ (record i e s d t p) =
      record i (sub σ e) (sub σ s) (sub σ d) (sub σ t) (sub σ p) := by
  simp only [record,subBox,sub,subShell,subOperator,subSeed,tagSub]

def bodyAt (i : Nat) (e p s d t : T α) :=
  record i (w e) (w s) (w d) (w t) (w p ·ₗ strip (var none))

def bind (i : Nat) (p s d t : Closed) :=
  lam (lam (bodyAt i (var none) (w p) (w s) (w d) (w t)))

def tied (m : Stages.Data) (i : Nat) : Stages.Data :=
  let s := wrap m.s
  let d := wrap m.d
  let t := key m.t
  ⟨Stages.Y ·ₗ bind i m.e s d t,s,d,t⟩

def showAt (m : Stages.Data) (i : Nat) :=
  let c := tied m i
  bodyAt i c.e m.e c.s c.d c.t

theorem ready (m : Stages.Data) (i : Nat) : Path (tied m i).e (lam (showAt m i)) := by
  apply (fixedUnroll _).trans
  apply Path.step .root
  simp only [bodyAt,showAt,tied,sub,recordSub,w,BohmSeed.shift,up,plug,cancel,stripSub]
  exact .refl

theorem print (m : Stages.Data) (i : Nat) (X : Closed) :
    sub (plug X) (showAt m i) =
      box (use (tied m i) i (Guard.call (m.e ·ₗ strip X))) := by
  rw [eqUse]
  simp only [showAt,bodyAt,recordSub,w,cancel,sub,plug,stripSub]
  rw [record,literal,literal]
  rfl

theorem run (m : Stages.Data) (i : Nat) (X : Closed) :
    Path ((tied m i).e ·ₗ X) (box (use (tied m i) i (Guard.call (m.e ·ₗ strip X)))) := by
  rw [← print]
  exact (left (ready _ _) _).trans (.step .root .refl)

theorem pending (m : Stages.Data) (h : Beta M (key N))
    (d : Red ((tied m i).e ·ₗ M) R) :
    (∀ j u, R ≠ u ·ₗ witness j) ∧
    (∀ b, R = lam b → Red (box (use (tied m i) i (Guard.call (m.e ·ₗ strip M)))) R) := by
  refine ⟨?_,?_⟩
  · rintro j u rfl
    obtain ⟨_,v,q⟩ := factor d
    obtain ⟨_,w⟩ := count v
    rcases cut (ready _ _) w with ⟨_,rfl,_,_⟩|⟨_,_,k⟩
    · cases q with | app _ a => exact mismatch h j a
    · rw [print] at k
      rw [stop k] at q
      cases q
  · rintro b rfl
    exact Canonical.through (run _ _ _) d

theorem idx (m : Stages.Data) (i k : Nat) :
    Beta (index (tied m i) k) (key (index m k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact wrapped _ ih

theorem dbl (m : Stages.Data) (i k : Nat) :
    Beta ((tied m i).d ·ₗ index (tied m i) k) (key (m.d ·ₗ index m k)) :=
  wrapped _ (idx _ _ _)

end FrontierResearch.FiniteTemplates.Program
