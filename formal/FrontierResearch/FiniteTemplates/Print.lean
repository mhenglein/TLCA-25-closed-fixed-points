import FrontierResearch.FiniteTemplates.Separate

/-! Turn coverage of an arbitrary safe family of programs into
    equality of their guarded outputs in beta. -/
namespace FrontierResearch.FiniteTemplates.Print
open T WeakHead Bohm BohmSeed Recurrence Address Guard Term Program Separate
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

open Canonical (box inner)
open Stages (entry index twice)
open DeedBox.Missed (Listed ClosedUnder listClosed listSearch)
variable {m : Stages.Data} {F A B : Closed} {P : Closed → Prop}

def firstProgram : Closed := const Factor.K
def defaultProgram : Closed := const (const (const ident))

theorem firstRun (F A B : Closed) : Beta (firstProgram ·ₗ F ·ₗ A ·ₗ B) A :=
  (Beta.app (.app (constApply _ _) .refl) .refl).trans
    ((Beta.app Beta.root .refl).trans (constApply _ _))

theorem defaultRun (F A B : Closed) : Beta (defaultProgram ·ₗ F ·ₗ A ·ₗ B) ident :=
  (Beta.app (.app (constApply _ _) .refl) .refl).trans
    ((Beta.app (constApply _ _) .refl).trans (constApply _ _))

theorem firstSafe (i : Nat) : Safe i (call firstProgram) := by
  have eq : Beta (call firstProgram) a := by
    change Beta (const (lam (var (some none)).lam) ·ₗ f ·ₗ a ·ₗ b) a
    apply (Beta.app (.app (constApply _ _) .refl) .refl).trans
    exact (Beta.app Beta.root .refl).trans (constApply _ _)
  refine safeBeta ?_ eq.symm
  have r : Rigid a := rigidSpine _ 0
  have g {x : Guard.Body} (e : Beta a (f ·ₗ x)) : False := by
    obtain ⟨_,l,h⟩ := churchRosser.mp e
    rw [Rigid.eq r l] at h
    obtain ⟨_,_,q,_⟩ := ClosedChoices.Orbit.separate fv h
    cases q
  constructor
  · rintro ⟨k,e⟩
    cases k with
    | zero => cases rigidBeta r (rigidSpine Name.second 0) e
    | succ _ => exact g e
  · rintro ⟨k,x,e⟩
    cases k with
    | zero =>
      obtain ⟨_,l,h⟩ := churchRosser.mp e
      rw [Rigid.eq r l] at h
      obtain ⟨_,t,_⟩ := parts h
      cases t
    | succ _ => exact g e

theorem defaultSafe (i : Nat) : Safe i (call defaultProgram) := by
  have e : Beta (call defaultProgram) (tag 0) := by
    change Beta (const (const (const (tag 0))) ·ₗ f ·ₗ a ·ₗ b) (tag 0)
    exact (Beta.app (.app (constApply _ _) .refl) .refl).trans
      ((Beta.app (constApply _ _) .refl).trans (constApply _ _))
  refine safeBeta ?_ e.symm
  have g {x : Guard.Body} (h : Inert x) (p : Beta (tag 0) x) : False := by
    obtain ⟨_,l,r⟩ := churchRosser.mp p
    obtain ⟨_,rfl,_⟩ := Shorten.binder l
    exact h _ r
  constructor
  · rintro ⟨k,u⟩
    cases k with
    | zero =>
      apply g _ u
      intro _ t
      cases Rigid.eq (rigidSpine Name.second 0) t
    | succ _ => exact g (inertApp fv _) u
  · rintro ⟨k,x,u⟩
    cases k with
    | zero => exact g (inertApp (inert _) _) u
    | succ _ => exact g (inertApp fv _) u

def answer (m : Stages.Data) (i : Nat) (p : Closed) :=
  use (tied m i) i (call p)

theorem congr (m : Stages.Data) (i : Nat) (u : Beta X Y) :
    Beta (answer m i X) (answer m i Y) := by
  simp only [answer,eqUse]
  exact .app (.app (.app u .refl) .refl) .refl

theorem input (m : Stages.Data) (i : Nat) (h : Beta X (key Y)) :
    Beta ((tied m i).e ·ₗ X) (box (answer m i (m.e ·ₗ Y))) := by
  apply (run m i X).red.sound.trans
  exact .lam (.app .refl (Factor.weaken (congr m i (.app .refl (openKey h))) some))

theorem printed (m : Stages.Data) (i k : Nat) :
    Beta (Term.map (tied m i) i ·ₗ answer m i (entry m k))
      (Term.map (tied m i) i ·ₗ answer m i (twice m k)) := by
  apply (Term.expose _ _ _).par.sound.trans
  apply Beta.trans _ (Term.expose _ _ _).par.sound.symm
  let c := tied m i
  have h : Beta (inner c (box (answer m i (entry m k)))) (inner c (box (answer m i (twice m k)))) :=
    Beta.root.symm.trans ((Beta.app .refl (input m i (idx m i k)).symm).trans
      ((Links.realize c k).trans ((Beta.app .refl (input m i (dbl m i k))).trans .root)))
  exact .app .refl h

def All (m : Stages.Data) (P : Closed → Prop) :=
  (∀ k, P (entry m k)) ∧ (∀ k, Beta (twice m k) (entry m 0)) ∧
    ∀ t, P t → ∃ k, Beta (entry m k) t

theorem sound (h : All m P) (s : ∀ y, P y → Safe i (call y)) : Sound m i :=
  ⟨fun k => s _ (h.1 k),fun k => safeBeta (s _ (h.1 0)) (callBeta (h.2.1 k).symm)⟩

theorem same (h : All m P) (i : Nat) (g : P X) :
    Beta (Term.map (tied m i) i ·ₗ answer m i X)
      (Term.map (tied m i) i ·ₗ answer m i (entry m 0)) := by
  obtain ⟨k,e⟩ := h.2.2 _ g
  exact (Beta.app .refl (congr m i e.symm)).trans
    ((printed m i k).trans (.app .refl (congr m i (h.2.1 k))))

theorem hit (h : All m P) (d : P defaultProgram) (i : Nat) (g : P X) :
    Beta (Term.map (tied m i) i ·ₗ answer m i X) (first (tied m i) i) := by
  apply (same h i g).trans
  apply (same h i d).symm.trans
  rw [answer,eqUse]
  exact (Beta.app .refl (defaultRun _ _ _)).trans (Term.expose _ _ _).par.sound

theorem keeps (h : All m P) (d : P defaultProgram) (t : P firstProgram) (i : Nat) :
    Fixed (Term.map (tied m i) i) (first (tied m i) i) := by
  have k := hit h d i t
  rw [answer,eqUse] at k
  exact (Beta.app .refl (firstRun _ _ _).symm).trans k

end FrontierResearch.FiniteTemplates.Print
