import FrontierResearch.Canonical
import FrontierResearch.ZeroReturn.Sequence

/-! Two rigid divergent tests force an exact unary head step. The periods
    at the two tests may differ and are not part of the conclusion. -/
namespace FrontierResearch.ClosedChoices.Peel
open T WeakHead Stages Choices Factor
open OpenLabels.Wait (Zero finalArg slotZero)
open ZeroReturn.Sequence (cancelBoth)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C X Y Z R : Closed} {p q : Stages.Body}

open Injective (it itAdd OneToOne Periodic periodicCongr)

def second := omegaTerm ·ₗ omegaTerm

def Pass (Y : Closed) :=
  Periodic omegaTerm (Y ·ₗ omegaTerm) ∧ Periodic second (Y ·ₗ second)

def atTest (p : Body) (c : Closed) := Periodic c (sub (plug c) p)
def Both (p : Body) := atTest p omegaTerm ∧ atTest p second

theorem inert : Zero omegaTerm := by
  intro _ h
  cases Bohm.omegaRigid.eq h

theorem different : ¬ Beta omegaTerm second := Bohm.sameViewsNotBeta.2.2.2

theorem stable (h : Beta X Y) (u : Pass X) : Pass Y :=
  ⟨periodicCongr .refl (.app h .refl) u.1,periodicCongr .refl (.app h .refl) u.2⟩

theorem toBody (h : Pass Y) : Both (call Y) := by
  simpa only [Pass,Both,atTest,call,sub,cancel,fresh,plug] using h

theorem toTerm (h : Both p) : Pass (lam p) :=
  ⟨periodicCongr .refl Beta.root.symm h.1,periodicCongr .refl Beta.root.symm h.2⟩

theorem ofFixed (h : ∀ c : Closed, Fixed c (Y ·ₗ c)) : Pass Y :=
  ⟨⟨0,h _⟩,⟨0,h _⟩⟩

theorem defaultPass : Pass (Stages.Y : Closed) :=
  ofFixed fun c => (Stages.fixedUnroll c).red.sound.symm

theorem predecessor (e : OneToOne C) (h : Periodic C (C ·ₗ X)) : Periodic C X := by
  obtain ⟨k,b⟩ := h
  have d : it C (k+1) (C ·ₗ X) = C ·ₗ it C (k+1) X := by
    change it C (k+1) (it C 1 X) = it C (k+1+1) X
    rw [← itAdd, Nat.add_comm]
  rw [d] at b
  exact ⟨k,e _ _ b⟩

theorem tail (h : Both p) (a : Path p (fresh ·ₗ q)) : Both q := by
  have go {c : Closed} (z : Zero c) (u : atTest p c) : atTest q c :=
    predecessor (fun _ _ e => (cancelBoth z z e).2)
      (periodicCongr .refl (Canonical.pathSub a (plug c)).red.sound u)
  exact ⟨go inert h.1,go (slotZero inert _) h.2⟩

theorem normalPart {m : Body} (e : sub (plug omegaTerm) m = Factor.self) (c : Closed) :
    sub (plug c) m = Factor.self := by
  apply Eq.trans _ e
  apply Probes.normalUnchanged (by rw [e]; rfl)
  rintro (_|x) k
  · cases k
  · cases x

/-- The inert lift cannot have constructed a literal Ω. Both its
    immediate subterms would be unchanged at the second test. -/
theorem operator {m n : Body} (h : atTest p second) (r : Red p (m ·ₗ n))
    (e : sub (plug omegaTerm) m = omegaTerm) : m = fresh := by
  cases m with
  | var x => cases x with | none => rfl | some x => cases x
  | lam => cases e
  | app l t =>
    obtain ⟨u,v⟩ := T.app.inj e
    have a := Probes.subRed (plug second) r
    rw [sub,sub,normalPart u,normalPart v] at a
    obtain ⟨_,b⟩ := h
    exact (different (cancelBoth inert (slotZero inert _) (a.sound.symm.trans b.symm)).1).elim

theorem head (h : Both p) : ∃ q, Path p (fresh ·ₗ q) := by
  obtain ⟨k,b⟩ := h.1
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  obtain ⟨_,_,rfl,u,_⟩ := finalArg inert l
  rw [Bohm.omegaRigid.eq u] at r
  have j : Probes.inert (plug omegaTerm) := by
    rintro (_|x)
    · exact .inr rfl
    · cases x
  obtain ⟨m,t,e⟩ := Probes.pullRed j r
  cases m with
  | lam => cases e
  | var x => cases x with | none => cases e | some x => cases x
  | app m n =>
    cases operator h.2 t (T.app.inj e).1
    obtain ⟨_,w,d⟩ := factor t
    cases d with
    | app i _ => cases i; exact ⟨_,w⟩

theorem peel (h : Both p) : ∃ q, Path p (fresh ·ₗ q) ∧ Both q := by
  obtain ⟨q,d⟩ := head h
  exact ⟨q,d,tail h d⟩

end FrontierResearch.ClosedChoices.Peel
