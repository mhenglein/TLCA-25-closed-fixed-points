import FrontierResearch.AnchoredTags.Table
import FrontierResearch.UniformViews.Expose
import FrontierResearch.HiddenDemand.Arity
import FrontierResearch.ClosedChoices.Main

/-! Apply a pending operator to a fresh variable. Only that variable or the
original unary call can head the first open observation. -/
namespace FrontierResearch.AnchoredTags.Unary
open T WeakHead Stages Factor Choices UniformViews.Spine LiteralReturn Probe
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open OpenLabels.Wait (Zero slotZero)
open HiddenDemand.Arity (stop lift)

variable {m n q : Body} {d : Shorten.Template}

theorem head {x : A} {p : T A} (h : Stack (var x) k p) : BohmView.Head x p := by
  induction h with
  | nil => exact .var
  | push _ ih => exact .app ih

theorem pull (h : Path (sub (plug n) d) (fresh ·ₗ q)) :
    (∃ t, Red d t ∧ BohmView.Head none t) ∨
    ∃ t, Red d (var (some none) ·ₗ t) := by
  generalize e : sub (plug n) d = z at h
  generalize w : fresh ·ₗ q = endTerm at h
  induction h generalizing d with
  | refl =>
    have e := e.trans w.symm
    cases d with
    | var x =>
      cases x with
      | none => exact .inl ⟨_,.refl,.var⟩
      | some => cases e
    | lam => cases e
    | app a b =>
      have u := (T.app.inj e).1
      cases a with
      | var x =>
        cases x with
        | none => exact .inl ⟨_,.refl,.app .var⟩
        | some y => cases y with
          | none => exact .inr ⟨_,.refl⟩
          | some y => cases y
      | lam | app => cases u
  | step a _ ih =>
    rw [← e] at a
    rcases UniformViews.Expose.pull a with ⟨x,_,g⟩ | ⟨p,b,r⟩
    · cases x with
      | none => exact .inl ⟨_,.refl,head g⟩
      | some => exact (stop ((head g).subst (plug n) rfl) a).elim
    rcases ih r w with ⟨_,l,j⟩ | ⟨_,l⟩
    · exact .inl ⟨_,.step b.par l,j⟩
    exact .inr ⟨_,.step b.par l⟩

def F (c : Data) : Closed := lam (openStep c)
theorem turn (c : Data) (X : Closed) : Red (F c ·ₗ X) (step c X) := by
  rw [← openSub]
  exact .step WeakHead.Head.root.par .refl

def Test (c : Data) (P : Closed) : Prop :=
  Zero (P ·ₗ omegaTerm) ∨ ∀ y, ∃ r, Beta (P ·ₗ y) (step c r)

theorem stable (h : Test c X) (b : Beta X Y) : Test c Y := by
  rcases h with z | t
  · exact .inl (HiddenDemand.Slot.change z (.app b .refl))
  · refine .inr fun y => ?_
    obtain ⟨_,e⟩ := t y
    exact ⟨_,(Beta.app b.symm .refl).trans e⟩

def fill (c : Data) (y : Closed) : Option (Option Empty) → Closed :=
  fun x => match x with
    | none => y
    | some z => plug (F c) z

theorem join (c : Data) (y : Closed) (m : Body) :
    sub (fill c y) (ren some m ·ₗ var none) = sub (plug (F c)) m ·ₗ y := by
  rw [sub,subRen]
  rfl

theorem silent (h : BohmView.Head none d) (c : Data) :
    Zero (sub (fill c omegaTerm) d) := by
  induction h with
  | var => exact omega
  | app _ ih => exact slotZero ih _

theorem pending (c : Data) (h : Path (m ·ₗ n) (fresh ·ₗ q)) :
    Test c (sub (plug (F c)) m) := by
  have w : Path (sub (plug n) (ren some m ·ₗ var none)) (fresh ·ₗ q) := by
    rw [sub,cancel]
    exact h
  rcases pull w with ⟨_,l,d⟩ | ⟨_,l⟩
  · have r := Probes.subRed (fill c omegaTerm) l
    rw [join] at r
    exact .inl (HiddenDemand.Slot.change (silent d c) r.sound.symm)
  · refine .inr fun y => ?_
    have r := Probes.subRed (fill c y) l
    rw [join] at r
    exact ⟨_,r.sound.trans (turn c _).sound⟩

end FrontierResearch.AnchoredTags.Unary
