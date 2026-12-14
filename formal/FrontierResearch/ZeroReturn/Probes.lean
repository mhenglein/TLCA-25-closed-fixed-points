import FrontierResearch.ZeroReturn.Search
import FrontierResearch.Projection

/-! The test input is independent of all classifiers.
    It is a proper L-cycle for every zero argument. -/
namespace FrontierResearch.ZeroReturn.Probes
open T Factor Slots SwapLabels Projection
open Injective (box fst snd fstBox sndBox)
open OpenLabels.Wait (Zero slotZero distinguish)
open Search (Avoid)
local infixl:70 " ·ₗ " => T.app
variable {C U V x y a b : Closed} {n : Nat}

def probe (x : Closed) := enc (fst x) (snd x)
def form : Closed := lam (enc (fst (var none)) (snd (var none)))

theorem formApply (x : Closed) : Beta (form ·ₗ x) (probe x) := .root

theorem cover (a b : Closed) : Beta (probe (box a b)) (enc a b) :=
  encCongr (fstBox _ _) (sndBox _ _)

theorem cong (e : Beta x y) : Beta (probe x) (probe y) :=
  encCongr (.app e .refl) (.app e .refl)

theorem zeroArgs (z : Zero x) : Zero (fst x) ∧ Zero (snd x) ∧ ¬ Beta (fst x) (snd x) := by
  refine ⟨slotZero z _,slotZero z _,fun e => ?_⟩
  have h : (K : Closed) = const I := distinguish z rfl rfl e
  cases h

theorem cycle (z : Zero x) :
    ¬ Fixed L (probe x) ∧ Beta (L ·ₗ (L ·ₗ probe x)) (probe x) := by
  have h : Beta (L ·ₗ probe x) (enc (snd x) (fst x)) := swap _ _
  exact ⟨fun f => (zeroArgs z).2.2 (recover (f.symm.trans h)).1,
    (Beta.app .refl h).trans (swap _ _)⟩

/-- The two maps must agree on one underlying pair, in opposite orders. -/
structure Trial where
  C : Closed
  U : Closed
  V : Closed

def Good (t : Trial) (X : Closed) :=
  ∃ a b, Beta (t.U ·ₗ X) (label t.C a b) ∧ Beta (t.V ·ₗ X) (label t.C b a)

def First (t : Trial) :=
  ∀ a b, Beta (t.U ·ₗ out t.C a b) (label t.C a b)

def AllSlots (t : Trial) := ∀ a b, Good t (enc a b)

def Hit (t : Trial) (x : Closed) := Good t (probe x)
def Data (C x : Closed) := InRange C (probe x)

def compose (F G : Closed) := lam (ren some F ·ₗ (ren some G ·ₗ var none))

theorem comp (F G X : Closed) : Beta (compose F G ·ₗ X) (F ·ₗ (G ·ₗ X)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]; exact .refl

variable {t : Trial}

theorem change (e : Beta x y) (h : Good t x) : Good t y := by
  obtain ⟨_,_,p,q⟩ := h
  exact ⟨_,_,(Beta.app .refl e.symm).trans p,(Beta.app .refl e.symm).trans q⟩

theorem goodIff (t : Trial) (x : Closed) :
    Good t x ↔ InRange t.C (assemble t.U t.V ·ₗ x) := by
  rw [rangeIff]
  constructor
  · rintro ⟨_,_,p,q⟩
    exact ⟨_,_,(assembleApply _ _ _).trans (encCongr p q)⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,recover ((assembleApply _ _ _).symm.trans h)⟩

theorem hitTest (t : Trial) : Histories.Search (Hit t) := by
  let r := assemble t.U t.V
  have e : Hit t = fun x => InRange t.C (compose r form ·ₗ x) := by
    funext x
    have h := (comp r form x).trans (Beta.app .refl (formApply _))
    exact propext ((goodIff _ _).trans
      ⟨fun m => m.transport h,fun m => m.transport h.symm⟩)
  rw [e]
  exact Search.image _ _

theorem missTest (h : ¬ AllSlots t) : Avoid (Hit t) := by
  unfold AllSlots at h
  obtain ⟨a,g⟩ := Classical.not_forall.mp h
  obtain ⟨b,m⟩ := Classical.not_forall.mp g
  exact Search.avoidable (hitTest t) (box a b)
    (fun _ e a => m (change ((cong e).trans (cover _ _)) a))

theorem dataTest (C : Closed) : Histories.Search (Data C) := by
  have e : Data C = fun x => InRange C (form ·ₗ x) := by
    funext x
    exact propext ⟨fun h => InRange.transport h (formApply x),
      fun h => h.transport (formApply x).symm⟩
  rw [e]
  exact Search.image _ _

theorem mixed (r : Realizes (n+1) C) :
    ¬ InRange C (enc (rep C (0 : Fin (n+2))) (rep C (1 : Fin (n+2)))) := by
  intro h
  obtain ⟨a,b,e⟩ := rangeIff.mp h
  obtain ⟨p,q⟩ := recover e
  have h₀ : Beta (rep C (0 : Fin (n+2))) (label C a b) := p
  have d : (0 : Fin (n+2)) = 1 := distinct r ((SwapLabels.reverse r h₀).trans q.symm)
  have f : (0 : Nat) = 1 := congrArg Fin.val d
  cases f

theorem outside (r : Realizes (n+1) C) : Avoid (Data C) := by
  apply Search.avoidable (dataTest C)
    (box (rep C (0 : Fin (n+2))) (rep C (1 : Fin (n+2))))
  intro x e h
  exact mixed r (InRange.transport h ((cong e).trans (cover _ _)).symm)

end FrontierResearch.ZeroReturn.Probes
