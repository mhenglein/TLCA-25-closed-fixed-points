import FrontierResearch.OneContext.Control
import FrontierResearch.OneContext.Local
import FrontierResearch.ZeroReturn.Probes

/-! Two local tests suffice to exclude a common answer for the A076 list.
    No assumption is made on a candidate's outputs at the other inputs. -/
namespace FrontierResearch.TwoInputs
open T Factor Projection SwapLabels Slots
open Injective (box fst snd subBox)
open LiteralReturn Stages SuffixReturn SuffixReturn.Rules
open OneContext.Local (Hit)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def coords (x : Closed) : Pair := (fst x, snd x)

/-- The second slot reads the two projections of the very input being built. -/
def request (C : Closed) : Closed :=
  lam (enc (ren some (label C (fst omegaTerm) (snd omegaTerm)))
    (ren some C ·ₗ box (snd (var none)) (fst (var none))))

def probe (c : Data) := point (request (op c 0))

theorem unfolds (c : Data) :
    Beta (probe c) (mixed c (coords omegaTerm) (coords (probe c))) := by
  refine (pointFixed (request (op c 0))).symm.trans ?_
  unfold request
  apply Beta.trans Beta.root
  rw [encSub,sub,cancel,cancel,subBox]
  exact .refl

theorem second (a b : Closed) : Beta (snd (enc a b)) ident := by
  refine (Beta.app (unroll a b).sound .refl).trans ?_
  unfold wrap
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact constApply ident _

theorem separate (c : Data) : ¬ E (coords omegaTerm) (coords (probe c)) := by
  have z : OpenLabels.Wait.Zero omegaTerm := by
    intro b r
    cases omegaControl.2.1 _ r
  obtain ⟨u,v,ne⟩ := ZeroReturn.Probes.zeroArgs z
  have i : Beta (snd (probe c)) ident :=
    (Beta.app (unfolds c) .refl).trans (second _ _)
  rintro (h|h|⟨j,h,_⟩)
  · exact RawChange.Single.noWitness v 0 (h.2.trans i)
  · exact ne h.1
  · rcases h with h|h
    · exact RawChange.Single.noWitness u 0 h.1
    · exact RawChange.Single.noWitness u (j.val+1) h.1

variable {c : Data} {f : Family} {h x : Closed}

theorem fixes (a : Hit (op c 0) h x) :
    Beta (h ·ₗ datum c (coords x)) (datum c (coords x)) :=
  (Beta.app .refl (applyP _ _).symm).trans (a.2.trans (applyP _ _))

/-- Even a term allowed to fail everywhere else cannot pass this pair. -/
theorem incompatible (s : Table.ListData c f) (d : Descent.Numbers c)
    (z : Close c f) (b : Requests c f) (g : Covers c)
    (a : Hit (op c 0) h omegaTerm) : ¬ Hit (op c 0) h (probe c) := by
  intro e
  obtain ⟨_,_,t⟩ := rangeIff.mp a.1
  obtain ⟨M,N,w⟩ := uniform (R := h) t
  obtain ⟨_,_,j⟩ := rangeIff.mp (e.1.transport (Beta.app .refl (unfolds c).symm))
  exact separate c (Conflict.mixedTest s d z b g (M := M)
    (recover ((w _).symm.trans (fixes a))).1 (recover ((w _).symm.trans (fixes e))).1
    (recover ((w _).symm.trans j)).1)

theorem individually (C x : Closed) : ∃ h, Hit C h x := by
  obtain ⟨h,_,a⟩ := OneContext.Local.localConstant C x
  exact ⟨h,a⟩

theorem together {C R : Closed} (a : Retracts C R) (x y : Closed) :
    Hit C R x ∧ Hit C R y :=
  ⟨OneContext.Local.full.mpr a x, OneContext.Local.full.mpr a y⟩

end FrontierResearch.TwoInputs
