import FrontierResearch.MixedGrid.Packing

/-! A tail criterion for the existence of one closed reverse-label map, with one sequence chosen before all classifiers. -/
namespace FrontierResearch.MixedGrid.Tail
open T Slots Projection SwapLabels
open _root_.FrontierResearch.ZeroReturn.Probes (compose comp)
open Injective (box boxCongr fst snd fstBox sndBox subBox)
open Histories Data D Graph ZeroReturn.Sequence
local infixl:70 " ·ₗ " => T.app

variable {C S : Closed} {w : Nat → Closed}

def forward (C : Closed) : Closed :=
  lam (ren some C ·ₗ box (fst (var none)) (snd (var none)))
def back (C : Closed) : Closed :=
  lam (ren some C ·ₗ box (snd (var none)) (fst (var none)))
def atRoot (C X : Closed) := label C (fst X) (snd X)
def other (C X : Closed) := label C (snd X) (fst X)

def correct (C S X : Closed) := Beta (S ·ₗ atRoot C X) (other C X)

theorem forwardApply (C X : Closed) : Beta (forward C ·ₗ X) (atRoot C X) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox]; exact .refl

theorem backApply (C X : Closed) : Beta (back C ·ₗ X) (other C X) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox]; exact .refl

theorem test (C S : Closed) : Histories.Search (correct C S) := by
  let F := compose S (forward C)
  have e : correct C S = fun x => Beta (F ·ₗ x) (back C ·ₗ x) := by
    funext x
    have a := (comp S (forward C) x).trans (Beta.app .refl (forwardApply C x))
    exact propext ⟨fun m => a.trans (m.trans (backApply C x).symm),
      fun m => a.symm.trans (m.trans (backApply C x))⟩
  rw [e]
  exact ⟨fun x d => comparison.verify (p (p (p (syntaxOf F) x) (p (syntaxOf (back C)) x)) d),
    comparison.build.after (.pair (.pair (.pair (.fixed _) (.left .input))
      (.pair (.fixed _) (.left .input))) (.right .input)),fun x => comparison.correct _ _⟩

theorem failure (m : ¬ Partner C S) : Proper (correct C S) := by
  unfold Partner at m
  obtain ⟨a,m⟩ := Classical.not_forall.mp m
  obtain ⟨b,n⟩ := Classical.not_forall.mp m
  refine ⟨test _ _,box a b,?_⟩
  intro x e h
  have t : Beta (fst x) a := (Beta.app e .refl).trans (fstBox _ _)
  have u : Beta (snd x) b := (Beta.app e .refl).trans (sndBox _ _)
  exact n ((Beta.app .refl (Beta.app .refl (boxCongr t u)).symm).trans
    (h.trans (Beta.app .refl (boxCongr u t))))

theorem eventual (g : Universal w) (m : ¬ Partner C S) :
    ∃ n, ∀ i ≥ n, ¬ correct C S (w i) := g.2.2 _ (failure m)

theorem criterion (g : Universal w) (C S : Closed) :
    Partner C S ↔ ∀ n, ∃ i ≥ n, correct C S (w i) := by
  constructor
  · exact fun h n => ⟨n,Nat.le_refl _,h _ _⟩
  · intro h
    apply Classical.byContradiction
    intro e
    obtain ⟨n,k⟩ := eventual g e
    obtain ⟨i,l,d⟩ := h n
    exact k _ l d

theorem finite (g : Universal w) (m : ¬ ∃ S, Partner C S) (fs : List Closed) :
    ∃ n, ∀ i ≥ n, ∀ F ∈ fs, ¬ correct C F (w i) := by
  induction fs with
  | nil => exact ⟨0,by simp⟩
  | cons S fs ih =>
    obtain ⟨n,t⟩ := eventual (C := C) (S := S) g (fun e => m ⟨_,e⟩)
    obtain ⟨k,a⟩ := ih
    refine ⟨max n k,?_⟩
    intro i h F l
    rcases List.mem_cons.mp l with rfl|v
    · exact t i (by omega)
    · exact a i (by omega) F v

end FrontierResearch.MixedGrid.Tail
