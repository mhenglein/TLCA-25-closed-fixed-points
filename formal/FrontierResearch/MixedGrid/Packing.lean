import FrontierResearch.MixedGrid.Graph

/-! The exposed graph condition alone implies the full two-class count. Repack both labels without presuming a reader for slots. -/
namespace FrontierResearch.MixedGrid.Packing
open T Slots Projection SwapLabels
open _root_.FrontierResearch.ZeroReturn.Probes (compose comp)
open Injective (box boxCongr fst snd fstBox sndBox subBox)
open Graph
local infixl:70 " ·ₗ " => T.app

variable {C H U V J : Closed}

def packed (C a b : Closed) := box (label C a b) (label C b a)
def bundle (C : Closed) : Closed :=
  let x := var (none : Option Empty)
  lam (box (ren some C ·ₗ box (fst x) (snd x)) (ren some C ·ₗ box (snd x) (fst x)))

theorem bundleApply (C a b : Closed) : Beta (label (bundle C) a b) (packed C a b) := by
  apply Beta.trans Beta.root
  simp only [subBox,sub,cancel]
  exact boxCongr (.app .refl (boxCongr (fstBox a b) (sndBox a b)))
    (.app .refl (boxCongr (sndBox a b) (fstBox a b)))

theorem exactBundle (r : Realizes 1 C) : Realizes 1 (bundle C) := by
  intro a b c d
  constructor
  · intro e
    exact (r a b c d).mp (Injective.project ((bundleApply _ _ _).symm.trans
      (e.trans (bundleApply _ _ _)))).1
  · intro e
    have l := (r a b c d).mpr e
    exact (bundleApply _ _ _).trans
      ((boxCongr l (SwapLabels.reverse r l)).trans (bundleApply _ _ _).symm)

def Splits (C U V : Closed) :=
  (∀ X, ∃ a b, Beta (U ·ₗ X) (label C a b) ∧ Beta (V ·ₗ X) (label C b a)) ∧
  ∀ a b, Beta (U ·ₗ packed C a b) (label C a b) ∧ Beta (V ·ₗ packed C a b) (label C b a)

def normalized (H : Closed) : Closed :=
  lam (ren some H ·ₗ box (fst (var none)) (snd (var none)))

theorem normalApply (H X : Closed) : Beta (normalized H ·ₗ X) (cell H (fst X) (snd X)) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox]; exact .refl

theorem split (h : Corrects C H) : ∃ U V, Splits C U V := by
  have a (X : Closed) := (h.1 _ _).transport (normalApply H X)
  obtain ⟨_,_,e⟩ := rangeIff.mp (a Factor.omegaTerm)
  obtain ⟨U,V,t⟩ := Slots.uniform e
  refine ⟨U,V,?_,?_⟩
  · intro X
    obtain ⟨u,v,b⟩ := rangeIff.mp (a X)
    exact ⟨u,v,recover ((t _).symm.trans b)⟩
  · intro x y
    exact recover ((t _).symm.trans ((normalApply _ _).trans
      ((Beta.app .refl (boxCongr (fstBox _ _) (sndBox _ _))).trans (h.2 x y))))

theorem gather (q : Splits C U V) : Corrects C (assemble U V) := by
  constructor
  · intro x y
    obtain ⟨a,b,e,f⟩ := q.1 (box x y)
    exact rangeIff.mpr ⟨_,_,(assembleApply _ _ _).trans (encCongr e f)⟩
  · intro x y
    exact (assembleApply _ _ _).trans (encCongr (q.2 x y).1 (q.2 x y).2)

theorem pairApply (C U V X a b : Closed) (t : Beta (U ·ₗ X) (label C a b))
    (s : Beta (V ·ₗ X) (label C b a)) :
    Beta (fork U V ·ₗ X) (label (bundle C) a b) :=
  (forkApply _ _ _).trans ((boxCongr t s).trans (bundleApply C a b).symm)

theorem scalar (q : Splits C U V) : Single (bundle C) (assemble (fork U V) (fork V U)) := by
  constructor
  · intro X
    obtain ⟨a,b,t,s⟩ := q.1 X
    exact rangeIff.mpr ⟨a,b,(assembleApply _ _ _).trans
      (encCongr (pairApply _ _ _ _ _ _ t s) (pairApply _ _ _ _ _ _ s t))⟩
  · intro a b
    obtain ⟨t,s⟩ := q.2 a b
    exact (Beta.app .refl (bundleApply _ _ _)).trans ((assembleApply _ _ _).trans
      (encCongr (pairApply _ _ _ _ _ _ t s) (pairApply _ _ _ _ _ _ s t)))

theorem recoverGraph (w : Single (bundle C) J) : ∃ U V, Splits C U V := by
  obtain ⟨_,_,e⟩ := rangeIff.mp (w.1 Factor.omegaTerm)
  obtain ⟨U,_,t⟩ := Slots.uniform e
  have f (X : Closed) : ∃ a b, Beta (U ·ₗ X) (packed C a b) := by
    obtain ⟨a,b,u⟩ := rangeIff.mp (w.1 X)
    exact ⟨a,b,(recover ((t _).symm.trans u)).1.trans (bundleApply C a b)⟩
  let V := lam (snd (var (none : Option Empty)))
  have d (X a b : Closed) (b₀ : Beta (U ·ₗ X) (packed C a b)) :
      Beta (compose projectFirst U ·ₗ X) (label C a b) ∧
      Beta (compose V U ·ₗ X) (label C b a) :=
    ⟨(comp _ _ _).trans ((Beta.app .refl b₀).trans (Beta.root.trans (fstBox _ _))),
     (comp _ _ _).trans ((Beta.app .refl b₀).trans (Beta.root.trans (sndBox _ _)))⟩
  refine ⟨compose projectFirst U,compose V U,fun X => ?_,fun a b => d _ _ _ ?_⟩
  · obtain ⟨a,b,m⟩ := f X
    exact ⟨a,b,d X a b m⟩
  · exact (Beta.app .refl (bundleApply _ _ _).symm).trans
      ((recover ((t _).symm.trans (w.2 a b))).1.trans (bundleApply C a b))

theorem equivalence (C : Closed) :
    (∃ H, Corrects C H) ↔ ∃ J, Single (bundle C) J := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,_,q⟩ := split h
    exact ⟨_,scalar q⟩
  · rintro ⟨_,h⟩
    obtain ⟨_,_,q⟩ := recoverGraph h
    exact ⟨_,gather q⟩

theorem substitution (r : Realizes 1 C) :
    (∃ U V, Laws C U V) ↔ (∃ M, Reads C M) ∧ ∃ J, Single (bundle C) J := by
  rw [equivalent r, equivalence]

end FrontierResearch.MixedGrid.Packing
