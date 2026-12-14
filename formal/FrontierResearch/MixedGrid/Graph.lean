import FrontierResearch.ZeroReturn.Sequence

/-! Separate the data reader from correction on two exposed labels. -/
namespace FrontierResearch.MixedGrid.Graph
open T Slots Projection SwapLabels
open _root_.FrontierResearch.ZeroReturn.Probes (compose comp)
open Injective (box boxCongr fst fstBox subBox)
local infixl:70 " ·ₗ " => T.app

variable {C H M R S : Closed}

def Reads (C M : Closed) := ∀ a b, Beta (M ·ₗ out C a b) (label C a b)
def cell (H x y : Closed) := H ·ₗ box x y

/-- A binary operation on all terms, represented with a Church pair. -/
def Corrects (C H : Closed) :=
  (∀ x y, InRange C (cell H x y)) ∧
  ∀ a b, Beta (cell H (label C a b) (label C b a)) (out C a b)

def Single (C H : Closed) :=
  (∀ x, InRange C (H ·ₗ x)) ∧ ∀ a b, Beta (H ·ₗ label C a b) (out C a b)

def Partner (C S : Closed) := ∀ a b, Beta (S ·ₗ label C a b) (label C b a)

def fork (M N : Closed) : Closed :=
  lam (box (ren some M ·ₗ var none) (ren some N ·ₗ var none))

theorem forkApply (M N X : Closed) :
    Beta (fork M N ·ₗ X) (box (M ·ₗ X) (N ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [subBox,sub,cancel]; exact .refl

def repair (M H : Closed) := compose H (fork M (compose M L))

theorem repairApply (M H X : Closed) :
    Beta (repair M H ·ₗ X) (cell H (M ·ₗ X) (M ·ₗ (L ·ₗ X))) :=
  (comp _ _ _).trans (.app .refl ((forkApply _ _ _).trans (boxCongr .refl (comp _ _ _))))

theorem retract (m : Reads C M) (h : Corrects C H) : Retracts C (repair M H) := by
  refine ⟨fun X => (h.1 _ _).transport (repairApply _ _ X),?_⟩
  intro X i
  obtain ⟨a,b,e⟩ := rangeIff.mp i
  exact (repairApply M H X).trans ((Beta.app .refl (boxCongr
    ((Beta.app .refl e).trans (m a b))
    ((Beta.app .refl (exchange e)).trans (m b a)))).trans ((h.2 a b).trans e.symm))

def expose (R : Closed) := compose R ZeroReturn.Probes.form

theorem exposeApply (R x y : Closed) :
    Beta (cell (expose R) x y) (R ·ₗ enc x y) :=
  (comp _ _ _).trans (.app .refl ((ZeroReturn.Probes.formApply _).trans
    (ZeroReturn.Probes.cover _ _)))

theorem exposed (r : Retracts C R) : Corrects C (expose R) :=
  ⟨fun x y => (r.1 _).transport (exposeApply _ x y),
   fun a b => (exposeApply _ _ _).trans (r.2 _ (onRange _ a b))⟩

theorem equivalent (k : Realizes 1 C) :
    (∃ U V, Laws C U V) ↔ (∃ M, Reads C M) ∧ ∃ H, Corrects C H := by
  constructor
  · rintro ⟨U,V,l⟩
    exact ⟨⟨U,l.2⟩,_,exposed (sufficient k l)⟩
  · rintro ⟨⟨M,m⟩,H,h⟩
    exact necessary (retract m h)

theorem count (k : Realizes 1 C) (m : Reads C M) (h : Corrects C H) :
    Exactly (Fixed (after (repair M H))) 2 ∧ ∀ X : Closed,
      Beta (after (repair M H) ·ₗ (after (repair M H) ·ₗ (after (repair M H) ·ₗ X)))
        (after (repair M H) ·ₗ X) :=
  ⟨unrestricted k (retract m h),cube (retract m h)⟩

def unary (H S : Closed) := compose H (fork ident S)

theorem unaryApply (H S X : Closed) : Beta (unary H S ·ₗ X) (cell H X (S ·ₗ X)) :=
  (comp _ _ _).trans (.app .refl ((forkApply _ _ _).trans (boxCongr (identFixed X) .refl)))

theorem fromPartner (h : Corrects C H) (s : Partner C S) : Single C (unary H S) :=
  ⟨fun X => (h.1 _ _).transport (unaryApply H S X),fun a b =>
    (unaryApply _ _ _).trans ((Beta.app .refl (boxCongr .refl (s a b))).trans (h.2 a b))⟩

def projectFirst : Closed := lam (fst (var none))
def ignoreRight (H : Closed) := compose H projectFirst

theorem ignoreApply (H x y : Closed) : Beta (cell (ignoreRight H) x y) (H ·ₗ x) :=
  (comp _ _ _).trans (.app .refl (Beta.root.trans (fstBox _ _)))

theorem fromSingle (h : Single C H) : Corrects C (ignoreRight H) :=
  ⟨fun x y => (h.1 _).transport (ignoreApply H x y),
    fun a b => (ignoreApply _ _ _).trans (h.2 a b)⟩

theorem getPartner (h : Single C H) : ∃ S, Partner C S := by
  obtain ⟨_,_,e⟩ := rangeIff.mp (h.1 Factor.omegaTerm)
  obtain ⟨_,V,g⟩ := Slots.uniform e
  exact ⟨V,fun a b => (recover ((g _).symm.trans (h.2 a b))).2⟩

theorem singleIff (C : Closed) :
    (∃ H, Single C H) ↔ (∃ G, Corrects C G) ∧ ∃ S, Partner C S := by
  constructor
  · rintro ⟨H,h⟩
    exact ⟨⟨_,fromSingle h⟩,getPartner h⟩
  · rintro ⟨⟨G,g⟩,S,s⟩
    exact ⟨_,fromPartner g s⟩

end FrontierResearch.MixedGrid.Graph
