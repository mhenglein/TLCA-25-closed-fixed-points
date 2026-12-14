import FrontierResearch.MixedGrid.Controls
import FrontierResearch.MixedGrid.Tail

/-! If a single label never suffices uniformly, row and column feedback must both admit additional solutions. -/
namespace FrontierResearch.MixedGrid.Rows
open T Slots Projection SwapLabels
open _root_.FrontierResearch.ZeroReturn.Probes (compose comp)
open Injective (box subBox)
open Graph Packing Controls _root_.FrontierResearch.MixedGrid.Tail ZeroReturn.Sequence
local infixl:70 " ·ₗ " => T.app

variable {C U V : Closed} {w : Nat → Closed}

def row (V : Closed) : Closed :=
  lam (lam (ren some (ren some V) ·ₗ box (var (some none)) (var none)))

theorem rowApply (V X Y : Closed) : Beta (row V ·ₗ X ·ₗ Y) (V ·ₗ box X Y) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [sub,sub,subBox,BohmSeed.shift]
  apply Beta.trans Beta.root
  simp only [sub,subBox,up,plug,cancel]
  exact .refl

def response (V : Closed) := compose Stages.Y (row V)
def companion (U V : Closed) := unary U (response V)

theorem responds (V X : Closed) :
    Beta (V ·ₗ box X (response V ·ₗ X)) (response V ·ₗ X) := by
  have e := comp (Stages.Y : Closed) (row V) X
  exact (rowApply _ _ _).symm.trans
    ((Beta.app .refl e).trans ((Stages.fixedUnroll _).red.sound.symm.trans e.symm))

theorem agrees (r : Realizes 1 C) (s : Splits C U V) (x : Closed) :
    (Beta (response V ·ₗ atRoot C x) (atRoot C x) → correct C (companion U V) x) ∧
    (Beta (companion U V ·ₗ atRoot C x) (atRoot C x) → correct C (response V) x) := by
  let t := atRoot C x
  obtain ⟨a,b,f,g⟩ := s.1 (box t (response V ·ₗ t))
  have p := (unaryApply U (response V) t).trans f
  have q := (responds V t).symm.trans g
  exact ⟨fun e => p.trans (SwapLabels.reverse r (q.symm.trans e)),
    fun e => q.trans (SwapLabels.reverse r (p.symm.trans e))⟩

def avoids (C x z : Closed) :=
  ¬ Beta z (atRoot C x) ∧ ¬ Beta z (other C x)

def Additional (C U V x : Closed) :=
  let a := atRoot C x
  Beta (V ·ₗ box a (other C x)) (other C x) ∧
  ∃ y z u v, Beta (V ·ₗ box a y) y ∧ Beta (U ·ₗ box a y) z ∧
    Beta y (label C v u) ∧ Beta z (label C u v) ∧ avoids C x y ∧ avoids C x z

theorem late (r : Realizes 1 C) (s : Splits C U V) (g : Universal w)
    (m : ¬ ∃ S, Partner C S) : ∃ n, ∀ i ≥ n, Additional C U V (w i) := by
  obtain ⟨n,t⟩ := Tail.finite g m [response V,companion U V]
  refine ⟨n,?_⟩
  intro i l
  have p := t i l (response V) (by simp)
  have q := t i l (companion U V) (by simp)
  let x := atRoot C (w i)
  obtain ⟨a,b,d,e⟩ := s.1 (box x (response V ·ₗ x))
  have k := agrees r s (w i)
  exact ⟨(s.2 _ _).2,response V ·ₗ x,companion U V ·ₗ x,a,b,responds _ _,
    (unaryApply _ _ _).symm,(responds _ _).symm.trans e,(unaryApply _ _ _).trans d,
    ⟨fun b => q (k.1 b),p⟩,⟨fun b => p (k.2 b),q⟩⟩

def transpose (U : Closed) := compose U turnPair

theorem swapped (s : Splits C U V) : Splits C (transpose V) (transpose U) := by
  constructor
  · intro X
    obtain ⟨a,b,d,e⟩ := s.1 (turnPair ·ₗ X)
    exact ⟨b,a,(comp _ _ _).trans e,(comp _ _ _).trans d⟩
  · intro a b
    obtain ⟨p,q⟩ := s.2 b a
    exact ⟨(comp _ _ _).trans ((Beta.app .refl (turnApply _ _)).trans q),
      (comp _ _ _).trans ((Beta.app .refl (turnApply _ _)).trans p)⟩

theorem both (r : Realizes 1 C) (s : Splits C U V) (g : Universal w) :
    (∃ J, Single C J) ∨ ∃ n, ∀ i ≥ n,
      Additional C U V (w i) ∧ Additional C (transpose V) (transpose U) (w i) := by
  by_cases m : ∃ S, Partner C S
  · obtain ⟨S,t⟩ := m
    exact .inl ⟨_,fromPartner (gather s) t⟩
  obtain ⟨n,h⟩ := late r s g m
  obtain ⟨k,u⟩ := late r (swapped s) g m
  exact .inr ⟨max n k,fun i e => ⟨h i (by omega),u i (by omega)⟩⟩

theorem succeeds (s : Splits C U V) (u : ∀ a b y,
    Beta (V ·ₗ box (label C a b) y) y → Beta y (label C b a)) :
    Single C (unary (assemble U V) (response V)) :=
  fromPartner (gather s) (fun a b => u a b _ (responds _ _))

end FrontierResearch.MixedGrid.Rows
