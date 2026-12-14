import FrontierResearch.AnchoredTags.Escape

/-! Collapse all passing calls to the first anchor. On the entire domain
there are infinitely many different fixed points outside every productive component. -/
namespace FrontierResearch.AnchoredTags.Result
open T Stages Slots LiteralReturn Probe Calls Table Choices
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open ClosedChoices.Peel (Pass Both peel toBody toTerm)
open DuplicationGroups.Unary (Productive)
open Projection (InRange pointAt)
open Injective (it itSub box)
open Unary (turn)

def Connect (c : Data) (X : Closed) :=
  Link c (box X (witness 1)) (raw ident ident) ∧
  Link c (box X (witness 2)) (raw ident ident)

theorem attach (h : ∀ t, Connect c (family c t)) : Attached c :=
  fun t => ⟨linked (h t).1,linked (h t).2⟩

theorem immediate (h : Connect c X) : Beta (Unary.F c ·ₗ X) (anchor c) := by
  have e : Beta (rawPair c X) (anchor c) := encCongr (linked h.1) (linked h.2)
  exact (turn c _).sound.trans ((wraps _).symm.trans
    ((Beta.app .refl e).trans (swap _ _)))

theorem collapse (h : ∀ y, Pass y → Connect c (y ·ₗ Unary.F c)) (p : Pass Y) :
    Beta (Y ·ₗ Unary.F c) (anchor c) := by
  obtain ⟨q,w,d⟩ := peel (toBody p)
  have a : Beta (Y ·ₗ Unary.F c) (Unary.F c ·ₗ sub (plug (Unary.F c)) q) := by
    simpa only [call,sub,cancel,fresh,plug] using
      (Canonical.pathSub w (plug (Unary.F c))).red.sound
  exact a.trans ((Beta.app .refl Beta.root.symm).trans (immediate (h _ (toTerm d))))

theorem act (c : Data) (X : Closed) :
    Beta (Unary.F c ·ₗ X) (candidate c ·ₗ X) :=
  (turn c X).sound.trans (action c X).symm

theorem both (d : Covers c) (r : SwapLabels.Realizes 1 (op c 0)) (x : Closed) :
    InRange (op c 0) x ∧ Fixed (Unary.F c) x ↔
      ∃ i : Fin 2, Beta x (pointAt (op c 0) i) := by
  apply Iff.trans _ (Projection.restrictedIff r x)
  constructor
  · rintro ⟨t,k⟩
    exact ⟨t,(onData d t).symm.trans ((act c x).symm.trans k)⟩
  · rintro ⟨t,k⟩
    exact ⟨t,(act c x).trans ((onData d t).trans k)⟩

theorem fixed (c : Data) (i : Nat) : Fixed (Unary.F c) (Skew.point c i) :=
  (act c _).trans (Skew.fixed c i)

variable (s : ListData (full c))
include s

theorem onDataOnly (d : Covers c) :
    Projection.Exactly (fun x => InRange (op c 0) x ∧ Fixed (Unary.F c) x) 2 :=
  ⟨_,Projection.pointAtDistinct (exactKernel s d),both d (exactKernel s d)⟩

theorem infinite : Infinite (Unary.F c) := by
  refine ⟨Skew.point c,fixed c,?_⟩
  intro i j h
  exact Classical.byContradiction fun ne => Escape.disjoint s (.inr ⟨j,ne,rfl⟩) h

theorem missed (i : Nat) {p : Body} (h : Productive p) :
    ¬ Histories.Meet (Unary.F c) (sub (plug (Unary.F c)) p) (Skew.point c i) := by
  rintro ⟨k,j,d⟩
  have e := d.trans (Tail.fixedIter (fixed c i) j)
  have t : State c (it (Unary.F c) k (sub (plug (Unary.F c)) p)) := by
    refine .inl ⟨_,ClosedChoices.Main.prepend h k,?_⟩
    rw [itSub]
    rfl
  exact Escape.disjoint s (.inl (.inl t)) e.symm

end FrontierResearch.AnchoredTags.Result
