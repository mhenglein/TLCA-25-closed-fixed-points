import FrontierResearch.SuffixReturn.Table

/-! Both labels for each prescribed answer, on all closed inputs.
    The uniqueness proof takes an arbitrary closed endomorphism. -/
namespace FrontierResearch.SuffixReturn.Maps
open T Stages Slots LiteralReturn SwapLabels Projection Rules Table
open Injective (box subBox)
local infixl:70 " ·ₗ " => T.app

def Printed {c : Data} {f : Family} (s : ListData c f) (X Y : Closed) :=
  ∃ k, Beta X (s.print (k,false)) ∧ Beta Y (s.print (k,true))

def Incoming (c : Data) (f : Family) :=
  ∀ {j X p}, f.graph j X p → ∀ b, Link c (tag j b X) (raw (side b p).1 (side b p).2)

def Total (f : Family) (j : Nat) := ∀ X, ∃ p, f.graph j X p

def answer (c : Data) (j : Nat) (b : Bool) : Closed :=
  lam (ren some (op c (kind b)) ·ₗ box (BohmSeed.tag j) (var none))

def both (c : Data) (j : Nat) (b : Bool) :=
  assemble (answer c j b) (answer c j (!b))

variable {c : Data} {f : Family} {p q : Pair} {j : Nat} {X Y H F : Closed} {b : Bool}

theorem toLink {s : ListData c f} (a : Printed s X Y) : Link c X Y := by
  obtain ⟨k,l,r⟩ := a
  exact ⟨k,l.trans (Dispatch.reaches (s.builds (k,false))).sound.symm,
    r.trans (Dispatch.reaches (s.builds (k,true))).sound.symm⟩

theorem answerApply (i : Incoming c f) (a : f.graph j X p) (b : Bool) :
    Beta (answer c j b ·ₗ X) (label (op c 0) (side b p).1 (side b p).2) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox,BohmSeed.tagSub]
  exact (applyOp c (kind b) _).trans ((linked (i a b)).trans (labels _ _ _).symm)

theorem bothApply (i : Incoming c f) (a : f.graph j X p) (b : Bool) :
    Beta (both c j b ·ₗ X) (datum c (side b p)) := by
  apply (assembleApply _ _ _).trans
  cases b <;> exact encCongr (answerApply i a _) (answerApply i a _)

theorem joint (i : Incoming c f) (t : Total f j) (X : Closed) :
    ∃ u v, Beta (answer c j false ·ₗ X) (label (op c 0) u v) ∧
      Beta (answer c j true ·ₗ X) (label (op c 0) v u) := by
  obtain ⟨p,a⟩ := t X
  exact ⟨p.1,p.2,answerApply i a false,answerApply i a true⟩

theorem datumE (g : Covers c) (a : E p q) : Beta (datum c p) (datum c q) :=
  (outs c _ _).trans ((encCongr (preserves g a) (preserves g (pairRelReverse a))).trans
    (outs c _ _).symm)

def Follows (c : Data) (f : Family) (j : Nat) (b : Bool) (H F : Closed) :=
  ∀ X, ∃ p, Accept f j b (H ·ₗ X) p ∧ Beta (F ·ₗ X) (datum c p)

theorem chosen (i : Incoming c f) (t : Total f j) (b : Bool) {H F : Closed}
    (e : ∀ X, Beta (F ·ₗ X) (both c j b ·ₗ (H ·ₗ X))) :
    Follows c f j b H F := by
  intro X
  obtain ⟨p,a⟩ := t (H ·ₗ X)
  exact ⟨side b p,⟨p,a,.inl ⟨.refl,.refl⟩⟩,(e X).trans (bothApply i a b)⟩

theorem atFixed (g : Realizes 1 (op c 0)) (a : Follows c f j b H F) (e : Fixed F X) :
    ∃ p, Beta X (datum c p) ∧ Accept f j b (H ·ₗ datum c p) p := by
  obtain ⟨p,_,u⟩ := a X
  have v := e.symm.trans u
  obtain ⟨q,⟨r,l,m⟩,w⟩ := a (datum c p)
  have h := (recover (u.symm.trans ((Beta.app .refl v).trans w))).1
  exact ⟨p,v,r,l,transE m (flipE ((g _ _ _ _).mp h))⟩

theorem unique (s : ListData c f) (z : Close c f) (h : Requests c f) (g : Covers c)
    (a : Follows c f j b H F) : Unique F := by
  have r := exactKernel s z h g
  refine ⟨_,pointFixed F,fun X e => ?_⟩
  obtain ⟨p,l,x⟩ := atFixed r a e
  obtain ⟨q,t,y⟩ := atFixed r a (pointFixed F)
  exact l.trans ((datumE g (one h x y)).trans t.symm)

theorem oldInput {G : Closed} (g : Realizes 1 G)
    (a : Beta X (out G p.1 p.2)) (d : Beta Y (out G q.1 q.2)) (r : Beta X Y) : E p q :=
  (g _ _ _ _).mp (recover (a.symm.trans (r.trans d))).1

theorem noInverse (h : Requests c f) {G : Closed}
    (row : ∀ {X : Closed} {a : Pair}, Beta X (out G a.1 a.2) → Accept f j false X a)
    (l : Beta (H ·ₗ datum c p) (out G p.1 p.2)) (r : Beta (H ·ₗ datum c q) (out G q.1 q.2)) :
    E p q := one h (row l) (row r)

end FrontierResearch.SuffixReturn.Maps
