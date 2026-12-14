import FrontierResearch.LabelFibers.Exclusion

/-! Counts for the extra pair of maps in both orders. The two requested links enforce a single fixed class without assuming the kernel. -/
namespace FrontierResearch.LabelFibers.ReturnTest
open T Slots Projection SwapLabels SuffixReturn.Rules TheoryReturn.Anchors Move Catalog
open Injective (box)
open LiteralReturn (op)
open Stages (Data)
local infixl:70 " ·ₗ " => T.app

abbrev C (c : Data) := op c 0
abbrev Z (c : Data) (p : Pair) := TheoryReturn.Anchors.point (C c) p
abbrev D (p : Pair) := LiteralReturn.raw p.1 p.2
def cells (c : Data) (p : Pair) : Pair := (name (C c) p,name (C c) p.swap)
def Knots (c : Data) :=
  ∀ p b, E (side b (cells c p)) p →
    LiteralReturn.Link c (D p) (D diag) ∧ LiteralReturn.Link c (D p.swap) (D diag)
def Give (c : Data) (f : Rule) := ∀ {Y p}, f Y p →
  LiteralReturn.Link c (box Y (witness 3)) (D p) ∧
  LiteralReturn.Link c (box Y (witness 4)) (D p.swap)
def combine (c : Data) (b : Bool) :=
  if b then assemble (op c 4) (op c 3) else assemble (op c 3) (op c 4)

variable {c : Data} {f : Rule} {p q : Pair} {Y : Closed} {b : Bool}

theorem positive (l : LiteralReturn.Link c (D p) (D q)) : Beta (name (C c) p) (name (C c) q) :=
  (LiteralReturn.labels _ _ _).trans ((LiteralReturn.linked l).trans (LiteralReturn.labels _ _ _).symm)

theorem safe (w : Knots c) (l : E (side b (cells c p)) p) : E p diag := by
  obtain ⟨u,v⟩ := w _ _ l
  have h : Beta (name (C c) p) (name (C c) p.swap) := (positive u).trans (positive v).symm
  have e : E (side b (cells c p)) diag := by
    cases b
    · exact .inr (.inl ⟨h,.refl⟩)
    · exact .inr (.inl ⟨h.symm,.refl⟩)
  exact LiteralReturn.transE (LiteralReturn.flipE l) e

theorem bothAt (u : Give c f) (a : f Y p) : BothAt (C c) (op c 3) (op c 4) Y p :=
  ⟨(LiteralReturn.applyOp _ _ _).trans ((LiteralReturn.linked (u a).1).trans
    (LiteralReturn.labels _ _ _).symm),(LiteralReturn.applyOp _ _ _).trans
    ((LiteralReturn.linked (u a).2).trans (LiteralReturn.labels _ _ _).symm)⟩

theorem range (u : Give c f) (t : ∀ X, ∃ p, f X p) (d : Hybrid.TotalSlots f) :
    Full (C c) (op c 3) (op c 4) ∧ Contrasts.rawAtSlots (C c) (op c 3) (op c 4) := by
  refine ⟨?_,fun a b => bothAt u (d a b)⟩
  intro X
  obtain ⟨p,v⟩ := t X
  exact ⟨p,bothAt u v⟩

theorem evaluate (u : Give c f) (a : f Y p) (b : Bool) :
    Beta (combine c b ·ₗ Y) (Z c (side b p)) := by
  obtain ⟨l,r⟩ := bothAt u a
  cases b
  · exact (assembleApply _ _ _).trans (encCongr l r)
  · exact (assembleApply _ _ _).trans (encCongr r l)

theorem fixed (u : Give c f) (t : ∀ X, ∃ p, f X p) (d : Hybrid.TotalSlots f)
    (h : Realizes 1 (C c)) (w : Knots c) (v : Fixed (combine c b) Y) : Beta Y (Z c diag) := by
  obtain ⟨p,a⟩ := t Y
  let q := side b p
  have l : Beta Y (Z c q) := v.symm.trans (evaluate u a b)
  have e : Beta (Z c (side b (cells c q))) (Z c q) := (evaluate u
    (d (name (C c) q) (name (C c) q.swap)) b).symm.trans
    ((Beta.app .refl l.symm).trans (v.trans l))
  have r := safe w (p := q) (b := b) ((h _ _ _ _).mp (recover e).1)
  have k : Beta (name (C c) q) (name (C c) diag) := (h _ _ _ _).mpr r
  exact l.trans (encCongr k (SwapLabels.reverse h k))

theorem unique (u : Give c f) (t : ∀ X, ∃ p, f X p) (d : Hybrid.TotalSlots f)
    (h : Realizes 1 (C c)) (w : Knots c) (b : Bool) : Unique (combine c b) := by
  have z := pointFixed (combine c b)
  exact ⟨_,z,fun _ e => (fixed u t d h w e).trans (fixed u t d h w z).symm⟩

theorem opposite (c : Data) (x : Closed) :
    Beta (after (combine c false) ·ₗ x) (combine c true ·ₗ x) :=
  (afterApply _ _).trans ((Beta.app .refl (assembleApply _ _ _)).trans
    ((swap _ _).trans (assembleApply _ _ _).symm))

end FrontierResearch.LabelFibers.ReturnTest
