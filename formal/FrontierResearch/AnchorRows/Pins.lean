import FrontierResearch.TheoryReturn.Anchors

/-! Allow agreement on a selected set of data before asking about the whole range. -/
namespace FrontierResearch.AnchorRows.Pins
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
local infixl:70 " ·ₗ " => T.app

abbrev Rel := Pair → Pair → Prop
abbrev Rule := Closed → Pair → Prop
abbrev C (c : Stages.Data) := op c 0
abbrev lab (c : Stages.Data) (p : Pair) := value c p.1 p.2
abbrev Z (c : Stages.Data) (p : Pair) := dataAt c p.1 p.2
abbrev Dtag (p : Pair) := raw p.1 p.2
abbrev R (c : Stages.Data) := assemble (op c 3) (op c 4)
abbrev F (c : Stages.Data) := after (R c)
structure SetOfPairs where
  mem : Pair → Prop
  sat : ∀ {p q}, E p q → mem p → mem q
  rev : ∀ {p}, mem p → mem p.swap

structure Stable (r : Rel) : Prop where
  base : ∀ {p q}, E p q → r p q
  sym : ∀ {p q}, r p q → r q p
  join : ∀ {p q t}, r p q → r q t → r p t
  rev : ∀ {p q}, r p q → r p.swap q.swap

def On (c : Stages.Data) (s : SetOfPairs) (X : Closed) :=
  ∃ p, s.mem p ∧ Beta X (Z c p)
/-- The only permitted extra identifications are witnessed on selected data. -/
def Bound (c : Stages.Data) (s : SetOfPairs) : Rel := fun p q =>
  E p q ∨ (s.mem p ∧ s.mem q ∧ Beta (Z c p) (Z c q))
def Tracks (c : Stages.Data) (s : SetOfPairs) (f : Rule) :=
  ∀ {X Y p q}, f X p → f Y q → Beta X Y →
    E p q ∨ ((s.mem p ∧ Beta X (Z c p)) ∧ (s.mem q ∧ Beta Y (Z c q)))
def Gives (c : Stages.Data) (f : Rule) :=
  ∀ {X p}, f X p → Link c (box X (witness 3)) (Dtag p) ∧
    Link c (box X (witness 4)) (Dtag p.swap)

structure Supply (c : Stages.Data) (s : SetOfPairs) (f : Rule) : Prop where
  covers : Covers c
  rows : Gives c f
  total : ∀ X, ∃ p, f X p
  pin : ∀ {p}, s.mem p → f (Z c p) p
  agrees : Tracks c s f

variable {c : Stages.Data} {s : SetOfPairs} {p q t : Pair} {f : Rule} {X Y : Closed}
theorem refl (p : Pair) : E p p := .inl ⟨.refl,.refl⟩
theorem stableE : Stable E :=
  ⟨id,flipE,transE,pairRelReverse⟩
theorem move (g : Covers c) (e : E p q) : Beta (Z c p) (Z c q) :=
  encCongr (preserves g e) (preserves g (pairRelReverse e))
theorem turn (b : Beta (Z c p) (Z c q)) : Beta (Z c p.swap) (Z c q.swap) :=
  encCongr (recover b).2 (recover b).1

theorem stable (g : Covers c) (s : SetOfPairs) : Stable (Bound c s) := by
  refine ⟨fun h => .inl h,?_,?_,?_⟩
  · rintro p q (h|⟨l,r,b⟩)
    · exact .inl (flipE h)
    · exact .inr ⟨r,l,b.symm⟩
  · rintro p q t (h|⟨l,r,b⟩) (w|⟨u,v,d⟩)
    · exact .inl (transE h w)
    · exact .inr ⟨s.sat (flipE h) u,v,(move g h).trans d⟩
    · exact .inr ⟨l,s.sat w r,b.trans (move g w)⟩
    · exact .inr ⟨l,v,b.trans d⟩
  · rintro p q (h|⟨l,r,b⟩)
    · exact .inl (pairRelReverse h)
    · exact .inr ⟨s.rev l,s.rev r,turn b⟩

theorem bounds (a : Tracks c s f) (h : f X p) (i : f Y q) (e : Beta X Y) : Bound c s p q := by
  rcases a h i e with w|⟨⟨u,l⟩,v,r⟩
  · exact .inl w
  · exact .inr ⟨u,v,l.symm.trans (e.trans r)⟩

theorem both (a : Gives c f) (h : f X p) :
    Beta (op c 3 ·ₗ X) (lab c p) ∧ Beta (op c 4 ·ₗ X) (lab c p.swap) :=
  ⟨(applyOp c 3 X).trans (linked (a h).1),(applyOp c 4 X).trans (linked (a h).2)⟩

theorem act (a : Gives c f) (h : f X p) : Beta (R c ·ₗ X) (Z c p) :=
  (assembleApply _ _ _).trans (encCongr (both a h).1 (both a h).2)

theorem full (a : Supply c s f) (X : Closed) :
    ∃ u v, Beta (op c 3 ·ₗ X) (label (C c) u v) ∧ Beta (op c 4 ·ₗ X) (label (C c) v u) := by
  obtain ⟨p,w⟩ := a.total X
  obtain ⟨l,r⟩ := both a.rows w
  exact ⟨_,_,l.trans (labels c _ _).symm,r.trans (labels c _ _).symm⟩

theorem keeps (a : Supply c s f) (h : On c s X) : Fixed (R c) X := by
  obtain ⟨_,p,e⟩ := h
  exact (Beta.app .refl e).trans ((act a.rows (a.pin p)).trans e.symm)

theorem swapped (h : Beta X (Z c p)) : Beta (L ·ₗ X) (Z c p.swap) :=
  (Beta.app .refl h).trans (swap _ _)

theorem action (a : Supply c s f) (h : On c s X) : Beta (F c ·ₗ X) (L ·ₗ X) :=
  (afterApply _ _).trans (Beta.app .refl (keeps a h))

theorem onPin (a : Supply c s f) (h : s.mem p) :
    Beta (op c 3 ·ₗ TheoryReturn.Anchors.point (C c) p) (name (C c) p) ∧
    Beta (op c 4 ·ₗ TheoryReturn.Anchors.point (C c) p) (name (C c) p.swap) := by
  obtain ⟨l,r⟩ := both a.rows (a.pin h)
  exact ⟨(Beta.app .refl (outs c _ _)).trans (l.trans (labels c _ _).symm),
    (Beta.app .refl (outs c _ _)).trans (r.trans (labels c _ _).symm)⟩

def all : SetOfPairs := ⟨fun _ => True, fun _ _ => trivial,fun _ => trivial⟩
theorem laws (a : Supply c all f) : Laws (C c) (op c 3) (op c 4) :=
  ⟨full a,fun u v => (onPin a (p := (u,v)) trivial).1⟩

end FrontierResearch.AnchorRows.Pins
