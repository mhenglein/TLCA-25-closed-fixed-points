import FrontierResearch.AnchorRows.Coverage
import FrontierResearch.ZeroReturn.Sequence

/-! Orientation of the last arguments prevents coverage on any proper selection. -/
namespace FrontierResearch.AnchorRows.Markers
open T Factor Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins Feedback Coverage
open OpenLabels.Wait (Zero slotZero)
local infixl:70 " ·ₗ " => T.app

variable {c : Stages.Data} {s : SetOfPairs} {g : Rule} {p q : Pair}
  {i j : Nat} {X Y : Closed}

def marker (i : Nat) (b : Bool) := box (if b then const (witness 0) else K) (witness i)

theorem separate (e : Beta (marker i false) (marker j true)) : False := by
  have h := (project e).1
  cases rigidBeta (normalRigid (m := (K : Closed)) (by rfl))
    (normalRigid (m := const (witness 0)) (by rfl)) h

theorem index {b b' : Bool} (e : Beta (marker i b) (marker j b')) : i = j :=
  witnessDistinct _ _ (project e).2

theorem noWitness (z : Zero X) (i : Nat) : ¬ Beta X (witness i) := by
  intro h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  cases Rigid.eq (rigidLam (rigidSpine _ i)) r
  exact z _ l

variable (d : Search c s)
structure Marked : Prop where
  data : ∀ {i}, Idle d i → ∃ w, Zero w ∧
    Beta (d.ans i).1 (w ·ₗ marker i false) ∧ Beta (d.ans i).2 (w ·ₗ marker i true)

variable (h : Marked d)
include h

theorem regular (a : Idle d i) (e : E (d.ans i) p) :
    Beta (d.ans i).1 p.1 ∧ Beta (d.ans i).2 p.2 := by
  obtain ⟨_,z,l,r⟩ := h.data a
  rcases e with k|k|⟨_,k,_⟩
  · exact k
  · exact (separate (ZeroReturn.Sequence.cancelBoth z z (l.symm.trans (k.1.trans r))).2).elim
  · rcases k with k|k <;> exact (noWitness (slotZero z _) _ (l.symm.trans k.1)).elim

theorem different (a : Idle d i) (b : Idle d j) (e : E (d.ans i) (d.ans j)) : i = j := by
  obtain ⟨_,z,l,_⟩ := h.data a
  obtain ⟨_,w,r,_⟩ := h.data b
  exact index (ZeroReturn.Sequence.cancelBoth z w (l.symm.trans ((regular d h a e).1.trans r))).2

theorem ordered (a : Idle d i) (b : Idle d j) : ¬ E (d.ans i) (d.ans j).swap := by
  intro e
  obtain ⟨_,z,l,_⟩ := h.data a
  obtain ⟨_,w,_,r⟩ := h.data b
  exact separate (ZeroReturn.Sequence.cancelBoth z w (l.symm.trans ((regular d h a e).1.trans r))).2

omit h in
theorem unselected (no : ¬ s.mem p) (l : lists (rows d) p) : ∃ i, Idle d i ∧ E p (d.ans i) := by
  obtain ⟨_,q,v,e⟩ := l
  rcases branch d v with ⟨k,_⟩|⟨_,u,_,r⟩
  · exact (no (s.sat (flipE e) k)).elim
  · exact ⟨_,u,transE e r⟩

theorem gap (no : ¬ s.mem p) : ¬ lists (rows d) p ∨ ¬ lists (rows d) p.swap := by
  by_cases k : lists (rows d) p
  · apply Or.inr
    intro v
    obtain ⟨i,w,r⟩ := unselected d no k
    obtain ⟨j,y,u⟩ := unselected d (p := p.swap) (fun m => no (s.rev m)) v
    exact ordered d h w y (transE (flipE r) (pairRelReverse u))
  · exact .inl k

variable (t : Table.Tape c g) (sub : Table.Subrow g (rows d))
include sub in
theorem omits (no : ¬ s.mem p) : ∃ q, ¬ lists g q := by
  rcases gap d h no with a|a
  · exact ⟨p,fun ⟨_,_,x,y⟩ => a ⟨_,_,sub x,y⟩⟩
  · exact ⟨p.swap,fun ⟨_,_,x,y⟩ => a ⟨_,_,sub x,y⟩⟩

variable (m : Invariant.Marks c) (z : Searches c g)
include t sub m z

theorem criterion :
    Local c ↔ ∀ p, s.mem p := by
  constructor
  · intro l p
    apply Classical.byContradiction
    intro no
    obtain ⟨_,k⟩ := omits d h sub no
    exact k (coverage t m z l _)
  · intro y p q x _
    exact Orbit.underLaws ((Count.lawsIff d t sub ⟨_,y diag⟩).mpr y) p q (Orbit.probe x)

theorem replacement :
    (∃ U V, Laws (C c) U V) ↔ ∀ p, s.mem p := by
  constructor
  · rintro ⟨U,V,a⟩
    exact (criterion d h t sub m z).mp (fun p q x _ => Orbit.underLaws a p q (Orbit.probe x))
  · exact fun y => ⟨_,_,(Count.lawsIff d t sub ⟨_,y diag⟩).mpr y⟩

theorem noRetraction (no : ¬ s.mem p) : ¬ Retracts (C c) X :=
  fun a => no ((replacement d h t sub m z).mp (Projection.necessary a) _)

end FrontierResearch.AnchorRows.Markers
