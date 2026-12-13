import FrontierResearch.LiteralReturn.Descent

/-! The score of an E-class proves reflection. The four positive families
    of literal links prove preservation and both equations on the data. -/
namespace FrontierResearch.LiteralReturn
open T Stages SwapLabels
open Injective (box boxCongr)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {X Y u v x y a b : Closed} {i : Fin 1}

theorem transportSwap (h : SwapPair i u v) (l : Beta u x) (r : Beta v y) :
    SwapPair i x y := by
  rcases h with h | h
  · exact .inl ⟨l.symm.trans h.1,r.symm.trans h.2⟩
  · exact .inr ⟨l.symm.trans h.1,r.symm.trans h.2⟩

theorem notDiagonal (h : SwapPair i u v) (p : Beta u v) : False := by
  rcases h with h | h
  · exact witnessNe (by omega) (h.1.symm.trans (p.trans h.2))
  · exact witnessNe (by omega) (h.2.symm.trans (p.symm.trans h.1))

theorem flipE (h : PairRel 1 u v x y) : PairRel 1 x y u v := by
  rcases h with h | h | ⟨j,p,q⟩
  · exact .inl ⟨h.1.symm,h.2.symm⟩
  · exact .inr (.inl h.symm)
  · exact .inr (.inr ⟨j,q,p⟩)

theorem transE (l : PairRel 1 u v x y) (r : PairRel 1 x y a b) : PairRel 1 u v a b := by
  rcases l with l | l | ⟨j,t,p⟩ <;> rcases r with r | r | ⟨k,q,h⟩
  · exact .inl ⟨l.1.trans r.1,l.2.trans r.2⟩
  · exact .inr (.inl ⟨l.1.trans (r.1.trans l.2.symm),r.2⟩)
  · exact .inr (.inr ⟨k,transportSwap q l.1.symm l.2.symm,h⟩)
  · exact .inr (.inl ⟨l.1,r.1.symm.trans (l.2.trans r.2)⟩)
  · exact .inr (.inl ⟨l.1,r.2⟩)
  · exact (notDiagonal q l.2).elim
  · exact .inr (.inr ⟨j,t,transportSwap p r.1 r.2⟩)
  · exact (notDiagonal p r.1).elim
  · have e : j = k := by apply Fin.ext; omega
    cases e
    exact .inr (.inr ⟨j,t,h⟩)

theorem classSame (h : PairRel 1 u v x y) :
    PairRel 1 a b u v = PairRel 1 a b x y :=
  propext ⟨fun k => transE k h,fun k => transE k (flipE h)⟩

noncomputable def countClass (a b : Closed) : Score false where
  f u v := Links.mark (PairRel 1 a b u v)
  respects h := congrArg Links.mark (classSame h)
  reads _ _ e := congrArg Links.mark (classSame (.inl (e rfl)))

theorem reflects (s : Script c) (h : Beta (label (op c 0) u v) (label (op c 0) x y)) :
    PairRel 1 u v x y := by
  obtain ⟨_,p,q⟩ := churchRosser.mp ((labels c _ _).symm.trans (h.trans (labels c _ _)))
  have t := s.compareValues (countClass u v) p q ⟨.refl _,fun _ => rfl⟩
  have g : PairRel 1 u v u v := .inl ⟨.refl,.refl⟩
  by_cases e : PairRel 1 u v x y
  · exact e
  · simp [countClass,Links.mark,g,e] at t

def Link (c : Data) (X Y : Closed) := ∃ k, Beta X (entry c k) ∧ Beta Y (twice c k)

structure Covers (c : Data) : Prop where
  diag : ∀ u, Link c (raw u u) (raw ident ident)
  swap : Link c (raw (witness 0) (witness 1)) (raw (witness 1) (witness 0))
  forward : ∀ u v, Link c (box (dataAt c u v) (witness 1)) (raw u v)
  backward : ∀ u v, Link c (box (dataAt c v u) (witness 2)) (raw u v)

theorem linked (g : Link c X Y) : Beta (J c X) (J c Y) := by
  obtain ⟨k,l,r⟩ := g
  have a : Beta (classifier c ·ₗ X) (J c X) := .root
  have b : Beta (classifier c ·ₗ Y) (J c Y) := .root
  exact a.symm.trans ((Beta.app .refl l).trans
    ((Links.realize c k).trans ((Beta.app .refl r.symm).trans b)))

theorem congrValue (c : Data) (a : Beta u x) (b : Beta v y) :
    Beta (value c u v) (value c x y) := by
  have l : Beta (classifier c ·ₗ raw u v) (value c u v) := .root
  exact l.symm.trans ((Beta.app .refl (boxCongr (boxCongr a b) .refl)).trans .root)

theorem swapValue (g : Covers c) (h : SwapPair i u v) :
    Beta (value c u v) (value c (witness 0) (witness 1)) := by
  have f : i.val + 1 = 1 := by omega
  unfold SwapPair at h
  rw [f] at h
  rcases h with t | t
  · exact congrValue c t.1 t.2
  · exact (congrValue c t.1 t.2).trans (linked g.swap).symm

theorem preserves (g : Covers c) (h : PairRel 1 u v x y) :
    Beta (value c u v) (value c x y) := by
  rcases h with t | t | ⟨_,p,q⟩
  · exact congrValue c t.1 t.2
  · exact (congrValue c .refl t.1.symm).trans ((linked (g.diag u)).trans
      (((linked (g.diag x)).symm.trans (congrValue c .refl t.2))))
  · exact (swapValue g p).trans (swapValue g q).symm

theorem kernel (s : Script c) (g : Covers c) : Realizes 1 (op c 0) :=
  fun u v x y => ⟨reflects s,fun h =>
    (labels c u v).trans ((preserves g h).trans (labels c x y).symm)⟩

theorem dataEquations (g : Covers c) (u v : Closed) :
    Beta (op c 1 ·ₗ Projection.out (op c 0) u v) (label (op c 0) u v) ∧
    Beta (op c 2 ·ₗ Projection.out (op c 0) u v) (label (op c 0) v u) := by
  constructor
  · exact (Beta.app .refl (outs c u v)).trans ((applyOp c 1 _).trans
      ((linked (g.forward u v)).trans (labels c u v).symm))
  · exact (Beta.app .refl (outs c u v)).trans ((applyOp c 2 _).trans
      ((linked (g.backward v u)).trans (labels c v u).symm))

end FrontierResearch.LiteralReturn
