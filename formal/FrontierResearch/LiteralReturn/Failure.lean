import FrontierResearch.LiteralReturn.Kernel

/-! A negative control independent of which return maps are proposed.
    Only two equations on the data and one value in the label range
    are needed. -/
namespace FrontierResearch.LiteralReturn
open T Stages Slots SwapLabels Projection PairedReturn.Marks PairedReturn.Read
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {M N u v x y : Closed} {j : Nat}

theorem singleton (b : 1 < j) (p : PairRel 1 (witness 0) (witness j) u v) :
    Beta (witness 0) u ∧ Beta (witness j) v := by
  rcases p with p | p | ⟨i,p,_⟩
  · exact p
  · have e := witnessDistinct _ _ p.1
    omega
  · rcases p with p | p <;> have e := witnessDistinct _ _ p.2 <;> omega

theorem probeMove (b : 1 < j) (l : Meet u x) (r : Meet v y)
    (p : PairRel 1 (witness 0) (witness j) u v) :
    PairRel 1 (witness 0) (witness j) x y := by
  obtain ⟨a,d⟩ := singleton b p
  exact .inl ⟨(witnessMeet (l.left a.symm)).symm,(witnessMeet (r.left d.symm)).symm⟩

noncomputable def countProbe (b : 1 < j) : Score true where
  f u v := Links.mark (PairRel 1 (witness 0) (witness j) u v)
  respects h := congrArg Links.mark (classSame h)
  reads l r _ := congrArg Links.mark
    (propext ⟨probeMove b l r,probeMove b l.symm r.symm⟩)

theorem forced (s : Script c) (b : 1 < j)
    (p : Beta (M ·ₗ out (op c 0) (witness 0) (witness j))
      (label (op c 0) (witness 0) (witness j)))
    (q : Beta (M ·ₗ enc ident ident) (label (op c 0) u v)) : Beta (witness j) v := by
  obtain ⟨_,_,l,r,h⟩ := (inputs M (label (op c 0) (witness 0) (witness j))
    (label (op c 0) (witness j) (witness 0))).change
      (p.trans (labels c _ _)) (q.trans (labels c _ _))
  have e := s.compareValues (countProbe b) l r ⟨h,by simp⟩
  have g : PairRel 1 (witness 0) (witness j) (witness 0) (witness j) :=
    .inl ⟨.refl,.refl⟩
  by_cases t : PairRel 1 (witness 0) (witness j) u v
  · exact (singleton b t).2
  · simp [countProbe,Links.mark,g,t] at e

def ReturnsAt (c : Data) (M : Closed) (j : Nat) :=
  Beta (M ·ₗ out (op c 0) (witness 0) (witness j))
    (label (op c 0) (witness 0) (witness j))

theorem noThird (s : Script c) (a : ReturnsAt c M 2) (b : ReturnsAt c M 3)
    (q : Beta (M ·ₗ enc ident ident) (label (op c 0) u v)) : False :=
  witnessNe (i := 2) (j := 3) (by decide)
    ((forced s (by decide) a q).trans (forced s (by decide) b q).symm)

theorem noLaws (s : Script c) (M N : Closed) : ¬ Laws (op c 0) M N := by
  intro h
  obtain ⟨_,_,q,_⟩ := h.1 (enc ident ident)
  exact noThird s (h.2 _ _) (h.2 _ _) q

theorem noRetraction (s : Script c) (R : Closed) : ¬ Retracts (op c 0) R := by
  intro h
  obtain ⟨M,N,t⟩ := necessary h
  exact noLaws s M N t

theorem control (s : Script c) (g : Covers c) :
    Realizes 1 (op c 0) ∧
    Exactly (fun X => InRange (op c 0) X ∧ Fixed L X) 2 ∧
    (∀ u v, Beta (op c 1 ·ₗ out (op c 0) u v) (label (op c 0) u v) ∧
      Beta (op c 2 ·ₗ out (op c 0) u v) (label (op c 0) v u)) ∧
    (∀ u v, ¬ Beta (op c 1 ·ₗ enc ident ident) (label (op c 0) u v)) ∧
    ∀ M N, ¬ Laws (op c 0) M N :=
  ⟨kernel s g,restricted (kernel s g),dataEquations g,
    fun _ _ => noThird s (dataEquations g _ _).1 (dataEquations g _ _).1,noLaws s⟩

end FrontierResearch.LiteralReturn
