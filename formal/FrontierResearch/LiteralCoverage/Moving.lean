import FrontierResearch.LiteralCoverage.Window

/-! Assign the decoder's result after seeing the successful row. The
three Build hypotheses concern syntax generation, never termination of
a search for a common reduct. -/
namespace FrontierResearch.LiteralCoverage.Moving
open T Data D Histories Exact FiniteSections.Live Develop Menus
open RepresentedActions.TestPair (Find)
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {v t : D → Closed} {m : D → T Unit} {E : T Unit} {W : Closed}

def Can (v : D → Closed) (m : D → T Unit) (t : D → Closed) (R Y : Closed) :=
  ∃ d U, Red R U ∧ Red (v d) (useAt (m d) (unpackAt U)) ∧ Beta Y (OpenLabels.Wait.code (t d))

theorem search (a : Build fun d => syntaxOf (v d))
    (b : Build fun d => syntaxOf (Open.close (m d)))
    (c : Build fun d => syntaxOf (OpenLabels.Wait.code (t d))) : Find (Can v m t) := by
  let wrap := fun x => p (p (p (p x (syntaxOf Factor.J)) (syntaxOf Factor.S))
    (syntaxOf Factor.K)) (syntaxOf Factor.I)
  have w : Build wrap := .pair (.pair (.pair (.pair .input (.fixed _))
    (.fixed _)) (.fixed _)) (.fixed _)
  let equal := fun x s => EnumData.eqD
    (Scripts.run (l (r (r s))) (syntaxOf (v (l s))))
    (Moves.subst0 (r (syntaxOf (Open.close (m (l s)))))
      (wrap (Scripts.run (l (r s)) (l x))))
  let label := fun x s => comparison.verify
    (p (p (r x) (syntaxOf (OpenLabels.Wait.code (t (l s))))) (r (r (r s))))
  have i : Build (fun d => l (r d)) := .left (.right .input)
  have j : Build (fun d => r (r d)) := .right (.right .input)
  have e : Build (pack2 equal) := EnumData.eqBuild.two
    (Scripts.runBuild.two j.right.left (a.after i)) (Moves.substBuild.two
      (b.after i).right (w.after (Scripts.runBuild.two j.left (.left (.left .input)))))
  have f : Build (pack2 label) := comparison.build.after
    (.pair (.pair (.right (.left .input)) (c.after i)) j.right.right)
  refine ⟨fun x s => pick (equal x s) (label x s) (p z z),.casesD e f (.fixed _),?_⟩
  intro R Y
  constructor
  · rintro ⟨d,U,g,h,k⟩
    obtain ⟨u,r₁⟩ := Scripts.runComplete g
    obtain ⟨q,r₂⟩ := Scripts.runComplete h
    obtain ⟨l₁,r₃⟩ := (comparison.correct _ _).mp k
    let s := p d (p u (p q l₁))
    have key : equal (p (syntaxOf R) (syntaxOf Y)) s = z := by
      apply (EnumData.eq_ok _ _).mpr
      simp only [s,l,r,r₁,r₂]
      exact (Open.codeSub (a := m d) (unpackAt U)).symm
    exact ⟨s,by dsimp only; rw [key]; exact r₃⟩
  · rintro ⟨s,h⟩
    dsimp only at h
    cases k : equal (p (syntaxOf R) (syntaxOf Y)) s with
    | p _ _ => rw [k] at h; cases h
    | z =>
      rw [k] at h
      obtain ⟨U,g,u⟩ := Scripts.runSound (l (r s)) R
      obtain ⟨B,d,q⟩ := Scripts.runSound (l (r (r s))) (v (l s))
      have e₁ := (EnumData.eq_ok _ _).mp k
      change Scripts.run (l (r (r s))) (syntaxOf (v (l s))) =
        Moves.subst0 (r (syntaxOf (Open.close (m (l s)))))
          (wrap (Scripts.run (l (r s)) (syntaxOf R))) at e₁
      rw [u,q] at e₁
      have e₂ := syntaxInj (e₁.trans (Open.codeSub (a := m (l s)) (unpackAt U)))
      rw [e₂] at d
      exact ⟨l s,U,g,d,(comparison.correct _ _).mpr ⟨r (r (r s)),h⟩⟩

theorem choose (s : Find (Can v m t))
    (h : ∀ R, OpenLabels.Wait.Zero R →
      ∃ d V, Red (unpackAt R) V ∧ Red (v d) (useAt (m d) V)) :
    ∃ d, Red (v d) (useAt (m d) (t d)) := by
  apply Classical.byContradiction
  intro n
  obtain ⟨f,k,j⟩ := s
  let P := fun R => ∃ Y, Can v m t R Y
  have bad : ZeroReturn.Search.Avoid P := by
    refine ⟨fun w => ∃ s, f (syntaxOf w) s = z,⟨f,k,fun _ => Iff.rfl⟩,?_,?_⟩
    · intro x y e r
      obtain ⟨d,U,u,p,b⟩ := (j x y).mpr r
      have w := restore (u.sound.symm.trans (e.trans b))
      exact n ⟨d,p.trans (Spine.insert _ w)⟩
    · rintro R ⟨Y,d,U,u,p,b⟩
      obtain ⟨i,q⟩ := Interpret.covers Y
      exact ⟨i,(j _ _).mp ⟨d,U,u,p,q.trans b⟩⟩
  obtain ⟨R,z,l⟩ := ZeroReturn.Search.zeroMiss bad
  obtain ⟨d,V,u,p⟩ := h R z
  obtain ⟨U,q,rfl⟩ := peel z u
  exact l ⟨_,d,U,q,p,.refl⟩

theorem moving {i j : D → Nat}
    (h : ConstantOnZeros E W) (g : ∀ b, ∃ d, b + i d ≤ j d)
    (a : Build fun d => syntaxOf (step (i d) W))
    (b : Build fun d => syntaxOf (Open.close (step (j d) E)))
    (c : Build fun d => syntaxOf (OpenLabels.Wait.code (t d))) :
    ∃ d, ∀ V, Directed.Budget.Rounds (i d) W V →
      Red V (useAt (step (j d) E) (t d)) := by
  have q : ∀ R, OpenLabels.Wait.Zero R →
      ∃ d V, Red (unpackAt R) V ∧ Red (step (i d) W) (useAt (step (j d) E) V) := by
    intro R z
    obtain ⟨k,p⟩ := Window.cover h (zeroAt z)
    obtain ⟨d,l⟩ := g k
    exact ⟨d,p _ _ l⟩
  obtain ⟨d,r⟩ := choose (search (v := fun d => step (i d) W)
    (m := fun d => step (j d) E) (t := t) a b c) q
  exact ⟨d,fun _ e => (finishAt e).trans r⟩

end FrontierResearch.LiteralCoverage.Moving
