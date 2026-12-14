import FrontierResearch.ZeroReturn.Search

/-! A searchable predicate met along some reduct of every zero
is met at an ancestor of every term, with no normality restriction. -/
namespace FrontierResearch.LiteralCoverage.Exact
open T Factor Data D Histories ZeroReturn.Search
open OpenLabels.Wait (slotZero finalArg)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {R V W : Closed} {P : Closed → Prop}

def unpackAt (R : Closed) := R ·ₗ J ·ₗ S ·ₗ K ·ₗ I

theorem zeroAt (a : OpenLabels.Wait.Zero R) : OpenLabels.Wait.Zero (unpackAt R) :=
  slotZero (slotZero (slotZero (slotZero a _) _) _) _

theorem peel (z : OpenLabels.Wait.Zero R) (h : Red (unpackAt R) V) :
    ∃ U, Red R U ∧ V = unpackAt U := by
  obtain ⟨_,_,rfl,p,i⟩ := finalArg (slotZero (slotZero (slotZero z _) _) _) h
  obtain ⟨_,_,rfl,q,k⟩ := finalArg (slotZero (slotZero z _) _) p
  obtain ⟨_,_,rfl,t,s⟩ := finalArg (slotZero z _) q
  obtain ⟨_,_,rfl,g,j⟩ := finalArg z t
  refine ⟨_,g,?_⟩
  rw [Rigid.eq (normalRigid (m := (I : Closed)) rfl) i,Rigid.eq (normalRigid (m := (K : Closed)) rfl) k,
    Rigid.eq (normalRigid (m := (S : Closed)) rfl) s,Rigid.eq (normalRigid (m := (J : Closed)) rfl) j]
  rfl

theorem restore (h : Beta R (OpenLabels.Wait.code W)) : Red (unpackAt R) W := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  have n : normal (OpenLabels.Wait.code W) = true := foldNormal _ _ _ _ _
  rw [Rigid.eq (normalRigid n) b] at a
  exact (((a.app .refl).app .refl |>.app .refl).app .refl).trans
    ((Generator.decodeRed _).trans (Generator.compileRed _))

def Hit (P : Closed → Prop) (R : Closed) := ∃ U, Red R U ∧ P (unpackAt U)

theorem test (s : Search P) : Search (Hit P) := by
  obtain ⟨f,b,c⟩ := s
  let wrap := fun u => p (p (p (p u (syntaxOf J)) (syntaxOf S)) (syntaxOf K)) (syntaxOf I)
  let run := fun x d => f (wrap (Scripts.run (l d) x)) (r d)
  have h : Build wrap := .pair (.pair (.pair (.pair .input (.fixed _))
    (.fixed _)) (.fixed _)) (.fixed _)
  refine ⟨run,b.two (h.after (Scripts.runBuild.two (.left (.right .input)) (.left .input)))
    (.right (.right .input)),?_⟩
  intro R
  constructor
  · rintro ⟨U,d,e⟩
    obtain ⟨t,u⟩ := Scripts.runComplete d
    obtain ⟨w,k⟩ := (c _).mp e
    exact ⟨p t w,by simp only [run,l,r,u]; exact k⟩
  · rintro ⟨d,g⟩
    obtain ⟨U,h,e⟩ := Scripts.runSound (l d) R
    unfold run at g
    rw [e] at g
    exact ⟨_,h,(c _).mpr ⟨r d,g⟩⟩

/-- Coverage at just the displayed spine of each zero is enough. -/
theorem ancestor (s : Search P) (h : ∀ R, OpenLabels.Wait.Zero R → ∃ V, Red (unpackAt R) V ∧ P V)
    (W : Closed) : ∃ V, P V ∧ Red V W := by
  apply Classical.byContradiction
  intro n
  have missCode (R : Closed) (e : Beta R (OpenLabels.Wait.code W)) : ¬ Hit P R := by
    rintro ⟨U,r,p⟩
    exact n ⟨_,p,restore (r.sound.symm.trans e)⟩
  obtain ⟨R,z,t⟩ := zeroMiss (avoidable (test s) (OpenLabels.Wait.code W) missCode)
  obtain ⟨_,d,p⟩ := h R z
  obtain ⟨_,r,rfl⟩ := peel z d
  exact t ⟨_,r,p⟩

theorem all (s : Search P) (h : ∀ R, OpenLabels.Wait.Zero R → ∃ V, Red R V ∧ P V)
    (down : ∀ {V W}, P V → Red V W → P W) (W : Closed) : P W := by
  obtain ⟨_,p,t⟩ := ancestor s (fun _ z => h _ (zeroAt z)) W
  exact down p t

end FrontierResearch.LiteralCoverage.Exact
