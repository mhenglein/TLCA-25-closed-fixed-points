import FrontierResearch.LiteralCoverage.Exact
import FrontierResearch.ZeroReturn.Sequence

/-! A single sequence tests literal coverage of all targets. The t values
in a range may have a decidable presentation with repetitions. -/
namespace FrontierResearch.LiteralCoverage.Range
open T Histories Data D ZeroReturn.Sequence Exact
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {w : Nat → Closed} {P : Closed → Prop} {t : D → Closed}

theorem unbounded (u : Universal w) (s : Search P)
    (h : ∀ n, ∃ i ≥ n, ∃ V, Red (unpackAt (w i)) V ∧ P V) (W : Closed) :
    ∃ V, P V ∧ Red V W := by
  apply Classical.byContradiction
  intro k
  have p : Proper (Hit P) := by
    refine ⟨test s,OpenLabels.Wait.code W,?_⟩
    rintro R b ⟨U,r,c⟩
    exact k ⟨_,c,restore (r.sound.symm.trans b)⟩
  obtain ⟨n,d⟩ := u.2.2 _ p
  obtain ⟨i,j,_,a,b⟩ := h n
  obtain ⟨_,r,rfl⟩ := peel (u.1 i) a
  exact d i j ⟨_,r,b⟩

def Written (t : D → Closed) (V : Closed) := ∃ d, Red (t d) V

theorem testWritten (b : Build fun d => syntaxOf (t d)) : Search (Written t) := by
  let check := fun x c => EnumData.eqD (Scripts.run (r c) (syntaxOf (t (l c)))) x
  refine ⟨check,EnumData.eqBuild.two (Scripts.runBuild.two (.right (.right .input))
    (b.after (.left (.right .input)))) (.left .input),?_⟩
  intro X
  constructor
  · rintro ⟨d,p⟩
    obtain ⟨s,e⟩ := Scripts.runComplete p
    exact ⟨D.p d s,(EnumData.eq_ok _ _).mpr e⟩
  · rintro ⟨d,k⟩
    obtain ⟨_,p,e⟩ := Scripts.runSound (r d) (t (l d))
    cases syntaxInj (e.symm.trans ((EnumData.eq_ok _ _).mp k))
    exact ⟨_,p⟩

/-- A cofinal subsequence of hits up to conversion suffices. -/
theorem literal (u : Universal w) (b : Build fun d => syntaxOf (t d))
    (h : ∀ n, ∃ i ≥ n, ∃ d, Beta (t d) (unpackAt (w i))) (W : Closed) :
    ∃ d, Red (t d) W := by
  have hits (n : Nat) : ∃ i ≥ n, ∃ V, Red (unpackAt (w i)) V ∧ Written t V := by
    obtain ⟨i,j,d,e⟩ := h n
    obtain ⟨_,p,r⟩ := churchRosser.mp e
    exact ⟨i,j,_,r,d,p⟩
  obtain ⟨_,⟨d,p⟩,r⟩ := unbounded u (testWritten b) hits W
  exact ⟨d,p.trans r⟩

theorem onto (F : Closed)
    (h : ∀ R, OpenLabels.Wait.Zero R → ∃ X, Beta (F ·ₗ X) R) (W : Closed) :
    ∃ d, Red (F ·ₗ Interpret.term d) W := by
  obtain ⟨w,u⟩ := sequence
  refine literal (t := fun d => F ·ₗ Interpret.term d) u
    (.pair (.fixed _) Interpret.codeBuild) ?_ W
  intro n
  obtain ⟨X,p⟩ := h _ (zeroAt (u.1 n))
  obtain ⟨d,r⟩ := Interpret.covers X
  exact ⟨n,Nat.le_refl _,d,(Beta.app .refl r).trans p⟩

end FrontierResearch.LiteralCoverage.Range
