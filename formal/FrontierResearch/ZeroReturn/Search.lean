import FrontierResearch.Flexible
import FrontierResearch.OpenLabels.Wait

/-! A finite list of positive tests, each missing a whole β-class,
    misses a common zero term. The tests use finite tree certificates. -/
namespace FrontierResearch.ZeroReturn.Search
open T Data D Histories Factor
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
variable {P Q : Closed → Prop} {x y : Closed}

/-- A positive answer to P can trigger the assignment of a new value to x.
    The relation on the syntax x y may also test the proposed value y.
    Neither a decision procedure for P nor a computable list of misses is needed. -/
def Avoid (P : Closed → Prop) :=
  ∃ R : Closed → Prop, Histories.Search R ∧
    (∀ x y : Closed, Beta x y → ¬ R (x ·ₗ y)) ∧
    ∀ x : Closed, P x → ∃ d, R (x ·ₗ Interpret.term d)

theorem miss (a : Avoid P) : ∃ x, ¬ P x := by
  obtain ⟨_,s,h,t⟩ := a
  obtain ⟨x,m⟩ := Flexible.avoidPair s h
  exact ⟨x,fun p => let ⟨d,e⟩ := t x p; m d e⟩

theorem union (a : Avoid P) (b : Avoid Q) : Avoid (fun x => P x ∨ Q x) := by
  obtain ⟨_,f,h,u⟩ := a
  obtain ⟨_,g,k,v⟩ := b
  refine ⟨_,f.union g,fun x y e => Or.rec (h x y e) (k x y e),?_⟩
  rintro x (p | q)
  · obtain ⟨d,r⟩ := u x p
    exact ⟨d,.inl r⟩
  · obtain ⟨d,r⟩ := v x q
    exact ⟨d,.inr r⟩

theorem weakenTest (a : Avoid P) (i : ∀ x, Q x → P x) : Avoid Q := by
  obtain ⟨r,b,h,t⟩ := a
  exact ⟨r,b,h,fun x e => t x (i x e)⟩

theorem avoidable (s : Histories.Search P) (u : Closed) (m : ∀ x, Beta x u → ¬ P x) :
    Avoid P := by
  obtain ⟨f,h,k⟩ := s
  let bad := p z z
  let check := fun w d => pick (f (l w) (l d))
    (comparison.verify (p (p (r w) (syntaxOf u)) (r d))) bad
  have b : Build (pack2 check) := .casesD
    (h.two (.left (.left .input)) (.left (.right .input)))
    (comparison.build.after (.pair (.pair (.right (.left .input)) (.fixed _))
      (.right (.right .input)))) (.fixed _)
  refine ⟨fun w => ∃ d, check (syntaxOf w) d = z,⟨check,b,fun _ => Iff.rfl⟩,?_,?_⟩
  · rintro x y e ⟨d,t⟩
    change pick (f (syntaxOf x) (l d))
      (comparison.verify (p (p (syntaxOf y) (syntaxOf u)) (r d))) bad = z at t
    cases j : f (syntaxOf x) (l d) with
    | z =>
      rw [j] at t
      exact m x (e.trans ((comparison.correct y u).mpr ⟨_,t⟩)) ((k x).mpr ⟨_,j⟩)
    | p a b => rw [j] at t; cases t
  · intro x a
    obtain ⟨i,c⟩ := (k x).mp a
    obtain ⟨d,e⟩ := Interpret.covers u
    obtain ⟨j,t⟩ := (comparison.correct _ _).mp e
    refine ⟨d,p i j,?_⟩
    change pick (f (syntaxOf x) i)
      (comparison.verify (p (p (syntaxOf (Interpret.term d)) (syntaxOf u)) j)) bad = z
    rw [c,t]; rfl

theorem finite {ι : Type u} {Tst : ι → Closed → Prop} (l : List ι)
    (s : ∀ i ∈ l, Avoid (Tst i)) : Avoid (fun x => ∃ i ∈ l, Tst i x) := by
  induction l with
  | nil => exact weakenTest (avoidable emptySearch omegaTerm (fun _ _ => id)) (by simp)
  | cons i l ih =>
    apply weakenTest (union (s i (by simp)) (ih (fun j h => s j (by simp [h]))))
    rintro x ⟨j,m,p⟩
    rcases List.mem_cons.mp m with rfl | k
    · exact .inl p
    · exact .inr ⟨j,k,p⟩

theorem binder {b : T (Option Empty)} (h : Red x (lam b)) : Beta x (J ·ₗ x) :=
  h.sound.trans ((show Beta (J ·ₗ x) (lam b) from
    (show Beta (J ·ₗ x) (lam (ren some x ·ₗ var none)) from .root).trans
      (.lam (Generator.openRed h).sound)).symm)

theorem testBinder : Avoid (fun x => ¬ Zero x) := by
  have s : Histories.Search (fun x => Beta x (J ·ₗ x)) :=
    ⟨fun x d => comparison.verify (p (p x (p (syntaxOf J) x)) d),
      comparison.build.after (.pair (.pair (.left .input)
        (.pair (.fixed _) (.left .input))) (.right .input)),fun x => comparison.correct _ _⟩
  refine weakenTest (avoidable s omegaTerm ?_) ?_
  · intro x e k
    have f := (e.symm.trans k).trans (Beta.app (Beta.refl : Beta J J) e)
    have t : Beta omegaTerm (lam (ren some omegaTerm ·ₗ var none)) := f.trans .root
    obtain ⟨v,r,h⟩ := churchRosser.mp t
    obtain ⟨_,eq,_⟩ := Shorten.binder h
    rw [Factor.omegaControl.2.1 v r] at eq
    cases eq
  · intro x h
    exact Classical.byContradiction fun n => h (fun _ r => n (binder r))

theorem zeroMiss (s : Avoid P) : ∃ x, Zero x ∧ ¬ P x := by
  obtain ⟨x,h⟩ := miss (union testBinder s)
  exact ⟨x,Classical.byContradiction (fun n => h (.inl n)),fun p => h (.inr p)⟩

theorem image (F G : Closed) :
    Histories.Search (fun x => ∃ y : Closed, Beta (F ·ₗ x) (G ·ₗ y)) := by
  let check := fun x d => comparison.verify (p (p (p (syntaxOf F) x)
    (p (syntaxOf G) (syntaxOf (Interpret.term (l d))))) (r d))
  refine ⟨check,comparison.build.after (.pair (.pair (.pair (.fixed _) (.left .input))
    (.pair (.fixed _) (Interpret.codeBuild.after (.left (.right .input)))))
    (.right (.right .input))),?_⟩
  intro x
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨d,e⟩ := Interpret.covers y
    obtain ⟨i,k⟩ := (comparison.correct _ _).mp (h.trans (Beta.app .refl e.symm))
    exact ⟨p d i,k⟩
  · rintro ⟨d,k⟩
    exact ⟨Interpret.term (l d),(comparison.correct _ _).mpr ⟨r d,k⟩⟩

end FrontierResearch.ZeroReturn.Search
