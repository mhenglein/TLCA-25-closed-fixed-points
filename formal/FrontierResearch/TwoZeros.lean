import FrontierResearch.TwoInputs

/-! A failure at any pair of closed terms gives a failure on two zeros.
    A program may be chosen after both arguments have been supplied. -/
namespace FrontierResearch.TwoZeros
open T Factor Projection Data D Histories
open OneContext.Local (Hit stable)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {C h g x y : Closed}

def Joint (C x y : Closed) := ∃ h, Hit C h x ∧ Hit C h y

theorem transport (e : Beta h g) (a : Hit C h x) : Hit C g x :=
  ⟨a.1.transport (.app e.symm .refl), (Beta.app e.symm .refl).trans a.2⟩

/-- Use the two parts of the syntax of an application. The property
    being searched here is deliberately about this particular parsing. -/
theorem test (C : Closed) : ∃ f : D → D → D, Build (pack2 f) ∧
    ∀ h x : Closed, Hit C h x ↔ ∃ s, f (syntaxOf (h ·ₗ x)) s = z := by
  have a : Search (InRange C) := by
    have e : InRange C = (fun w => ∃ y : Closed, Beta (ident ·ₗ w) (P C ·ₗ y)) := by
      funext w
      exact propext ⟨fun r => r.transport (identFixed w),
        fun r => InRange.transport r (identFixed w).symm⟩
    rw [e]
    exact ZeroReturn.Search.image ident (P C)
  have b : Search (fun w => ∃ u v : Closed, w = u ·ₗ v ∧
      Beta (u ·ₗ (P C ·ₗ v)) (P C ·ₗ v)) := by
    let arg := fun w => p (syntaxOf (P C)) (r w)
    let check := fun w d => pick (l w) (p z z)
      (comparison.verify (p (p (p (l w) (arg w)) (arg w)) d))
    have k : Build (fun t => arg (l t)) := .pair (.fixed _) (.right (.left .input))
    refine ⟨check,.casesD (.left (.left .input)) (.fixed _)
      (comparison.build.after (.pair (.pair (.pair (.left (.left .input)) k) k)
        (.right .input))),?_⟩
    intro w
    constructor
    · rintro ⟨u,v,rfl,e⟩
      obtain ⟨d,t⟩ := (comparison.correct _ _).mp e
      refine ⟨d,?_⟩
      change pick (enc Empty.elim u) (p z z)
        (comparison.verify (p (p (syntaxOf (u ·ₗ (P C ·ₗ v))) (syntaxOf (P C ·ₗ v))) d)) = z
      rw [pickEnc]
      exact t
    · rintro ⟨d,t⟩
      cases w with
      | var x => nomatch x
      | lam => cases t
      | app u v =>
        change pick (enc Empty.elim u) (p z z)
          (comparison.verify (p (p (syntaxOf (u ·ₗ (P C ·ₗ v))) (syntaxOf (P C ·ₗ v))) d)) = z at t
        rw [pickEnc] at t
        exact ⟨u,v,rfl,(comparison.correct _ _).mpr ⟨_,t⟩⟩
  obtain ⟨f,k,u⟩ := ZeroReturn.Interpolation.bothTest a b
  refine ⟨f,k,fun h x => ?_⟩
  rw [← u]
  constructor
  · exact fun a => ⟨a.1,h,x,rfl,a.2⟩
  · rintro ⟨r,_,_,eq,t⟩
    cases eq
    exact ⟨r,t⟩

/-- The same decoded operator is used in both verifications. -/
theorem search (C x : Closed) : Search (Joint C x) := by
  obtain ⟨f,k,u⟩ := test C
  let op := fun d => syntaxOf (Interpret.term (l d))
  let bad := p z z
  let check := fun y d => pick (f (p (op d) (syntaxOf x)) (l (r d)))
    (f (p (op d) y) (r (r d))) bad
  have b : Build (fun d => op (r d)) := Interpret.codeBuild.after (.left (.right .input))
  refine ⟨check,.casesD (k.two (.pair b (.fixed _)) (.left (.right (.right .input))))
    (k.two (.pair b (.left .input)) (.right (.right (.right .input)))) (.fixed _),?_⟩
  intro y
  constructor
  · rintro ⟨h,s,t⟩
    obtain ⟨d,e⟩ := Interpret.covers h
    obtain ⟨i,m⟩ := (u _ _).mp (transport e.symm s)
    obtain ⟨j,n⟩ := (u _ _).mp (transport e.symm t)
    refine ⟨p d (p i j),?_⟩
    change pick (f (syntaxOf (Interpret.term d ·ₗ x)) i)
      (f (syntaxOf (Interpret.term d ·ₗ y)) j) bad = z
    rw [m]
    exact n
  · rintro ⟨d,t⟩
    let h := Interpret.term (l d)
    change pick (f (syntaxOf (h ·ₗ x)) (l (r d)))
      (f (syntaxOf (h ·ₗ y)) (r (r d))) bad = z at t
    cases m : f (syntaxOf (h ·ₗ x)) (l (r d)) with
    | p => rw [m] at t; cases t
    | z =>
      rw [m] at t
      exact ⟨h,(u _ _).mpr ⟨_,m⟩,(u _ _).mpr ⟨_,t⟩⟩

theorem miss (a : ¬ Joint C x y) : ∃ w, Zero w ∧ ¬ Joint C x w := by
  apply ZeroReturn.Search.zeroMiss (ZeroReturn.Search.avoidable (search C x) y ?_)
  rintro w e ⟨h,l,r⟩
  exact a ⟨h,l,stable e r⟩

theorem flip (a : Joint C x y) : Joint C y x := by
  obtain ⟨h,l,r⟩ := a
  exact ⟨h,r,l⟩

theorem criterion (C : Closed) :
    (∀ x y : Closed, OpenLabels.Wait.Zero x → OpenLabels.Wait.Zero y → Joint C x y) ↔ ∀ x y, Joint C x y := by
  refine ⟨fun yes x y => ?_,fun yes x y _ _ => yes x y⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨w,z,a⟩ := miss no
  obtain ⟨v,k,b⟩ := miss (fun t => a (flip t))
  exact b (yes w v z k)

open LiteralReturn Stages SuffixReturn SuffixReturn.Rules

theorem incompatible {c : Stages.Data} {f : Family} (s : Table.ListData c f)
    (d : Descent.Numbers c) (z : Close c f) (b : Requests c f) (g : Covers c) :
    Zero omegaTerm ∧ ∃ w, Zero w ∧ ¬ Beta omegaTerm w ∧ ¬ Joint (op c 0) omegaTerm w := by
  have a : ¬ Joint (op c 0) omegaTerm (TwoInputs.probe c) := by
    rintro ⟨h,l,r⟩
    exact TwoInputs.incompatible s d z b g l r
  obtain ⟨w,k,no⟩ := miss a
  refine ⟨?_,w,k,?_,no⟩
  · intro t e
    cases omegaControl.2.1 _ e
  · intro e
    obtain ⟨h,u⟩ := TwoInputs.individually (op c 0) omegaTerm
    exact no ⟨h,u,stable e u⟩

end FrontierResearch.TwoZeros
