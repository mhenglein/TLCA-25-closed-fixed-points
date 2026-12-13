import FrontierResearch.RawChange.Patterns

/-! A single passive equation, with no global assumption about which
    other equations could be added. -/
namespace FrontierResearch.RawChange.Single
open T Factor Slots Projection SwapLabels Ground Action Colors Patterns
local infixl:70 " ·ₗ " => T.app

def mixed (C : Closed) :=
  enc (label C (witness 0) (witness 0)) (label C (witness 0) (witness 1))

def Zero (u : Closed) := ∀ t, ¬ Red u (lam t)

def Reflects (C : Closed) (r : Rel) :=
  ∀ a b x y, r (label C a b) (label C x y) → Kernel r a b x y

def Equation (X Y a b : Closed) := a = X ∧ b = Y

variable {C U V X Y a b d e x y : Closed} {r : Rel}

theorem actual (k : Realizes 1 C) : Reflects C Beta :=
  fun a b u v t => betaKernel.mpr ((k a b u v).mp t)

theorem outside (k : Realizes 1 C) : ¬ InRange C (mixed C) := by
  intro h
  obtain ⟨a,b,p⟩ := rangeIff.mp h
  have f := recover p
  have t := (SwapLabels.reverse k f.1).trans f.2.symm
  exact (by decide : (0 : Fin 2) ≠ 1) (distinct k t)

theorem noWitness (z : Zero x) (n : Nat) : ¬ Beta x (witness n) := by
  intro h
  obtain ⟨_,i,j⟩ := churchRosser.mp h
  have f : Rigid (witness n) := rigidLam (rigidSpine _ _)
  cases f.eq j
  exact z _ i

theorem singleton (t : ∀ {u v}, r u v → Passive u v)
    {m n : Nat} (m2 : 2 ≤ m) (ne : m ≠ n)
    (f : Kernel r x y (witness m) (witness n)) :
    Beta x (witness m) ∧ Beta y (witness n) := by
  rcases f with f | f | ⟨_,f⟩
  · exact ⟨exactWitness (t f.1),exactWitness (t f.2)⟩
  · exact (ne (separate (t f.2))).elim
  · rcases f with f | f <;> have k := separate (t f.1) <;> omega

/-- Even a single correct first value on a singleton probe suffices
    if the other input has a label with a zero first coordinate. -/
theorem obstruction (h : Theory r) (t : ∀ {u v}, r u v → Passive u v)
    {m n : Nat} (m2 : 2 ≤ m) (ne : m ≠ n)
    (v : Beta (U ·ₗ out C (witness m) (witness n)) (label C (witness m) (witness n)))
    (z : Zero x) (f : Beta (U ·ₗ X) (label C x y))
    (g : r X (out C (witness m) (witness n))) : ¬ Reflects C r := by
  intro k
  have e := k _ _ _ _ (along h (context h U g) f v)
  exact noWitness z m (singleton t m2 ne e).1

theorem oneEquation (d : Laws C U V) (z : Zero x) (f : Beta (U ·ₗ enc a b) (label C x y)) :
    ¬ Reflects C (Gen (Equation (enc a b) (out C (witness 2) (witness 0)))) := by
  refine obstruction (generated _) ?_ (by decide : 2 ≤ 2) (by decide : 2 ≠ 0)
    (d.2 _ _) z f (.add ⟨rfl,rfl⟩)
  intro u v e
  refine least (generated _) ?_ e
  rintro _ _ ⟨rfl,rfl⟩
  exact allSlots _ _ _ _

theorem constantMiss (k : Realizes 1 C) (a : Closed) : ¬ Laws C (const a) V := by
  intro h
  have d (x y) := (constApply a (out C x y)).symm.trans (h.2 x y)
  exact (by decide : (0 : Fin 2) ≠ 1)
    (distinct k ((d _ _).symm.trans (d _ _)))

end FrontierResearch.RawChange.Single
