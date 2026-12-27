# Quotient · Lean input

Compatibility, exact fixed codes and escape from the code image. See [derivation](codes.md). See the [replay instructions](README.md#replay) and [axioms](../../results/readings27/Quotient.txt).

SHA-256 `423232bf0c85b7f93035da583ce7c2022c63ca4c8a4fcb6e580b8586734e0667`

```lean
import FrontierResearch.Spectrum

/- A class of fixed readers can be identified without a closed selector.
   A closed implementation of the induced update may still have extra
   fixed points outside the classifier image. -/
namespace FrontierResearch.ReadingsQuotient
open T
local infixl:70 " ·ₗ " => T.app
variable {F C A B H : Closed} {D : Closed → Prop}

structure Data (F C A B : Closed) (D : Closed → Prop) : Prop where
  special : Fixed F A
  defaultMember : D B
  misses : ¬ D A
  cover : ∀ x, Fixed F x ↔ Beta x A ∨ D x
  kernel : ∀ x y, Beta (C ·ₗ x) (C ·ₗ y) ↔ Beta x y ∨ D x ∧ D y
  sep : ¬ Beta A B

def Implements (F C H : Closed) :=
  ∀ x : Closed, Beta (H ·ₗ (C ·ₗ x)) (C ·ₗ (F ·ₗ x))

theorem respects (h : Data F C A B D) (x y : Closed) (e : Beta (C ·ₗ x) (C ·ₗ y)) :
    Beta (C ·ₗ (F ·ₗ x)) (C ·ₗ (F ·ₗ y)) := by
  rcases (h.kernel _ _).mp e with eq|⟨a,b⟩
  · exact .app .refl (.app .refl eq)
  · have l := (h.cover x).mpr (.inr a)
    have r := (h.cover y).mpr (.inr b)
    exact (Beta.app .refl l).trans (e.trans (.app .refl r.symm))

theorem fixedCode (h : Data F C A B D) (x : Closed) :
    Beta (C ·ₗ (F ·ₗ x)) (C ·ₗ x) ↔ Fixed F x := by
  constructor
  · intro e
    rcases (h.kernel _ _).mp e with d|⟨_,d⟩
    · exact d
    · exact (h.cover x).mpr (.inr d)
  · exact fun f => .app .refl f

theorem distinct (h : Data F C A B D) : ¬ Beta (C ·ₗ A) (C ·ₗ B) := by
  intro eq
  exact ((h.kernel _ _).mp eq).elim h.sep (fun e => h.misses e.1)

theorem liftBoth (h : Data F C A B D) (k : Implements F C H) :
    Fixed H (C ·ₗ A) ∧ Fixed H (C ·ₗ B) :=
  ⟨(k A).trans ((fixedCode h A).mpr h.special),
    (k B).trans ((fixedCode h B).mpr ((h.cover _).mpr (.inr h.defaultMember)))⟩

theorem inImage (h : Data F C A B D) (k : Implements F C H)
    (z : Closed) (f : Fixed H z) (m : ∃ t, Beta z (C ·ₗ t)) :
    Beta z (C ·ₗ A) ∨ Beta z (C ·ₗ B) := by
  obtain ⟨t,e⟩ := m
  have g : Fixed H (C ·ₗ t) := (Spectrum.fixedCongr .refl e).mp f
  have q := (fixedCode h t).mp ((k t).symm.trans g)
  rcases (h.cover t).mp q with a|d
  · exact .inl (e.trans (.app .refl a))
  · exact .inr (e.trans ((h.kernel _ _).mpr (.inr ⟨d,h.defaultMember⟩)))

theorem avoid (u : Nat → Closed) (s : ∀ i j, Beta (u i) (u j) → i = j)
    (a : Closed) : ∃ k, ∀ n : Nat, ¬ Beta (u (k+n)) a := by
  by_cases q : ∃ m, Beta (u m) a
  · obtain ⟨m,e⟩ := q
    refine ⟨m+1, ?_⟩
    intro n p
    have d := s _ _ (p.trans e.symm)
    omega
  · exact ⟨0,fun _ e => q ⟨_,e⟩⟩

theorem outside (h : Data F C A B D) (k : Implements F C H) (many : Infinite H) :
    ∃ z : Nat → Closed, (∀ i, Fixed H (z i)) ∧
      (∀ i, ¬ ∃ t, Beta (z i) (C ·ₗ t)) ∧
      ∀ i j, Beta (z i) (z j) → i = j := by
  obtain ⟨u,f,s⟩ := many
  obtain ⟨a,ma⟩ := avoid u s (C ·ₗ A)
  obtain ⟨b,mb⟩ := avoid u s (C ·ₗ B)
  refine ⟨fun i => u (a+b+i), fun _ => f _,?_,?_⟩
  · intro i e
    rcases inImage h k _ (f _) e with l|r
    · rw [Nat.add_assoc] at l
      exact ma _ l
    · rw [Nat.add_comm a b, Nat.add_assoc] at r
      exact mb _ r
  · intro i j e
    exact Nat.add_left_cancel (s _ _ e)

#print axioms respects
#print axioms fixedCode
#print axioms distinct
#print axioms liftBoth
#print axioms inImage
#print axioms outside
end FrontierResearch.ReadingsQuotient
```
