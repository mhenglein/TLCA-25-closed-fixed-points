# Anchor · Lean input

28 December 2026 · [ordinary argument](fixed.md) · [axioms](../../results/codes28/Anchor.txt)

The literal Curry term and the λI property are checked. The action and two recovery equations are hypotheses where indicated. The final off-image theorem assumes only the two returns, singleton preimage and coverage inside the codes. Its finite deletion uses the idea of [Quotient](../readings27/Quotient.md).

SHA-256 `579c634972a4f373e66c91468bf3a67f1b235cd53b72aca3c057d2f083079f63`

```lean
import FrontierResearch.Contexts
import FrontierResearch.Relevant
import FrontierResearch.Injective

/- Can one program recover witnesses at the two fixed codes alone? -/
namespace FrontierResearch.CodeAnchor
open T Injective Relevant Generator
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n : T A} {F C H R X Y W : Closed}

def discard : Closed := lam (lam (var (some none)))

theorem noPart (p : Part discard m) : ¬ LambdaI m := by
  induction p with
  | here =>
    intro h
    have e := h.2.1
    cases e
  | left _ ih => exact fun d => ih d.1
  | right _ ih => exact fun d => ih d.2
  | under _ ih => exact fun d => ih d.2

theorem stays (r : Red m n) (a : LambdaI m) : LambdaI n := by
  induction r with
  | refl => exact a
  | step p _ ih => exact ih (Relevant.preserve p a).1

theorem misses (a : LambdaI W) : ¬ Generates W discard := by
  rintro ⟨_,r,h⟩
  exact noPart h (stays r a)

def half : T (Option Empty) := lam (var (some none) ·ₗ (var none ·ₗ var none))
def curry : Closed := lam (half ·ₗ half)

theorem halfI : LambdaI half :=
  ⟨.inr (.inl rfl), True.intro, True.intro, True.intro⟩

theorem curryI : LambdaI curry :=
  ⟨.inl (.inl rfl),halfI,halfI⟩

def after (F R : Closed) (k : Nat) : Closed :=
  lam (it (ren some F) k (ren some R ·ₗ var none))

theorem afterAt (F R : Closed) (k : Nat) (x : Closed) :
    Beta (after F R k ·ₗ x) (it F k (R ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [itSub,sub,cancel,cancel]; exact .refl

def Action (H C F : Closed) := ∀ u, Beta (H ·ₗ (C ·ₗ u)) (C ·ₗ (F ·ₗ u))

theorem follow (l : Action H C F) (z : Closed) (k : Nat) :
    Beta (it H k (C ·ₗ z)) (C ·ₗ it F k z) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans (l _)

theorem rebuilt (l : Action H C F) (x : Fixed H X) (p : Beta (C ·ₗ (R ·ₗ X)) X)
    (k : Nat) : Beta (C ·ₗ (after F R k ·ₗ X)) X := by
  apply Beta.trans (Beta.app .refl (afterAt _ _ _ _))
  apply Beta.trans (follow l _ k).symm
  apply Beta.trans (itCongr .refl k p)
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans x

-- No term outside these two inputs has to be decoded.
theorem two (l : Action H C F) (x : Fixed H X) (y : Fixed H Y)
    (ne : ¬ Beta X Y) (p : Beta (C ·ₗ (R ·ₗ X)) X) (q : Beta (C ·ₗ (R ·ₗ Y)) Y)
    (k : Nat) (reach : Beta (it F k (R ·ₗ X)) W) (w : LambdaI W) : Infinite H := by
  have sep : Contexts.Separates H (after F R k) := by
    refine ⟨X,Y,x,y,fun eq => ne ?_⟩
    exact (rebuilt l x p k).symm.trans ((Beta.app .refl eq).trans (rebuilt l y q k))
  exact Contexts.missingImage sep x ((afterAt _ _ _ _).trans reach) (misses w)

theorem basin (l : Action H C F) (x : Fixed H X) (y : Fixed H Y)
    (ne : ¬ Beta X Y) (p : Beta (C ·ₗ (R ·ₗ X)) X) (q : Beta (C ·ₗ (R ·ₗ Y)) Y)
    (hits : ∀ z, Beta (C ·ₗ z) X → ∃ k, Beta (it F k z) curry) : Infinite H := by
  obtain ⟨k,e⟩ := hits _ p
  exact two l x y ne p q k e curryI

-- In the singleton fibre case even the action equation is unnecessary.
theorem singletonCode (x : Fixed H X) (y : Fixed H Y)
    (ne : ¬ Beta X Y) (p : Beta (C ·ₗ (R ·ₗ X)) X) (q : Beta (C ·ₗ (R ·ₗ Y)) Y)
    (iso : ∀ z, Beta (C ·ₗ z) X → Beta z curry) : Infinite H := by
  have sep : Contexts.Separates H R :=
    ⟨X,Y,x,y,fun eq => ne (p.symm.trans ((Beta.app .refl eq).trans q))⟩
  exact Contexts.missingImage sep x (iso _ p) (misses curryI)

-- Eliminate fixed codes from an infinite family without assuming decidable equality.
theorem skipOne (v : Nat → Closed) (sep : ∀ i j, Beta (v i) (v j) → i = j)
    (x : Closed) : ∃ k, ∀ n : Nat, ¬ Beta (v (k+n)) x := by
  by_cases h : ∃ m, Beta (v m) x
  · obtain ⟨m,e⟩ := h
    refine ⟨m+1, ?_⟩
    intro n p
    have d := sep _ _ (p.trans e.symm)
    omega
  · exact ⟨0,fun _ e => h ⟨_,e⟩⟩

def Extra (H C : Closed) :=
  ∃ v : Nat → Closed, (∀ i, Fixed H (v i)) ∧ (∀ i z, ¬ Beta (v i) (C ·ₗ z)) ∧
    ∀ i j, Beta (v i) (v j) → i = j

-- Only the singleton fibre and coverage inside the codes are needed.
theorem extras (x : Fixed H X) (y : Fixed H Y)
    (ne : ¬ Beta X Y) (p : Beta (C ·ₗ (R ·ₗ X)) X) (q : Beta (C ·ₗ (R ·ₗ Y)) Y)
    (iso : ∀ z, Beta (C ·ₗ z) X → Beta z curry)
    (inside : ∀ z, Fixed H (C ·ₗ z) → Beta (C ·ₗ z) X ∨ Beta (C ·ₗ z) Y) :
    Extra H C := by
  obtain ⟨v,f,s⟩ := singletonCode x y ne p q iso
  obtain ⟨a,u⟩ := skipOne v s X
  obtain ⟨b,w⟩ := skipOne v s Y
  refine ⟨fun i => v (a+b+i),fun _ => f _,?_,?_⟩
  · intro i z e
    change Beta (v (a+b+i)) (C ·ₗ z) at e
    have d : Fixed H (C ·ₗ z) := (Beta.app .refl e.symm).trans ((f _).trans e)
    rcases inside z d with h|h
    · have r := e.trans h
      rw [Nat.add_assoc] at r
      exact u _ r
    · have r := e.trans h
      rw [Nat.add_comm a b,Nat.add_assoc] at r
      exact w _ r
  · intro i j h
    exact Nat.add_left_cancel (s _ _ h)

#print axioms extras

#print axioms misses
#print axioms curryI
#print axioms two
#print axioms basin
#print axioms singletonCode
end FrontierResearch.CodeAnchor
```
