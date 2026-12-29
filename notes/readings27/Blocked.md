# Blocked · Lean input

Readings below an application that cannot contract at its root. See [scope](hidden.md). See the [replay instructions](README.md#replay) and [axioms](../../results/readings27/Blocked.txt).

SHA-256 `f228c254e1db6078a75ec750a974d762a60226cb20816a8f3dffbe7d63a30ea5`

```lean
import FrontierResearch.AxisWeight.Guard
/- Structural part of the argument for readings at inaccessible positions.
   E is one step on closed terms. Its interaction with an inert application
   is an explicit hypothesis, as is separation of the two bare payloads. -/
namespace FrontierResearch.ReadingsPath
open T OpenLabels.Wait
open AxisWeight.Guard (noReader outside)
local infixl:70 " ·ₗ " => T.app
variable {A B X Y Z U V : Closed} {p : List Bool}

inductive At : List Bool → Closed → Closed → Prop where
  | here (a : Closed) : At [] a a
  | left {z x a p} : OpenLabels.Wait.Zero z → At p z a → At (false :: p) (z ·ₗ x) a
  | right {z x a p} : OpenLabels.Wait.Zero z → At p x a → At (true :: p) (z ·ₗ x) a

theorem unique (l : At p X A) (r : At p X B) : A = B := by
  induction l generalizing B with
  | here => cases r; rfl
  | left _ _ ih => cases r with | left _ a => exact ih a
  | right _ _ ih => cases r with | right _ a => exact ih a

variable {E : Closed → Closed → Prop}

structure Local (E : Closed → Closed → Prop) : Prop where
  zero : ∀ {x y}, OpenLabels.Wait.Zero x → E x y → OpenLabels.Wait.Zero y
  split : ∀ {z x y}, OpenLabels.Wait.Zero z → E (z ·ₗ x) y →
    ∃ a b, y = a ·ₗ b ∧ ((E z a ∧ b = x) ∨ (a = z ∧ E x b))

inductive Reach (E : Closed → Closed → Prop) : Closed → Closed → Prop where
  | done {x} : Reach E x x
  | step {x y z} : E x y → Reach E y z → Reach E x z

theorem one (loc : Local E) (l : At p X A) (h : E X Y) :
    ∃ a, At p Y a ∧ (A = a ∨ E A a) := by
  induction l generalizing Y with
  | here => exact ⟨_, .here _, .inr h⟩
  | left z t ih =>
    obtain ⟨a,b,rfl,br⟩ := loc.split z h
    rcases br with ⟨e,_⟩ | ⟨rfl,_⟩
    · obtain ⟨u,v,w⟩ := ih e
      exact ⟨_, .left (loc.zero z e) v, w⟩
    · exact ⟨_, .left z t,.inl rfl⟩
  | right z t ih =>
    obtain ⟨a,b,rfl,br⟩ := loc.split z h
    rcases br with ⟨e,rfl⟩ | ⟨rfl,e⟩
    · exact ⟨_, .right (loc.zero z e) t,.inl rfl⟩
    · obtain ⟨u,v,w⟩ := ih e
      exact ⟨_, .right z v, w⟩

theorem trace (loc : Local E) (l : At p X A) (h : Reach E X Y) :
    ∃ a, At p Y a ∧ Reach E A a := by
  induction h generalizing A with
  | done => exact ⟨_,l,.done⟩
  | step t _ ih =>
    obtain ⟨_,a,b⟩ := one loc l t
    obtain ⟨_,c,d⟩ := ih a
    refine ⟨_,c,?_⟩
    rcases b with rfl|e
    · exact d
    · exact .step e d

def Apart (E : Closed → Closed → Prop) (a b : Closed) :=
  ∀ c, Reach E a c → Reach E b c → False

theorem buried (loc : Local E) (l : At p X A) (r : At p Y B) (d : Apart E A B) :
    Apart E X Y := by
  intro z a b
  obtain ⟨u,v,w⟩ := trace loc l a
  obtain ⟨s,t,h⟩ := trace loc r b
  exact d _ w ((unique v t).symm ▸ h)

theorem hidden (neq : ¬ Beta A B) :
    ∃ t : Closed, OpenLabels.Wait.Zero t ∧ (∀ x y, Beta (t ·ₗ x) (t ·ₗ y) → Beta x y) ∧
      (∀ D : Closed, Beta (D ·ₗ (t ·ₗ A)) A → Beta (D ·ₗ (t ·ₗ B)) B → False) ∧
      ∀ R, Local R → Apart R A B → Apart R (t ·ₗ A) (t ·ₗ B) := by
  obtain ⟨t,h,_,_⟩ := outside neq ident
  exact ⟨t,h.1,fun _ _ => AxisWeight.Guard.app h.1,noReader h,
    fun _ loc d => buried loc (.right h.1 (.here A)) (.right h.1 (.here B)) d⟩

open Factor Equations RawChange.Ground
open AxisWeight.Guard (head)
-- No program can send ANY two guarded inputs to either side of one of
-- the protected ordered pairs. The payloads need not be the listed outputs.
theorem unavailable (l : List (Closed × Closed)) (ne : ∀ ab ∈ l, ¬ Beta ab.1 ab.2) :
    ∃ t : Closed, OpenLabels.Wait.Zero t ∧
      (∀ x y, Beta (t ·ₗ x) (t ·ₗ y) → Beta x y) ∧
      (∀ D X Y : Closed, ∀ ab ∈ l,
        Beta (D ·ₗ (t ·ₗ X)) ab.1 → Beta (D ·ₗ (t ·ₗ Y)) ab.2 → False) ∧
      ∀ R, Local R → ∀ u v, Apart R u v → Apart R (t ·ₗ u) (t ·ₗ v) := by
  let pin := (omegaTerm,Factor.J ·ₗ omegaTerm)
  obtain ⟨z,h⟩ := shield (pin :: l) (by
    intro ab ha
    rcases List.mem_cons.mp ha with rfl|e
    · exact head
    · exact ne _ e)
  have zero : OpenLabels.Wait.Zero z := by
    intro u e
    have s : Shields z omegaTerm (Factor.J ·ₗ omegaTerm) := h pin (by simp)
    have k : Extend z omegaTerm z omegaTerm := .add ⟨rfl,rfl⟩
    exact s omegaTerm (.chain (.flip k) (.chain (.base (ZeroReturn.Search.binder e))
      (.apply (.base .refl) k)))
  refine ⟨z,zero,fun _ _ => AxisWeight.Guard.app zero,?_,
    fun _ loc u v d => buried loc (.right zero (.here u)) (.right zero (.here v)) d⟩
  intro D X Y ab m a b
  let f := const ident
  have cmp (x : Closed) : Extend z f (z ·ₗ x) ident :=
    .chain (.apply (.add ⟨rfl,rfl⟩) (.base .refl)) (.base (constApply _ _))
  have e : Extend z f (z ·ₗ X) (z ·ₗ Y) := .chain (cmp X) (.flip (cmp Y))
  exact h ab (List.mem_cons.mpr (.inr m)) f (along (generated _) (context (generated _) D e) a b)

#print axioms unavailable
#print axioms buried
#print axioms hidden
end FrontierResearch.ReadingsPath
```
