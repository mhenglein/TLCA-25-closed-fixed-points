# Track the left seed through two literal lists · Lean input

28 December 2026 · [Reproduction](late-replay.md)

[Proof](late.md). Independent data on the two sides. Standalone Lean input. The combined test drops the import block.

SHA-256 `e6453fb3441a73b1c79a7ed89274d8ee9589b421c4275638ca9b0b349655d319`

```lean
/- Two-list structural attempt.  The left and right C021 data are
   deliberately independent; only the right list supplies the D endpoints. -/
import FrontierResearch.FixedTraces.Select
import FrontierResearch.FixedTraces.Shell

namespace FrontierResearch.PrivateTwoLists
open T Recurrence Bohm
open FrontierResearch.Recurrence
open FrontierResearch.FixedTraces.Stage
open FrontierResearch.FixedTraces.Track
open FrontierResearch.FixedTraces.Select
open FrontierResearch.FixedTraces.Shell
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A : Type}
variable {c e : Stages.Data} {k : Nat} {X M N x : T A} {D : T A → Prop}
  {R S U V Z W u v : T (Option A)} {r : T A}

def StagesAgree2 (c e : Stages.Data) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → D N → Tail e D k S →
    Red (stage c k M R) Z → Red (stage e k N S) Z → Find X D Z

def TailsAgree2 (c e : Stages.Data) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k R S}, Has c X k R → Tail e D k S →
    Red R Z → Red S Z → Find X D Z

def Smaller2 (c e : Stages.Data) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ z, nodes z < nodes Z → StagesAgree2 c e X D z ∧ TailsAgree2 c e X D z

theorem readOp2 (a : Ends e D) (ih : Smaller2 c e X D (V ·ₗ U)) (d : D N)
    (l : View c k X V) (r : View e k N V) : Find X D (V ·ₗ U) := by
  generalize eq : V = v at r
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have a1 := (app.inj (app.inj eq).2).2
      have a2 := congrArg (sub (plug X)) a1
      unfold wA at a2
      rw [cancel,cancel] at a2
      cases a2
      exact ⟨_,_,d,p,q,by simp only [nodes,wA,nodesRen]; omega⟩
    | pending => cases eq
  | @pending b p =>
    cases r with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        simp only [nodesRen,nodes]; omega
      exact grow ((ih _ lt).1 (.inr .first) (a _).1
        (.cons d .nil .name) p q) lt

theorem stages2 (a : Ends e D) (ih : Smaller2 c e X D Z) : StagesAgree2 c e X D Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,e',d,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e'
  obtain ⟨n,w⟩ := onRight a b g t
  rcases onLeft f h with rfl | z
  · exact readOp2 a ih n l d
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 z w a1 a2) lt

theorem rightItem2 (a : Ends e D)
    (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (d : Tail e D k S) (r : Red S Z) :
    ∃ N V W, D N ∧ Tail e D (k+1) V ∧ Tail e D k W ∧
      Red (stage e (k+1) N V ·ₗ W) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := parts l
  cases d with
  | name =>
    have er : Rigid (free : T (Option A)) := by intro _ g; cases g; rfl
    cases er.eq r
  | cons n t u => exact ⟨_,_,_,n,t,u,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,eq',f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj eq'
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,_,(a _).2,.nil,.nil,later⟩

theorem items2 (a : Ends e D) (ih : Smaller2 c e X D Z)
    (h : (M = X ∨ Has c X (k+1) U) ∨ Has c X k R)
    (d : Tail e D k S) (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (r : Red S Z) : Find X D Z := by
  obtain ⟨_,_,_,g,t,u,b⟩ := rightItem2 a l d r
  obtain ⟨v,w,rfl,p,q⟩ := parts l
  obtain ⟨_,_,eq',f,j⟩ := parts b
  obtain ⟨rfl,rfl⟩ := app.inj eq'
  rcases h with i | i
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).1 i g t p f) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 i u q j) lt

theorem tails2 (a : Ends e D) (ih : Smaller2 c e X D Z) :
    TailsAgree2 c e X D Z := by
  intro k R S h d l r
  cases h with
  | first => exact items2 a ih (.inl (.inl rfl)) d l r
  | deep t => exact items2 a ih (.inl (.inr t)) d l r
  | later t => exact items2 a ih (.inr t) d l r

theorem compare2 (a : Ends e D) (X : T A) (Z : T (Option A)) :
    StagesAgree2 c e X D Z ∧ TailsAgree2 c e X D Z := by
  have ih : Smaller2 c e X D Z := by
    intro z lt
    exact compare2 a X z
  exact ⟨stages2 a ih,tails2 a ih⟩
termination_by nodes Z

inductive Mark2 (c : Stages.Data) (x : T A) (k : Nat) : T (Option A) → Prop where
  | atHead {R : T (Option A)} : Mark2 c x k (stage c k x R)
  | inside {M : T A} {R : T (Option A)} : Has c x k R → Mark2 c x k (stage c k M R)

inductive All2 (e : Stages.Data) (D : T A → Prop) (k : Nat) : T (Option A) → Prop where
  | step {M : T A} {R : T (Option A)} : D M → Tail e D k R → All2 e D k (stage e k M R)

theorem look2 (d : Ends e D) (a : Mark2 c x k u) (b : All2 e D k v)
    (l : Red (lam u) r) (h : Red (lam v) r) :
    ∃ y z, D y ∧ Red x z ∧ Red y z ∧ nodes z < nodes r := by
  obtain ⟨w,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,eq',q⟩ := Shorten.binder h
  cases lam.inj eq'
  have f : Find x D w := by
    cases b with
    | step g t =>
      cases a with
      | atHead => exact compare2 d x w |>.1 (.inl rfl) g t p q
      | inside m => exact compare2 d x w |>.1 (.inr m) g t p q
  obtain ⟨_,_,o,i,j,bound⟩ := f
  exact ⟨_,_,o,i,j,by rw [nodes]; omega⟩

theorem twoListLook (c e : Stages.Data) (x y : T A) (r : T A)
    (l : Red (L c x) r) (h : Red (L e y) r) :
    ∃ t v, (t = y ∨ Literal e t) ∧ Red x v ∧ Red t v ∧ nodes v < nodes r := by
  obtain ⟨t,z,dt,rx,rt,sz⟩ :=
    look2 (D := fun z : T A => z = y ∨ Literal e z)
      (fun k => ⟨.inr ((ends e k).1),.inr ((ends e k).2)⟩)
      (.atHead) (.step (.inl rfl) .nil) l h
  exact ⟨t,z,dt,rx,rt,by simpa using sz⟩

theorem closedTwoListLook (c e : Stages.Data) (x y r : Closed)
    (l : Red (L c x) r) (h : Red (L e y) r) :
    ∃ t v, (t = y ∨ Literal e t) ∧ Red x v ∧ Red t v ∧ nodes v < nodes r :=
  twoListLook c e x y r l h

theorem sameListLook (c : Stages.Data) (x y r : Closed)
    (l : Red (L c x) r) (h : Red (L c y) r) :
    ∃ t v, (t = y ∨ Literal c t) ∧ Red x v ∧ Red t v ∧ nodes v < nodes r :=
  closedTwoListLook c c x y r l h

#print axioms twoListLook
#print axioms closedTwoListLook
#print axioms sameListLook

end FrontierResearch.PrivateTwoLists
```
