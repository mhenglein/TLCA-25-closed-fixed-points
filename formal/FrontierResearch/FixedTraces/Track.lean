import FrontierResearch.FixedTraces.Stage
import FrontierResearch.Directed.Budget

/-! Follow one selected open payload and test all possible counterparts,
    including those in already expanded subtrees. The direction can be
    chosen independently at each use of the theorem. -/
namespace FrontierResearch.FixedTraces.Track
open T Recurrence Stage
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {c : Stages.Data} {k : Nat} {X M N : T A} {D : T A → Prop}
  {R S U V Z W : T (Option A)}

def Ends (c : Stages.Data) (D : T A → Prop) :=
  ∀ k, D (entry c k) ∧ D (twice c k)

inductive Has (c : Stages.Data) (X : T A) : Nat → T (Option A) → Prop where
  | first {k : Nat} {R U : T (Option A)} : Has c X k (stage c (k+1) X U ·ₗ R)
  | deep {k : Nat} {M : T A} {R U : T (Option A)} : Has c X (k+1) U → Has c X k (stage c (k+1) M U ·ₗ R)
  | later {k : Nat} {M : T A} {R U : T (Option A)} : Has c X k R → Has c X k (stage c (k+1) M U ·ₗ R)

inductive Tail (c : Stages.Data) (D : T A → Prop) : Nat → T (Option A) → Prop where
  | nil {k : Nat} : Tail c D k (gAt c k)
  | name {k : Nat} : Tail c D k free
  | cons {k : Nat} {M : T A} {R U : T (Option A)} : D M → Tail c D (k+1) U → Tail c D k R →
      Tail c D k (stage c (k+1) M U ·ₗ R)

theorem onLeft (t : Travel c k M R N S) (h : M = X ∨ Has c X k R) :
    N = X ∨ Has c X k S := by
  induction t with
  | refl => exact h
  | more _ ih =>
    apply ih
    right
    rcases h with rfl | d
    · exact .first
    · exact .later d

theorem onRight (e : Ends c D) (t : Travel c k M R N S) (h : D M) (d : Tail c D k R) :
    D N ∧ Tail c D k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (e _).1 (.cons h .nil d)

def Find (X : T A) (D : T A → Prop) (Z : T (Option A)) : Prop :=
  ∃ Y P, D Y ∧ Red X P ∧ Red Y P ∧ nodes P ≤ nodes Z

theorem grow (w : Find X D U) (l : nodes U < nodes Z) : Find X D Z := by
  obtain ⟨_,_,a,b,h,d⟩ := w
  exact ⟨_,_,a,b,h,Nat.le_trans d (Nat.le_of_lt l)⟩

def StagesAgree (c : Stages.Data) (X : T A) (D : T A → Prop) (Z : T (Option A)) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → D N → Tail c D k S →
    Red (stage c k M R) Z → Red (stage c k N S) Z → Find X D Z

def TailsAgree (c : Stages.Data) (X : T A) (D : T A → Prop) (Z : T (Option A)) :=
  ∀ {k R S}, Has c X k R → Tail c D k S → Red R Z → Red S Z → Find X D Z

def Smaller (c : Stages.Data) (X : T A) (D : T A → Prop) (Z : T (Option A)) :=
  ∀ z, nodes z < nodes Z → StagesAgree c X D z ∧ TailsAgree c X D z

theorem readOp (a : Ends c D) (ih : Smaller c X D (V ·ₗ U)) (d : D N)
    (l : View c k X V) (r : View c k N V) : Find X D (V ·ₗ U) := by
  generalize e : V = v at r
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have a1 := (app.inj (app.inj e).2).2
      have a2 := congrArg (sub (plug X)) a1
      unfold wA at a2
      rw [cancel,cancel] at a2
      cases a2
      exact ⟨_,_,d,p,q,by simp only [nodes,wA,nodesRen]; omega⟩
    | pending => cases e
  | @pending b p =>
    cases r with
    | visible => cases e
    | pending q =>
      cases lam.inj e
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        simp only [nodesRen,nodes]; omega
      exact grow ((ih _ lt).1 (.inr .first) (a _).1 (.cons d .nil .name) p q) lt

theorem stages (a : Ends c D) (ih : Smaller c X D Z) : StagesAgree c X D Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,e,d,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨n,w⟩ := onRight a b g t
  rcases onLeft f h with rfl | z
  · exact readOp a ih n l d
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 z w a1 a2) lt

theorem parts (h : Red (stage c k M U ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Red (stage c k M U) v ∧ Red R t := by
  obtain ⟨_,p⟩ := Directed.Budget.count h
  obtain ⟨_,_,e,l,r⟩ := Directed.Budget.inertApp p noLam
  exact ⟨_,_,e,Directed.Budget.erase l,Directed.Budget.erase r⟩

theorem rightItem (a : Ends c D) (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (d : Tail c D k S) (r : Red S Z) :
    ∃ N V W, D N ∧ Tail c D (k+1) V ∧ Tail c D k W ∧ Red (stage c (k+1) N V ·ₗ W) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := parts l
  cases d with
  | name =>
    have e : Rigid (free : T (Option A)) := by intro _ g; cases g; rfl
    cases e.eq r
  | cons n t u => exact ⟨_,_,_,n,t,u,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,_,(a _).2,.nil,.nil,later⟩

theorem items (a : Ends c D) (ih : Smaller c X D Z)
    (h : (M = X ∨ Has c X (k+1) U) ∨ Has c X k R)
    (d : Tail c D k S) (l : Red (stage c (k+1) M U ·ₗ R) Z) (r : Red S Z) : Find X D Z := by
  obtain ⟨_,_,_,g,t,u,b⟩ := rightItem a l d r
  obtain ⟨v,w,rfl,p,q⟩ := parts l
  obtain ⟨_,_,e,f,j⟩ := parts b
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases h with i | i
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).1 i g t p f) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 i u q j) lt

theorem tails (a : Ends c D) (ih : Smaller c X D Z) : TailsAgree c X D Z := by
  intro k R S h d l r
  cases h with
  | first => exact items a ih (.inl (.inl rfl)) d l r
  | deep t => exact items a ih (.inl (.inr t)) d l r
  | later t => exact items a ih (.inr t) d l r

theorem compare (a : Ends c D) (X : T A) (Z : T (Option A)) :
    StagesAgree c X D Z ∧ TailsAgree c X D Z := by
  have ih : Smaller c X D Z := by
    intro z lt
    exact compare a X z
  exact ⟨stages a ih,tails a ih⟩
termination_by nodes Z

end FrontierResearch.FixedTraces.Track
