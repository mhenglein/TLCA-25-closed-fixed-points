import FrontierResearch.Directed.Budget
import FrontierResearch.Payload

/-! The left output has a budget, the right output has an ordinary path.
    On the right we retain the actual source term, even at a list entry.
    The recursive measure is the size of the common endpoint. -/
namespace FrontierResearch.Directed.Project
open Budget
open T Stages Recurrence
open Payload (Has onLeft)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {k i : Nat} {X Y M N : Closed} {R S U V Z : Body}

def End (c : Data) (M : Closed) := ∃ k, M = entry c k ∨ M = twice c k
def Source (c : Data) (Y M : Closed) := M = Y ∨ End c M
def Found (c : Data) (i : Nat) (X Y : Closed) :=
  ∃ M, Source c Y M ∧ Compare i X M

inductive Stored (c : Data) (Y : Closed) (k : Nat) : Body → Prop where
  | nil : Stored c Y k (gAt c k)
  | name : Stored c Y k a
  | cons {M : Closed} {R : Body} :
      Source c Y M → Stored c Y k R → Stored c Y k (item c (k+1) M ·ₗ R)

theorem moved (t : Travel c k M R N S) (h : Source c Y M) (d : Stored c Y k R) :
    Source c Y N ∧ Stored c Y k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (.inr ⟨_,.inl rfl⟩) (.cons h d)

/-- The visible argument still has its original source, and a pending
    binder still has the selected occurrence in its first tail item. -/
inductive Seen (c : Data) (k i : Nat) (M : Closed) : Body → Prop where
  | visible {v t : Body} : Rounds i (a ·ₗ w M) t → Seen c k i M (v ·ₗ t)
  | pending {b : T (Option (Option Empty))} :
      Rounds i (stage c k (entry c k) (item c (k+1) M ·ₗ a)) (ren closeName b) →
      Seen c k i M (lam b)

theorem stopBudget (h : Rounds i (stage c k M R) Z) :
    ∃ N S v t, Travel c k M R N S ∧ Z = v ·ₗ t ∧ Seen c k i N v ∧ Rounds i S t := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,e⟩ := Stages.count p
  obtain ⟨_,_,u,s⟩ := stopped e
  rcases s with ⟨_,rfl⟩ | rfl
  · obtain ⟨_,_,rfl,l,t⟩ := innerApp r
    obtain ⟨_,_,rfl,_,z⟩ := innerApp l
    exact ⟨_,_,_,_,u,rfl,.visible z,t⟩
  · obtain ⟨_,_,rfl,l,t⟩ := innerApp r
    obtain ⟨_,rfl,z⟩ := innerLam l
    refine ⟨_,_,_,_,u,rfl,.pending ?_,t⟩
    rw [←openRow]
    exact map (ren closeName) (fun d => d.rename closeName) z

def AtStage (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → Source c Y N → Stored c Y k S →
    Rounds i (stage c k M R) Z → Red (stage c k N S) Z → Found c i X Y

def AtTail (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ {k R S}, Has c X k R → Stored c Y k S → Rounds i R Z → Red S Z → Found c i X Y

def Before (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :=
  ∀ z, nodes z < nodes Z → AtStage c i X Y z ∧ AtTail c i X Y z

theorem current (ih : Before c i X Y (V ·ₗ U)) (s : Source c Y N)
    (l : Seen c k i X V) (r : View c k N V) : Found c i X Y := by
  generalize eq : V = v at r
  cases l with
  | @visible f t p =>
    cases r with
    | @visible g m q =>
      cases (app.inj eq).2
      have inert : ∀ {b}, Red a (lam b) → False := by
        intro b e
        have d : Rigid a := by intro _ j; cases j; rfl
        cases d.eq e
      obtain ⟨_,_,w1,_,d⟩ := inertApp p inert
      cases (app.inj w1).2
      have z := map (sub (plug ident)) (fun h => h.subst (fun _ => .refl _)) d
      rw [w,w,cancel,cancel] at z
      exact ⟨N,s,m,z,q⟩
    | pending => cases eq
  | @pending b p =>
    cases r with
    | visible => cases eq
    | pending q =>
      cases lam.inj eq
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      exact (ih _ lt).1 (.inr .first) (.inr ⟨_,.inl rfl⟩) (.cons s .name) p q

theorem stageStep (ih : Before c i X Y Z) : AtStage c i X Y Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,l,rfl,b,d⟩ := stopBudget r
  obtain ⟨_,_,_,_,f,e,a1,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨src,tail⟩ := moved f g t
  rcases onLeft l h with rfl | z
  · exact current ih src b a1
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact (ih _ lt).2 z tail d a2

/-- Only the right side needs to expand a terminal G. -/
theorem expose (l : Red (item c (k+1) M ·ₗ R) Z) (d : Stored c Y k S) (r : Red S Z) :
    ∃ N U, Source c Y N ∧ Stored c Y k U ∧ Red (item c (k+1) N ·ₗ U) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := nonempty l
  cases d with
  | name =>
    have z : Rigid a := by intro _ g; cases g; rfl
    cases z.eq r
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,.inr ⟨k,.inr rfl⟩,.nil,later⟩

theorem itemStep (ih : Before c i X Y Z) (h : M = X ∨ Has c X k R)
    (d : Stored c Y k S) (l : Rounds i (item c (k+1) M ·ₗ R) Z)
    (r : Red S Z) : Found c i X Y := by
  obtain ⟨_,_,g,t,u⟩ := expose (erase l) d r
  obtain ⟨v,b,rfl,p,q⟩ := inertApp l (fun z => noLam z)
  obtain ⟨_,_,e,f,w1⟩ := nonempty u
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases h with rfl | h
  · have lt : nodes v < nodes (v ·ₗ b) := by rw [nodes]; omega
    exact (ih _ lt).1 (.inl rfl) g .nil p f
  · have lt : nodes b < nodes (v ·ₗ b) := by rw [nodes]; omega
    exact (ih _ lt).2 h t q w1

theorem tailStep (ih : Before c i X Y Z) : AtTail c i X Y Z := by
  intro k R S h d l r
  cases h with
  | first => exact itemStep ih (.inl rfl) d l r
  | later z => exact itemStep ih (.inr z) d l r

theorem descend (c : Data) (i : Nat) (X Y : Closed) (Z : Body) :
    AtStage c i X Y Z ∧ AtTail c i X Y Z := by
  have ih : Before c i X Y Z := by
    intro z lt
    exact descend c i X Y z
  exact ⟨stageStep ih,tailStep ih⟩
termination_by nodes Z

/-- No off-list hypothesis. The witness is literally Y or an endpoint. -/
theorem project (h : Compare i (Shorten.out (body c) X) (Shorten.out (body c) Y)) :
    Found c i X Y := by
  obtain ⟨_,l,r⟩ := h
  rw [outBody] at l r
  obtain ⟨u,rfl,p⟩ := binder l
  obtain ⟨_,e,q⟩ := Shorten.binder r
  cases lam.inj e
  exact (descend c i X Y u).1 (.inl rfl) (.inl rfl) .nil p q

end FrontierResearch.Directed.Project
