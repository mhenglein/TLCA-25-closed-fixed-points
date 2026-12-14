import FrontierResearch.InnerDelay.Carry

/-! The projection returns the actual right source. Its comparison starts
at the whole open payload on the left, with no increase in the budget. -/
namespace FrontierResearch.InnerDelay.Match
open Carry
open T Stages Recurrence Directed Directed.Budget Directed.Project
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {k i : Nat} {P R S V U Z : Body} {M N Y : Closed}

def Hit (c : Data) (i : Nat) (P : Body) (Y : Closed) :=
  ∃ M, Source c Y M ∧ ∃ T, Rounds i P (a ·ₗ w T) ∧ Red M T

def OnStage (c : Data) (i : Nat) (P : Body) (Y : Closed) (Z : Body) :=
  ∀ {k N S v t}, Source c Y N → Stored c Y k S →
    Z = v ·ₗ t → Position c P k i v t → Red (stage c k N S) Z → Hit c i P Y

def OnTail (c : Data) (i : Nat) (P : Body) (Y : Closed) (Z : Body) :=
  ∀ {k R S}, Marked c P k R → Stored c Y k S → Rounds i R Z → Red S Z → Hit c i P Y

def Below (c : Data) (i : Nat) (P : Body) (Y : Closed) (Z : Body) :=
  ∀ z, nodes z < nodes Z → OnStage c i P Y z ∧ OnTail c i P Y z

theorem checkStage (ih : Below c i P Y Z) : OnStage c i P Y Z := by
  intro k N S v t g w1 e h d
  obtain ⟨_,_,v1,t1,tr,e1,r,l⟩ := stageCases d
  obtain ⟨rfl,rfl⟩ := app.inj (e1.symm.trans e)
  obtain ⟨src,u⟩ := moved tr g w1
  subst Z
  cases h with
  | direct p =>
    cases r with
    | visible q => exact ⟨_,src,_,p,q⟩
  | @wait b _ p =>
    cases r with
    | pending q =>
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ t1) := by
        rw [nodesRen,nodes,nodes]; omega
      obtain ⟨_,_,e,z⟩ := ordinary .first p
      exact (ih _ lt).1 (.inr ⟨_,.inl rfl⟩) (.cons src .name) e z q
  | tail m p =>
    have lt : nodes t1 < nodes (v1 ·ₗ t1) := by rw [nodes]; omega
    exact (ih _ lt).2 m u p l

theorem parts {D : Body} (l : ∀ {b}, Red D (lam b) → False)
    (r : Rounds i (D ·ₗ R) Z) (d : Stored c Y k S) (s : Red S Z) :
    ∃ T W v t, Source c Y T ∧ Stored c Y k W ∧ Z = v ·ₗ t ∧ Rounds i D v ∧
      Rounds i R t ∧ Red (item c (k+1) T) v ∧ Red W t := by
  obtain ⟨v,t,rfl,p,q⟩ := inertApp r (fun z => l z)
  have y : ∃ T W, Source c Y T ∧ Stored c Y k W ∧
      Red (item c (k+1) T ·ₗ W) (v ·ₗ t) := by
    cases d with
    | name =>
      have a1 : Rigid a := by intro _ x; cases x; rfl
      cases a1.eq s
    | cons n t1 => exact ⟨_,_,n,t1,s⟩
    | nil =>
      rcases gCases s with ⟨_,_,_,e,f⟩ | later
      · obtain ⟨rfl,rfl⟩ := app.inj e
        exact (l ((erase p).trans f)).elim
      · exact ⟨_,_,.inr ⟨_,.inr rfl⟩,.nil,later⟩
  obtain ⟨_,_,f,j,b⟩ := y
  obtain ⟨_,_,e,g,h⟩ := nonempty b
  obtain ⟨rfl,rfl⟩ := app.inj e
  exact ⟨_,_,_,_,f,j,rfl,p,q,g,h⟩

theorem checkTail (ih : Below c i P Y Z) : OnTail c i P Y Z := by
  intro k R S h d r s
  cases h with
  | first =>
    obtain ⟨_,_,v,t,g,_,rfl,p,_,f,_⟩ := parts never r d s
    have lt : nodes v < nodes (v ·ₗ t) := by rw [nodes]; omega
    obtain ⟨_,_,e,z⟩ := locate p
    exact (ih _ lt).1 g .nil e z f
  | later m =>
    obtain ⟨_,_,v,t,_,u,rfl,_,q,_,f⟩ := parts noLam r d s
    have lt : nodes t < nodes (v ·ₗ t) := by rw [nodes]; omega
    exact (ih _ lt).2 m u q f

theorem inspect (c : Data) (i : Nat) (P : Body) (Y : Closed) (Z : Body) :
    OnStage c i P Y Z ∧ OnTail c i P Y Z := by
  have ih : Below c i P Y Z := by
    intro z lt
    exact inspect c i P Y z
  exact ⟨checkStage ih,checkTail ih⟩
termination_by nodes Z

theorem matchOpen (h : Compare i (lam (cell c 0 P)) (Shorten.out (body c) Y)) :
    Hit c i P Y := by
  obtain ⟨_,l,r⟩ := h
  rw [outBody] at r
  obtain ⟨u,rfl,p⟩ := binder l
  obtain ⟨_,e,q⟩ := Shorten.binder r
  cases lam.inj e
  obtain ⟨_,_,e,z⟩ := locate p
  exact (inspect c i P Y u).1 (.inl rfl) .nil e z q

end FrontierResearch.InnerDelay.Match
