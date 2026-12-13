import FrontierResearch.PairedReturn.Read

/-! C020 with two related endpoints in place of a common endpoint.
    The hypotheses refer only to the selected payload on the left.
    We reuse the exact head views and payload tracking of Stages and Payload. -/
namespace FrontierResearch.PairedReturn.Trace
open T Stages Recurrence Marks Read
open Payload (Has Allowed Tail entryOK twiceOK onLeft onRight)
open TwoClasses.Gate (classifierCases)
local infixl:70 " ·ₗ " => T.app
variable {c : Stages.Data} {k : Nat} {X Y M N P Q : Closed} {R S U V Z Z' : Body}

def Off (c : Stages.Data) (X : Closed) := ∀ {N}, Listed c N → ¬ Meet X N

theorem noVar {x : Option Empty} (h : Red (stage c k M R) (var x ·ₗ U)) : False := by
  obtain ⟨_,_,_,_,_,e,g,_⟩ := stageCases h
  cases e
  cases g

theorem pendingClear {b : T (Option (Option Empty))}
    (h : Red (stage c k M R) (ren closeName b)) : Clear (lam b) := by
  intro _ _ l
  cases l
  exact noVar h

theorem noVisible (v u : Body) : ¬ Slots.Shape Factor.I Factor.I (v ·ₗ (a ·ₗ u)) := by
  intro e
  cases e

theorem visibleParts {f g m n : Body} (h : Match (f ·ₗ (a ·ₗ m)) (g ·ₗ (a ·ₗ n))) :
    Match m n := by
  cases h with
  | ap _ j => exact (parts j (clearHead _ _)).2
  | mark i j d =>
    rcases d with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (noVisible _ _ i).elim
    · exact (noVisible _ _ j).elim

def StagesAgree (c : Stages.Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ {k M R N S Z'}, (M = X ∨ Has c X k R) → Allowed c Y N → Tail c Y k S →
    Red (stage c k M R) Z → Red (stage c k N S) Z' → Match Z Z' → Less X Y Z

def TailsAgree (c : Stages.Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ {k R S Z'}, Has c X k R → Tail c Y k S → Red R Z → Red S Z' → Match Z Z' → Less X Y Z

def Smaller (c : Stages.Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ z, nodes z < nodes Z → StagesAgree c X Y z ∧ TailsAgree c X Y z

theorem readOp (off : Off c X) (ih : Smaller c X Y (V ·ₗ U)) (d : Allowed c Y N)
    (l : View c k X V) (r : View c k N Z') (h : Match V Z') : Less X Y (V ·ₗ U) := by
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have j := (visibleParts h).cancelShift
      rcases d with rfl | t
      · exact ⟨_,_,p,q,j,by simp only [nodes,w,nodesRen]; omega⟩
      · exact (off t ⟨_,_,p,q,j⟩).elim
    | pending q => cases h with | mark _ i => exact (pendingClear q i).elim
  | @pending b p =>
    cases r with
    | visible => cases h with | mark i => exact (pendingClear p i).elim
    | pending q =>
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      have j := (bodies h (pendingClear p)).rename closeName
      exact grow ((ih _ lt).1 (.inr .first) (entryOK _ _ _) (.cons d .name) p q j) lt

theorem stages (off : Off c X) (ih : Smaller c X Y Z) : StagesAgree c X Y Z := by
  intro k M R N S Z' h g t r s z
  have clear : Clear Z := clearNoLam (m := Z) (fun _ l => noLam (r.trans l))
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,rfl,d,a2⟩ := stageCases s
  obtain ⟨i,j⟩ := parts z clear
  obtain ⟨n,w⟩ := onRight b g t
  rcases onLeft f h with rfl | e
  · exact readOp off ih n l d i
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 e w a1 a2 j) lt

theorem itemClear (l : Red (item c (k+1) M ·ₗ R) Z) : Clear Z := by
  apply clearNoLam
  intro b h
  obtain ⟨_,_,e,_⟩ := nonempty (l.trans h)
  cases e

theorem rightItem (l : Red (item c (k+1) M ·ₗ R) Z)
    (d : Tail c Y k S) (r : Red S Z') (h : Match Z Z') :
    ∃ N U, Allowed c Y N ∧ Tail c Y k U ∧ Red (item c (k+1) N ·ₗ U) Z' := by
  have clear : Clear Z := itemClear l
  obtain ⟨_,_,rfl,g,_⟩ := nonempty l
  cases d with
  | name =>
    have e : Rigid a := by intro _ p; cases p; rfl
    cases e.eq r
    cases h with | mark i => exact (clear i).elim
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,rfl,f⟩ | later
    · obtain ⟨_,u,j⟩ := (parts h clear).1.symm.red f
      cases j with
      | abs => exact (noLam (g.trans u)).elim
      | mark _ w => exact (clearNoLam (fun _ p => noLam (g.trans (u.trans p))) w).elim
    · exact ⟨_,_,twiceOK _ _ _,.nil,later⟩

theorem matchItems (ih : Smaller c X Y Z) (a1 : M = X ∨ Has c X k R)
    (a2 : Tail c Y k S) (l : Red (item c (k+1) M ·ₗ R) Z)
    (r : Red S Z') (h : Match Z Z') : Less X Y Z := by
  obtain ⟨_,_,g,t,u⟩ := rightItem l a2 r h
  have clear : Clear Z := itemClear l
  obtain ⟨v,w,rfl,p,q⟩ := nonempty l
  obtain ⟨_,_,rfl,f,b⟩ := nonempty u
  obtain ⟨i,j⟩ := parts h clear
  rcases a1 with rfl | e
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).1 (.inl rfl) g .nil p f i) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 e t q b j) lt

theorem tails (ih : Smaller c X Y Z) : TailsAgree c X Y Z := by
  intro k R S Z' h d l r z
  cases h with
  | first => exact matchItems ih (.inl rfl) d l r z
  | later e => exact matchItems ih (.inr e) d l r z

theorem compare (off : Off c X) (Y : Closed) (Z : Body) :
    StagesAgree c X Y Z ∧ TailsAgree c X Y Z := by
  have ih : Smaller c X Y Z := by
    intro z lt
    exact compare off Y z
  exact ⟨stages off ih,tails ih⟩
termination_by nodes Z

theorem outClear (l : Red (Shorten.out (body c) X) P) : Clear P := by
  rw [outBody] at l
  obtain ⟨_,rfl,r⟩ := Shorten.binder l
  intro _ _ i
  cases i
  exact noVar r

theorem outLess (off : Off c X) (l : Red (Shorten.out (body c) X) P)
    (r : Red (Shorten.out (body c) Y) Q) (h : Match P Q) : Less X Y P := by
  have e : Clear P := outClear l
  rw [outBody] at l r
  obtain ⟨u,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,rfl,q⟩ := Shorten.binder r
  exact grow ((compare off Y u).1 (.inl rfl) (.inl rfl) .nil p q (bodies h e))
    (Nat.lt_succ_self (nodes u))

theorem classifierClear (l : Red (classifier c ·ₗ X) P) : Clear P := by
  have s : Red (classifier c ·ₗ X) (Shorten.out (body c) X) := Generator.fire
  obtain ⟨_,i,j⟩ := l.confluent s
  intro _ _ k
  obtain ⟨_,_,_,_,v⟩ := k.follow i
  exact outClear j v

theorem classifierLess (off : Off c X) (l : Red (classifier c ·ₗ X) P)
    (r : Red (classifier c ·ₗ Y) Q) (h : Match P Q) : Less X Y P := by
  have e : Clear P := classifierClear l
  rcases classifierCases l with ⟨_,_,rfl,i⟩ | i <;>
    rcases classifierCases r with ⟨_,_,rfl,j⟩ | j
  · exact ⟨_,_,i,j,(parts h e).2,by rw [nodes]; omega⟩
  · rw [outBody] at j
    obtain ⟨_,rfl,_⟩ := Shorten.binder j
    cases h with | mark f => exact (e f).elim
  · rw [outBody] at i
    obtain ⟨_,rfl,_⟩ := Shorten.binder i
    cases h with | mark f => exact (e f).elim
  · exact outLess off i j h

theorem recover (off : Off c X) (h : Meet (classifier c ·ₗ X) (classifier c ·ₗ Y)) : Meet X Y := by
  obtain ⟨_,_,l,r,g⟩ := h
  obtain ⟨_,_,i,j,k,_⟩ := classifierLess off l r g
  exact ⟨_,_,i,j,k⟩

end FrontierResearch.PairedReturn.Trace
