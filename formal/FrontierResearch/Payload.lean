import FrontierResearch.Stages

/-! Follow a selected closed argument on one side and account for
    every possible counterpart on the other. The selected argument
    is never assumed to have a normal form. -/
namespace FrontierResearch.Payload
open T Stages Recurrence
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {k : Nat} {X Y M N : Closed} {R S U V Z : Body}

/-- A selected argument occurs in at least one item of the left tail. -/
inductive Has (c : Data) (X : Closed) (k : Nat) : Body → Prop where
  | first {R : Body} : Has c X k (item c (k+1) X ·ₗ R)
  | later {R : Body} {M : Closed} :
      Has c X k R → Has c X k (item c (k+1) M ·ₗ R)

/-- Possible payloads in the right description. -/
def Allowed (c : Data) (Y M : Closed) : Prop := M = Y ∨ Listed c M

inductive Tail (c : Data) (Y : Closed) (k : Nat) : Body → Prop where
  | nil : Tail c Y k (gAt c k)
  | name : Tail c Y k a
  | cons {M : Closed} {R : Body} :
      Allowed c Y M → Tail c Y k R → Tail c Y k (item c (k+1) M ·ₗ R)

theorem entryOK (c : Data) (Y : Closed) (k : Nat) : Allowed c Y (entry c k) :=
  .inr ⟨k,.inl .refl⟩

theorem twiceOK (c : Data) (Y : Closed) (k : Nat) : Allowed c Y (twice c k) :=
  .inr ⟨k,.inr .refl⟩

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

theorem onRight (t : Travel c k M R N S) (h : Allowed c Y M) (d : Tail c Y k R) :
    Allowed c Y N ∧ Tail c Y k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (entryOK _ _ _) (.cons h d)

/-- The bound refers to the actual endpoint being inspected. -/
def Find (X Y : Closed) (Z : Body) : Prop :=
  ∃ P, Red X P ∧ Red Y P ∧ nodes P ≤ nodes Z

theorem grow (w : Find X Y U) (l : nodes U < nodes Z) : Find X Y Z := by
  obtain ⟨_,a,b,h⟩ := w
  exact ⟨_,a,b,Nat.le_trans h (Nat.le_of_lt l)⟩

def StagesAgree (c : Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → Allowed c Y N → Tail c Y k S →
    Red (stage c k M R) Z → Red (stage c k N S) Z → Find X Y Z

def TailsAgree (c : Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ {k R S}, Has c X k R → Tail c Y k S → Red R Z → Red S Z → Find X Y Z

def Smaller (c : Data) (X Y : Closed) (Z : Body) : Prop :=
  ∀ z, nodes z < nodes Z → StagesAgree c X Y z ∧ TailsAgree c X Y z

theorem readVisible (off : ¬ Listed c X) (d : Allowed c Y N)
    (l : Red X M) (r : Red N M) (v t : Body) : Find X Y (v ·ₗ (a ·ₗ w M) ·ₗ t) := by
  rcases d with rfl | ⟨k,h⟩
  · exact ⟨_,l,r,by simp only [nodes,w,nodesRen]; omega⟩
  · have e := l.sound.trans r.sound.symm
    exact (off ⟨k,h.imp (fun i => e.trans i) (fun i => e.trans i)⟩).elim

theorem readOp (off : ¬ Listed c X)
    (ih : Smaller c X Y (V ·ₗ U)) (d : Allowed c Y N)
    (l : View c k X V) (r : View c k N V) : Find X Y (V ·ₗ U) := by
  generalize e : V = v at r
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have a1 := (app.inj (app.inj e).2).2
      have a2 := congrArg (sub (plug ident)) a1
      unfold w at a2
      rw [cancel,cancel] at a2
      cases a2
      exact readVisible off d p q g U
    | pending => cases e
  | @pending b p =>
    cases r with
    | visible => cases e
    | pending q =>
      cases lam.inj e
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      exact grow ((ih _ lt).1 (.inr .first) (entryOK _ _ _) (.cons d .name) p q) lt

theorem stages (off : ¬ Listed c X) (ih : Smaller c X Y Z) :
    StagesAgree c X Y Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,e,d,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨n,w⟩ := onRight b g t
  rcases onLeft f h with rfl | z
  · exact readOp off ih n l d
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 z w a1 a2) lt

/-- The left application has a stage as operator. If the right tail
    reduces to the same syntax it cannot have stopped before the G step. -/
theorem rightItem (l : Red (item c (k+1) M ·ₗ R) Z)
    (d : Tail c Y k S) (r : Red S Z) :
    ∃ N U, Allowed c Y N ∧ Tail c Y k U ∧ Red (item c (k+1) N ·ₗ U) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := nonempty l
  cases d with
  | name =>
    have e : Rigid a := by intro _ g; cases g; rfl
    cases e.eq r
  | cons n t => exact ⟨_,_,n,t,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,twiceOK _ _ _,.nil,later⟩

theorem matchItems (ih : Smaller c X Y Z)
    (a1 : M = X ∨ Has c X k R)
    (a2 : Tail c Y k S) (l : Red (item c (k+1) M ·ₗ R) Z)
    (r : Red S Z) : Find X Y Z := by
  obtain ⟨_,_,g,t,u⟩ := rightItem l a2 r
  obtain ⟨v,w,rfl,p,q⟩ := nonempty l
  obtain ⟨_,_,e,f,b⟩ := nonempty u
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases a1 with rfl | h
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).1 (.inl rfl) g .nil p f) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 h t q b) lt

theorem tails (ih : Smaller c X Y Z) : TailsAgree c X Y Z := by
  intro k R S h d l r
  cases h with
  | first => exact matchItems ih (.inl rfl) d l r
  | later z => exact matchItems ih (.inr z) d l r

theorem compare (off : ¬ Listed c X) (Y : Closed) (Z : Body) :
    StagesAgree c X Y Z ∧ TailsAgree c X Y Z := by
  have ih : Smaller c X Y Z := by
    intro z lt
    exact compare off Y z
  exact ⟨stages off ih,tails ih⟩
termination_by nodes Z

/-- Only X must avoid the list. Y can be any closed term. -/
theorem shorten {P : Closed} (off : ¬ Listed c X)
    (l : Red (Shorten.out (body c) X) P) (r : Red (Shorten.out (body c) Y) P) :
    Shorten.Smaller X Y P := by
  rw [outBody] at l r
  obtain ⟨u,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,e,q⟩ := Shorten.binder r
  cases lam.inj e
  obtain ⟨_,i,j,n⟩ :=
    (compare off Y u).1 (.inl rfl) (.inl rfl) .nil p q
  exact ⟨_,i,j,by rw [nodes]; omega⟩

theorem fixedOfBeta {H : Closed} (f : Fixed H X) (e : Beta X Y) : Fixed H Y :=
  (Beta.app .refl e.symm).trans (f.trans e)

def Excludes (c : Data) : Prop :=
  ∀ k, (¬ Fixed (classifier c) (entry c k)) ∧ (¬ Fixed (classifier c) (twice c k))

theorem outside (h : Excludes c) (f : Fixed (classifier c) X) : ¬ Listed c X := by
  rintro ⟨k,e | e⟩
  · exact (h k).1 (fixedOfBeta f e)
  · exact (h k).2 (fixedOfBeta f e)

theorem criterion (h : Excludes c) : Shorten.Shortens (body c) :=
  fun _ _ f _ _ l r => shorten (outside h f) l r

theorem infinite (h : Excludes c) : Infinite (classifier c) :=
  Shorten.infinite .refl (criterion h)

/-- An image cannot be the identity. Its open body is always an application. -/
theorem notId (c : Data) (X : Closed) : ¬ Beta (classifier c ·ₗ X) ident := by
  intro h
  have g : Beta (classifier c ·ₗ X) (Shorten.out (body c) X) := Beta.root
  rw [outBody] at g
  obtain ⟨_,l,r⟩ := churchRosser.mp (g.symm.trans h)
  have e : Rigid ident := rigidLam (by intro _ k; cases k; rfl)
  cases e.eq r
  obtain ⟨_,j,k⟩ := Shorten.binder l
  cases lam.inj j
  obtain ⟨_,_,_,_,_,b,_⟩ := stageCases k
  cases b

theorem constantList (s d t : Closed) : Excludes ⟨const ident,s,d,t⟩ := by
  let c : Data := ⟨const ident,s,d,t⟩
  have g : ∀ z : Closed, ¬ Fixed (classifier c) (const ident ·ₗ z) :=
    fun z f => notId c _ (f.trans (constApply ident z))
  exact fun k => ⟨g (index c k),g (d ·ₗ index c k)⟩

theorem exampleInfinite (s d t : Closed) : Infinite (classifier ⟨const ident,s,d,t⟩) :=
  infinite (constantList s d t)

/-- A variable head never consumes its next argument. -/
theorem aRed (h : Red (a ·ₗ U ·ₗ V) Z) :
    ∃ l r, Z = a ·ₗ l ·ₗ r ∧ Red U l ∧ Red V r := by
  obtain ⟨_,p,s⟩ := WeakHead.factor h
  cases p with
  | step g => cases g with | left g => cases g with | left g => cases g
  | refl =>
    cases s with
    | app l r =>
      cases l with
      | app i j => cases i; exact ⟨_,_,rfl,j,r⟩

theorem notShift (M : Closed) (U : Body) : w M ≠ a ·ₗ U := by
  cases M with
  | var x => nomatch x
  | lam => intro e; cases e
  | app l r => cases l with
    | var x => nomatch x
    | app | lam => intro e; cases e

def pair (M N : Closed) := lam (a ·ₗ w M ·ₗ w N)

theorem notPair (c : Data) (X M N : Closed) :
    ¬ Beta (classifier c ·ₗ X) (pair M N) := by
  intro h
  have g : Beta (classifier c ·ₗ X) (Shorten.out (body c) X) := Beta.root
  rw [outBody] at g
  obtain ⟨_,l,r⟩ := churchRosser.mp (g.symm.trans h)
  obtain ⟨_,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,j,q⟩ := Shorten.binder r
  cases lam.inj j
  obtain ⟨_,_,rfl,u,_⟩ := aRed q
  obtain ⟨_,_,_,_,_,b,v,_⟩ := stageCases p
  obtain ⟨rfl,rfl⟩ := app.inj b
  cases v with
  | visible =>
    obtain ⟨_,_,e⟩ := unrename M u
    exact notShift _ _ e.symm

def InPairs (c : Data) : Prop :=
  ∀ k, (∃ M N, Beta (entry c k) (pair M N)) ∧ (∃ M N, Beta (twice c k) (pair M N))

theorem pairList (h : InPairs c) : Infinite (classifier c) := by
  apply infinite
  intro k
  obtain ⟨⟨_,_,l⟩,⟨_,_,r⟩⟩ := h k
  exact ⟨fun f => notPair c _ _ _ (f.trans l),fun f => notPair c _ _ _ (f.trans r)⟩

/-- The two forward expansions in Proposition 2.4 at the starting index. -/
theorem listedJoin (c : Data) :
    ∃ P, Red (Shorten.out (body c) (entry c 0)) P ∧
      Red (Shorten.out (body c) (twice c 0)) P := by
  rw [outBody,outBody]
  have g := ((left (reachG c) (w c.t)).trans (.step (finalG c 0) .refl)).red
  have f := (left (reachRow c 0 (twice c 0)) (gAt c 0)).red
  refine ⟨_,.lam (.app .refl g),.lam (f.trans ?_)⟩
  exact .step (fire (fill c 0 _ _)).par .refl

def clash : Data := ⟨ident,ident,const (witness 1),ident⟩

/-- Removing the exclusion for general inputs gives a false lemma. -/
theorem listedFailure :
    ∃ M N P, Listed clash M ∧ Listed clash N ∧
      Red (Shorten.out (body clash) M) P ∧ Red (Shorten.out (body clash) N) P ∧
      ¬ Beta M N := by
  obtain ⟨P,l,r⟩ := listedJoin clash
  refine ⟨_,_,_,⟨0,.inl .refl⟩,⟨0,.inr .refl⟩,l,r,?_⟩
  intro h
  have u : Beta (entry clash 0) (witness 0) := Beta.root
  have v : Beta (twice clash 0) (witness 1) :=
    Beta.root.trans (constApply (witness 1) ident)
  exact Nat.zero_ne_one (witnessDistinct 0 1 (u.symm.trans (h.trans v)))

end FrontierResearch.Payload
