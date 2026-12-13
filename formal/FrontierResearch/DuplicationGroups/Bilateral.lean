import FrontierResearch.DuplicationGroups.Escapes

/-! Both paths may now use edits, possibly with different rules.
    Track the selected payload by its source throughout the comparison. -/
namespace FrontierResearch.DuplicationGroups.Bilateral
open T Stages Recurrence
open Jump (Rule Many)
open Mixed (Stack Lists)
open FrontierResearch.Canonical (inner box data)
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n : T A} {l r : Rule} {i k : Nat}
variable {c : Stages.Data} {g : Closed → Prop} {X Y P : Closed} {S Z : Body}

/-- A substitution fixing the source also fixes the target. In particular,
    neither a jump nor an ordinary contraction introduces a new free name. -/
theorem fixedOne (h : Jump.One r m n i) (s : A → T A) (e : sub s m = m) : sub s n = n := by
  induction h with
  | var => exact e
  | app _ _ ih jh =>
    obtain ⟨u,v⟩ := app.inj e
    rw [sub,ih _ u,jh _ v]
  | lam _ ih => rw [sub,ih _ (lam.inj e)]
  | root _ _ ih jh =>
    obtain ⟨u,v⟩ := app.inj e
    rw [contractSub,ih _ (lam.inj u),jh _ v]
  | jump => exact Bohm.closedSub _ _

theorem fixedSub (h : Many r m n) (s : A → T A) (e : sub s m = m) : sub s n = n := by
  induction h with
  | refl => exact e
  | step a _ ih => exact ih (fixedOne a s e)

/-- Removing the enclosing binder preserves the exact size of this subterm. -/
theorem closed (h : Many r (w X) Z) : ∃ U, Z = w U ∧ Many r X U := by
  have e : w (sub (plug ident) Z) = Z := by
    rw [w,renSub]
    apply fixedSub h
    rw [←renSub,w,cancel]
  have d := Mixed.applySub h (plug ident)
  rw [w,cancel] at d
  exact ⟨_,e.symm,d⟩

theorem boxes (a : Many l (box X) P) (b : Many r (box Y) P) :
    ∃ U, Many l X U ∧ Many r Y U ∧ nodes U < nodes P := by
  obtain ⟨_,rfl,p⟩ := Mixed.binder a
  obtain ⟨_,e,q⟩ := Mixed.binder b
  cases lam.inj e
  obtain ⟨_,e,u⟩ := Mixed.variableHead p
  obtain ⟨_,f,v⟩ := Mixed.variableHead q
  cases (app.inj (e.symm.trans f)).2
  cases e
  obtain ⟨_,rfl,t⟩ := closed u
  have d := Mixed.applySub v (plug ident)
  rw [w,cancel,w,cancel] at d
  exact ⟨_,t,d,by simp only [nodes,w,nodesRen]; omega⟩

/-- A nonempty stack cannot meet a pending final tail. Even if an item
    is edited inside, its operator cannot acquire a lambda reduct. -/
theorem rightItem (rows : Mixed.Rows r c) (list : Lists c g)
    {M : Closed} {v u : Body} (a : Many l (item c (k+1) M) v)
    (s : Stack c g k S) (b : Many r S (v ·ₗ u)) :
    ∃ N T, g N ∧ Stack c g k T ∧ Many r (item c (k+1) N ·ₗ T) (v ·ₗ u) := by
  cases s with
  | cons e d => exact ⟨_,_,e,d,b⟩
  | name =>
    obtain ⟨_,p,q⟩ := Jump.factor b
    cases p with
    | refl => cases q
    | step t => cases t
  | nil =>
    rcases Mixed.tailCases rows b with ⟨_,_,_,e,f⟩ | d
    · cases (app.inj e).1
      have w : BohmView.Reads v (.abs .hole) := ⟨_,f,.abs .skip⟩
      obtain ⟨_,h,j⟩ := (Views.same (Mixed.accord a) _).mpr w
      cases j with | abs => exact (noLam h).elim
    · exact ⟨_,_,list.second _,.nil,d⟩

/-- A stage or tail comparison carrying X on the left. The right
    records the sources of all stored terms before any inside steps. -/
inductive Compared (l r : Rule) (c : Stages.Data) (g : Closed → Prop) (X : Closed) :
    Body → Prop where
  | current {k : Nat} {M N : Closed} {R S Z : Body} :
      (M = X ∨ Payload.Has c X k R) → g N → Stack c g k S →
      Many l (stage c k M R) Z → Many r (stage c k N S) Z → Compared l r c g X Z
  | stored {k : Nat} {R S Z : Body} :
      Payload.Has c X k R → Stack c g k S →
      Many l R Z → Many r S Z → Compared l r c g X Z

theorem descend (left : Mixed.Rows l c) (right : Mixed.Rows r c) (list : Lists c g)
    (h : Compared l r c g X Z) :
    (∃ N U, g N ∧ Many l X U ∧ Many r N U ∧ nodes U ≤ nodes Z) ∨
    (∃ V, nodes V < nodes Z ∧ Compared l r c g X V) := by
  cases h with
  | current x y t a b =>
    obtain ⟨_,_,v,u,f,rfl,p,d⟩ := Mixed.casesStage left a
    obtain ⟨_,_,_,_,z,e,q,j⟩ := Mixed.casesStage right b
    obtain ⟨rfl,rfl⟩ := app.inj e
    obtain ⟨w,k⟩ := Mixed.travel list z y t
    rcases Payload.onLeft f x with eq | tag
    · subst eq
      generalize eq : v = v' at q
      cases p with
      | visible s =>
        cases q with
        | visible s' =>
          cases (app.inj (app.inj eq).2).2
          obtain ⟨_,rfl,m⟩ := closed s
          have n := Mixed.applySub s' (plug ident)
          rw [Stages.w,cancel,Stages.w,cancel] at n
          exact .inl ⟨_,_,w,m,n,by simp only [nodes,Stages.w,nodesRen]; omega⟩
        | pending => cases eq
      | pending s =>
        cases q with
        | visible => cases eq
        | pending s' =>
          cases lam.inj eq
          refine .inr ⟨_,?_,.current (.inr .first) (list.first _) (.cons w .name) s s'⟩
          rw [nodesRen,nodes,nodes]; omega
    · exact .inr ⟨u,by rw [nodes]; omega,.stored tag k d j⟩
  | stored x t a b =>
    have split {k : Nat} {M : Closed} {R S : Body}
        (tag : M = X ∨ Payload.Has c X k R) (stack : Stack c g k S)
        (u : Many l (item c (k+1) M ·ₗ R) Z) (v : Many r S Z) :
        ∃ V, nodes V < nodes Z ∧ Compared l r c g X V := by
      obtain ⟨v₁,v₂,rfl,p,q⟩ := Mixed.itemSplit left u
      obtain ⟨_,_,n,t,d⟩ := rightItem right list p stack v
      obtain ⟨_,_,e,j,b⟩ := Mixed.itemSplit right d
      obtain ⟨rfl,rfl⟩ := app.inj e
      rcases tag with rfl | later
      · exact ⟨v₁,by rw [nodes]; omega,.current (.inl rfl) n .nil p j⟩
      · exact ⟨v₂,by rw [nodes]; omega,.stored later t q b⟩
    cases x with
    | first => exact .inr (split (.inl rfl) t a b)
    | later z => exact .inr (split (.inr z) t a b)

theorem find (left : Mixed.Rows l c) (right : Mixed.Rows r c) (list : Lists c g)
    {Z : Body} (h : Compared l r c g X Z) :
    ∃ N U, g N ∧ Many l X U ∧ Many r N U ∧ nodes U ≤ nodes Z := by
  rcases descend left right list h with d | ⟨_,lt,u⟩
  · exact d
  obtain ⟨_,_,w,m,n,e⟩ := find left right list u
  exact ⟨_,_,w,m,n,Nat.le_trans e (Nat.le_of_lt lt)⟩
termination_by nodes Z

theorem shorten (left : Mixed.Rows l c) (right : Mixed.Rows r c) (list : Lists c g)
    (h : g Y) (a : Many l (inner c X) P) (b : Many r (inner c Y) P) :
    ∃ N U, g N ∧ Many l X U ∧ Many r N U ∧ nodes U < nodes P := by
  rw [inner,outBody] at a b
  obtain ⟨_,rfl,p⟩ := Mixed.binder a
  obtain ⟨_,e,q⟩ := Mixed.binder b
  cases lam.inj e
  obtain ⟨_,_,w,m,n,lt⟩ := find left right list (X := X)
    (.current (.inl rfl) h .nil p q)
  exact ⟨_,_,w,m,n,by rw [nodes]; omega⟩

/-- An escape with any closed tag cannot meet a productive or listed
    source, even with independent edit rules on both paths. -/
theorem disjoint (m : Choices.Menu) (a : Rows.Triple l) (b : Rows.Triple r)
    (t : Closed) {Y P : Closed} (g : Membership.Good (data m) Y)
    (p : Many l (Escapes.point (data m) t) P) (q : Many r Y P) : False := by
  obtain ⟨_,rfl,_⟩ := Mixed.binder p
  obtain ⟨_,v,u⟩ := Membership.exposes b m g q
  obtain ⟨_,j,k,w⟩ := boxes (X := Escapes.run (data m) t) p u
  rcases Escapes.states a j with ⟨_,_,e,_⟩ | d
  · obtain ⟨_,f,_⟩ := Mixed.binder k
    cases e.symm.trans f
  · obtain ⟨_,_,h,i,s,lt⟩ := shorten (Rows.actual a m) (Rows.actual b m)
      (Membership.lists _) v d k
    exact disjoint m a b t h i s
termination_by nodes P
decreasing_by subst_vars; exact Nat.lt_trans lt w

end FrontierResearch.DuplicationGroups.Bilateral
