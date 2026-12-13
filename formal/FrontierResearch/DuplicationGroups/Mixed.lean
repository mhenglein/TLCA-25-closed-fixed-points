import FrontierResearch.DuplicationGroups.Jump

/-! A comparison on the actual stage endpoint. Only the side opposite
    the selected occurrence can edit. The input on that side is a source,
    not an assertion that its edited descendants still satisfy a law. -/
namespace FrontierResearch.DuplicationGroups.Mixed
open T Stages Recurrence Jump
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n p q : T A} {r : Rule} {c : Stages.Data} {k : Nat}
variable {X M N : Closed} {R S V Z U : Body} {good : Closed → Prop}

theorem applySub (h : Many r m n) (s : A → T B) : Many r (sub s m) (sub s n) := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step (Jump.subst a (w := fun _ => 0) (fun x => zero _ (s x))) ih

theorem rename (h : Many r m n) (f : A → B) : Many r (ren f m) (ren f n) := by
  rw [BohmSeed.renAsSub, BohmSeed.renAsSub]
  exact applySub h _

theorem binder {b : T (Option A)} (h : Many r (lam b) n) :
    ∃ u, n = lam u ∧ Many r b u := by
  obtain ⟨_,w,g⟩ := factor h
  cases w with
  | step a => cases a
  | refl => cases g with | lam l => exact ⟨_,rfl,l⟩

theorem variableHead {x : A} (h : Many r (var x ·ₗ m) n) :
    ∃ u, n = var x ·ₗ u ∧ Many r m u := by
  obtain ⟨_,w,g⟩ := factor h
  cases w with
  | step a => cases a with | left l => cases l
  | refl => cases g with | app l k => cases l; exact ⟨_,rfl,k⟩

theorem accord (h : Many r m n) : Views.Agree m n := by
  induction h with
  | refl => exact .beta .refl
  | step a _ ih => exact (agrees a).trans ih

theorem front {b : T (Option A)} (h : Red m (lam b)) (d : Many r m n) :
    ∃ u, Red n (lam u) := by
  have v : BohmView.Reads m (.abs .hole) := ⟨_,h,.abs .skip⟩
  obtain ⟨_,l,a⟩ := (Views.same (accord d) _).mp v
  cases a with | abs => exact ⟨_,l⟩

theorem below (d : Below r m n) : Many r m n := by
  have ap : ∀ {a b c d : T A}, Many r a b → Many r c d → Many r (a ·ₗ c) (b ·ₗ d) := by
    intro a b c d l h
    apply Jump.trans (n := b ·ₗ c)
    · clear h d
      induction l with
      | refl => exact .refl
      | step t _ ih => exact .step (.app t (zero _ _)) ih
    · induction h with
      | refl => exact .refl
      | step t _ ih => exact .step (.app (zero _ _) t) ih
  induction d with
  | var => exact .refl
  | lam l =>
    induction l with
    | refl => exact .refl
    | step a _ ih => exact .step (.lam a) ih
  | app _ t ih => exact ap ih t

/-- Only the head paths for the two displayed source forms.
    Edits in the arguments and under pending binders remain unrestricted. -/
structure Rows (r : Rule) (c : Stages.Data) : Prop where
  stageHead : ∀ {k M R Z}, Path r (stage c k M R) Z → WeakHead.Path (stage c k M R) Z
  tailHead : ∀ {k Z}, Path r (gAt c k) Z → WeakHead.Path (gAt c k) Z

inductive Look (r : Rule) (c : Stages.Data) (k : Nat) (M : Closed) : Body → Prop where
  | visible {v n : Body} : Many r (w M) n → Look r c k M (v ·ₗ (a ·ₗ n))
  | pending {b : T (Option (Option Empty))} :
      Many r (stage c k (entry c k) (item c (k+1) M ·ₗ a)) (ren closeName b) →
      Look r c k M (lam b)

theorem casesStage (rows : Rows r c) (h : Many r (stage c k M R) Z) :
    ∃ N U v t, Travel c k M R N U ∧ Z = v ·ₗ t ∧ Look r c k N v ∧ Many r U t := by
  obtain ⟨_,p,d⟩ := factor h
  obtain ⟨_,f⟩ := count (rows.stageHead p)
  obtain ⟨_,_,t,u⟩ := stopped f
  rcases u with ⟨v,rfl⟩ | rfl
  · cases d with
    | app l g =>
      cases l with
      | app _ s =>
        obtain ⟨_,rfl,k⟩ := variableHead s
        exact ⟨_,_,_,_,t,rfl,.visible k,g⟩
  · cases d with
    | app l g =>
      cases l with
      | lam z =>
        refine ⟨_,_,_,_,t,rfl,.pending ?_,g⟩
        rw [←openRow]
        exact rename z closeName

theorem itemSplit (rows : Rows r c) (h : Many r (item c (k+1) M ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Many r (item c (k+1) M) v ∧ Many r R t := by
  generalize eq : item c (k+1) M = u at h
  have inert : ∀ {b}, ¬ Many r u (lam b) := by
    rw [←eq]
    intro b w
    obtain ⟨_,_,_,_,_,g,_⟩ := casesStage rows w
    cases g
  clear eq
  generalize e : u ·ₗ R = x at h
  induction h generalizing u R with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | step g _ ih =>
    cases e
    cases g with
    | root => exact (inert .refl).elim
    | jump => exact (inert .refl).elim
    | app l s =>
      obtain ⟨_,_,w,j,i⟩ := ih _ (fun t => inert (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step s i⟩

theorem tailCases (rows : Rows r c) (h : Many r (gAt c k) Z) :
    (∃ v u b, Z = v ·ₗ u ∧ Red v (lam b)) ∨
    Many r (item c (k+1) (twice c k) ·ₗ gAt c k) Z := by
  obtain ⟨_,p,d⟩ := factor h
  obtain ⟨_,t⟩ := count (rows.tailHead p)
  rcases cut (reachG c) t with ⟨_,rfl,_,l⟩ | ⟨_,_,z⟩
  · cases d with
    | app j _ =>
      obtain ⟨_,v⟩ := front l.red (below j)
      exact .inl ⟨_,_,_,rfl,v⟩
  · right
    have e := (WeakHead.Head.root (x := w (Stages.index c k))).det (finalG c k)
    rw [e] at z
    have path : ∀ {m n : Body} {i}, Trace i m n → Red m n := by
      intro _ _ _ tr
      induction tr with
      | refl => exact .refl
      | step l _ ih => exact .step l.par ih
    exact Jump.trans (beta _ (path z)) (below d)

inductive Stack (c : Stages.Data) (good : Closed → Prop) (k : Nat) : Body → Prop where
  | nil : Stack c good k (gAt c k)
  | name : Stack c good k a
  | cons {M : Closed} {R : Body} :
      good M → Stack c good k R → Stack c good k (item c (k+1) M ·ₗ R)

structure Lists (c : Stages.Data) (good : Closed → Prop) : Prop where
  first : ∀ k, good (entry c k)
  second : ∀ k, good (twice c k)

theorem travel (list : Lists c good) (t : Travel c k M R N S) (h : good M)
    (d : Stack c good k R) : good N ∧ Stack c good k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (list.first _) (.cons h d)

def Find (r : Rule) (good : Closed → Prop) (X : Closed) (Z : Body) : Prop :=
  ∃ Y P, good Y ∧ Red X P ∧ Many r Y P ∧ nodes P ≤ nodes Z

theorem grow (w : Find r good X U) (l : nodes U < nodes Z) : Find r good X Z := by
  obtain ⟨_,_,a,b,d,h⟩ := w
  exact ⟨_,_,a,b,d,Nat.le_trans h (Nat.le_of_lt l)⟩

def StagesAgree (r : Rule) (c : Stages.Data) (good : Closed → Prop) (X : Closed) (Z : Body) :=
  ∀ {k M R N S}, (M = X ∨ Payload.Has c X k R) → good N → Stack c good k S →
    Red (stage c k M R) Z → Many r (stage c k N S) Z → Find r good X Z

def TailsAgree (r : Rule) (c : Stages.Data) (good : Closed → Prop) (X : Closed) (Z : Body) :=
  ∀ {k R S}, Payload.Has c X k R → Stack c good k S → Red R Z → Many r S Z → Find r good X Z

def Smaller (r : Rule) (c : Stages.Data) (good : Closed → Prop) (X : Closed) (Z : Body) :=
  ∀ z, nodes z < nodes Z → StagesAgree r c good X z ∧ TailsAgree r c good X z

theorem readOp (list : Lists c good)
    (ih : Smaller r c good X (V ·ₗ U)) (d : good N)
    (l : Stages.View c k X V) (h : Look r c k N V) : Find r good X (V ·ₗ U) := by
  generalize e : V = v at h
  cases l with
  | @visible f m p =>
    cases h with
    | @visible g n q =>
      have a1 := (app.inj (app.inj e).2).2
      cases a1
      have v := applySub q (plug ident)
      unfold w at v
      rw [cancel,cancel] at v
      exact ⟨_,_,d,p,v,by simp only [nodes,w,nodesRen]; omega⟩
    | pending => cases e
  | @pending b p =>
    cases h with
    | visible => cases e
    | pending q =>
      cases lam.inj e
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        rw [nodesRen,nodes,nodes]; omega
      exact grow ((ih _ lt).1 (.inr .first) (list.first _) (.cons d .name) p q) lt

theorem stages (rows : Rows r c) (list : Lists c good) (ih : Smaller r c good X Z) :
    StagesAgree r c good X Z := by
  intro k M R N S h g t p s
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases p
  obtain ⟨_,_,_,_,b,e,d,a2⟩ := casesStage rows s
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨n,w⟩ := travel list b g t
  rcases Payload.onLeft f h with rfl | z
  · exact readOp list ih n l d
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 z w a1 a2) lt

theorem rightItem (rows : Rows r c) (list : Lists c good)
    (l : Red (item c (k+1) M ·ₗ R) Z) (d : Stack c good k S) (s : Many r S Z) :
    ∃ N U, good N ∧ Stack c good k U ∧ Many r (item c (k+1) N ·ₗ U) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := nonempty l
  cases d with
  | name =>
    obtain ⟨_,p,q⟩ := factor s
    cases p with
    | refl => cases q
    | step a => cases a
  | cons n t => exact ⟨_,_,n,t,s⟩
  | nil =>
    rcases tailCases rows s with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,list.second _,.nil,later⟩

theorem matchItems (rows : Rows r c) (list : Lists c good) (ih : Smaller r c good X Z)
    (a1 : M = X ∨ Payload.Has c X k R)
    (a2 : Stack c good k S) (l : Red (item c (k+1) M ·ₗ R) Z)
    (s : Many r S Z) : Find r good X Z := by
  obtain ⟨_,_,g,t,u⟩ := rightItem rows list l a2 s
  obtain ⟨v,w,rfl,p,q⟩ := nonempty l
  obtain ⟨_,_,e,f,b⟩ := itemSplit rows u
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases a1 with rfl | h
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).1 (.inl rfl) g .nil p f) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact grow ((ih _ lt).2 h t q b) lt

theorem tails (rows : Rows r c) (list : Lists c good) (ih : Smaller r c good X Z) :
    TailsAgree r c good X Z := by
  intro k R S h d l s
  cases h with
  | first => exact matchItems rows list ih (.inl rfl) d l s
  | later z => exact matchItems rows list ih (.inr z) d l s

theorem compare (rows : Rows r c) (list : Lists c good) (X : Closed) (Z : Body) :
    StagesAgree r c good X Z ∧ TailsAgree r c good X Z := by
  have ih : Smaller r c good X Z := by
    intro z lt
    exact compare rows list X z
  exact ⟨stages rows list ih,tails rows list ih⟩
termination_by nodes Z

theorem shorten {P Y : Closed} (rows : Rows r c) (list : Lists c good) (h : good Y)
    (l : Red (Shorten.out (body c) X) P) (s : Many r (Shorten.out (body c) Y) P) :
    ∃ N D, good N ∧ Red X D ∧ Many r N D ∧ nodes D < nodes P := by
  rw [outBody] at l s
  obtain ⟨u,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,e,q⟩ := binder s
  cases lam.inj e
  obtain ⟨_,_,i,j,a,n⟩ :=
    (compare rows list X u).1 (.inl rfl) h .nil p q
  exact ⟨_,_,i,j,a,by rw [nodes]; omega⟩

end FrontierResearch.DuplicationGroups.Mixed
