import FrontierResearch.AllPoints

/-! Follow one occurrence of the argument. At an application we need
    stability of the operator even when the address goes to the right. -/
namespace FrontierResearch.Address
open T Factor BohmView BohmSeed Recurrence Generator
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n x y : T A} {X Y Z F : Closed}

inductive Turn where
  | body
  | left
  | right

abbrev Route := List Turn
variable {p : Route} {i j : Nat}

/-- No reduct of this operator is an abstraction. -/
def Inert (m : T A) : Prop := ∀ b, ¬ Red m (lam b)

theorem inertStep (h : Inert m) (a : Par m n) : Inert n :=
  fun b r => h b (.step a r)

/-- At the designated position sits a shifted copy of x. -/
inductive At : {A : Type} → Route → T A → T A → Prop where
  | here {A : Type} {x : T A} : At [] x x
  | body {A : Type} {p : Route} {m : T (Option A)} {x : T A} :
      At p m (ren some x) → At (.body :: p) (lam m) x
  | left {A : Type} {p : Route} {m n x : T A} :
      Inert m → At p m x → At (.left :: p) (m ·ₗ n) x
  | right {A : Type} {p : Route} {m n x : T A} :
      Inert m → At p n x → At (.right :: p) (m ·ₗ n) x

theorem atUnique (a : At p m x) (b : At p m y) : x = y := by
  induction a with
  | here => cases b; rfl
  | body _ ih =>
    cases b with | body d => exact renInj some (fun _ _ => Option.some.inj) (ih d)
  | left _ _ ih => cases b with | left _ d => exact ih d
  | right _ _ ih => cases b with | right _ d => exact ih d

/-- Substitution can destroy stability. If the address is stable on both
    sides, it identifies the substituted occupant without reducing it. -/
theorem atSub (a : At p m x) (s : A → T B) {z : T B} (b : At p (sub s m) z) :
    z = sub s x := by
  induction a generalizing B with
  | here => cases b; rfl
  | body _ ih =>
    rw [sub] at b
    cases b with
    | body d =>
      apply renInj some (fun _ _ => Option.some.inj)
      rw [← BohmSeed.shift]
      exact ih _ d
  | left _ _ ih => rw [sub] at b; cases b with | left _ d => exact ih _ d
  | right _ _ ih => rw [sub] at b; cases b with | right _ d => exact ih _ d

theorem atStep (a : At p m x) (h : Par m n) : ∃ y, Par x y ∧ At p n y := by
  induction a with
  | here => exact ⟨_,h,.here⟩
  | body _ ih =>
    cases h with
    | lam d =>
      obtain ⟨_,v,k⟩ := ih d
      obtain ⟨_,w,rfl⟩ := unrenameStep _ v
      exact ⟨_,w,.body k⟩
  | left z _ ih =>
    cases h with
    | app d _ =>
      obtain ⟨_,v,k⟩ := ih d
      exact ⟨_,v,.left (inertStep z d) k⟩
    | root => exact (z _ .refl).elim
  | right z _ ih =>
    cases h with
    | app d r =>
      obtain ⟨_,v,k⟩ := ih r
      exact ⟨_,v,.right (inertStep z d) k⟩
    | root => exact (z _ .refl).elim

theorem atRed (a : At p m x) (h : Red m n) : ∃ y, Red x y ∧ At p n y := by
  induction h generalizing x with
  | refl => exact ⟨_,.refl,a⟩
  | step r _ ih =>
    obtain ⟨_,b,c⟩ := atStep a r
    obtain ⟨_,d,e⟩ := ih c
    exact ⟨_,.step b d,e⟩

abbrev Body := T (Option Empty)
variable {b : Body}

def insert (b : Body) (x : T A) : T A := sub (fun _ => x) b

def Protected (p : Route) (b : Body) : Prop :=
  ∀ {A : Type} (x : T A), At p (insert b x) x

theorem insertSub (b : Body) (s : A → T B) (x : T A) :
    sub s (insert b x) = insert b (sub s x) := subSub _ _ _

theorem applyBody (b : Body) (X : Closed) : Beta (lam b ·ₗ X) (insert b X) := by
  have h : plug X = fun _ => X := by
    funext t
    cases t with
    | none => rfl
    | some x => nomatch x
  apply Beta.trans Beta.root
  rw [h]
  exact .refl

/-! The second binder delays the loss of the outside normal tag until
    the first complete layer has appeared. -/
def call (i : Nat) : Body := var none ·ₗ var none ·ₗ tag i

def arm (b : Body) (i : Nat) : Closed := lam (const (insert b (call i)))

def start (b : Body) (i : Nat) := arm b i ·ₗ arm b i ·ₗ tag i

theorem callSub (i : Nat) (X : Closed) :
    sub (plug X) (call i) = X ·ₗ X ·ₗ tag i := by
  rw [call,sub,sub,tagSub]; rfl

theorem startFixed (b : Body) (i : Nat) : Fixed (lam b) (start b i) := by
  refine (applyBody _ _).trans (Beta.symm ?_)
  unfold start arm
  apply Beta.trans (.app Beta.root .refl)
  rw [const,sub,BohmSeed.shift,insertSub,callSub]
  exact constApply _ _

theorem lamRed {l : T (Option A)} (h : Red (lam l) m) :
    ∃ d, Red l d ∧ m = lam d := by
  generalize e : lam l = t at h
  induction h generalizing l with
  | refl => exact ⟨_,.refl,e.symm⟩
  | step r _ ih =>
    rw [← e] at r
    cases r with
    | lam a =>
      obtain ⟨_,u,rfl⟩ := ih rfl
      exact ⟨_,.step a u,rfl⟩

theorem armRed (h : Red (arm b i) X) :
    ∃ d, Red (insert b (call i)) d ∧ X = lam (const d) := by
  obtain ⟨_,u,rfl⟩ := lamRed h
  obtain ⟨_,v,rfl⟩ := lamRed u
  obtain ⟨_,w,rfl⟩ := unrename _ v
  exact ⟨_,w,rfl⟩

/-- In an open arm the self-application headed by u cannot take a step.
    After filling u we know the address is still stable by separately
    following the substituted reduction. The two addresses agree. -/
theorem enter (g : Protected p b) {d : Body} (h : Red (insert b (call i)) d)
    (Y : Closed) : At p (sub (plug Y) d) (Y ·ₗ Y ·ₗ tag i) := by
  obtain ⟨_,r,a⟩ := atRed (g _) h
  have rigid : Rigid (call i) := normalRigid (by
    simp only [call,normal,tagNormal]; rfl)
  rw [rigid.eq r] at a
  have v := h.map (f := sub (plug Y)) (fun t => t.subst (fun _ => .refl _))
  rw [insertSub] at v
  obtain ⟨_,_,c⟩ := atRed (g _) v
  rw [atSub a _ c,callSub] at c
  exact c

/-- All reducts are described by finitely many layers ending in a call
    that still carries the outside tag. The unused binder may be reduced
    under arbitrarily many times before it is applied. -/
inductive State (p : Route) (b : Body) (i : Nat) : Closed → Prop where
  | pair {X Y : Closed} : Red (arm b i) X → Red (arm b i) Y →
      State p b i (X ·ₗ Y ·ₗ tag i)
  | wait {X : Closed} : State p b i X → State p b i (const X ·ₗ tag i)
  | layer {X Y : Closed} : At p X Y → State p b i Y → State p b i X

theorem stateStep (g : Protected p b) (h : State p b i X) (s : Par X Y) : State p b i Y := by
  have tagEq : Rigid (tag i : Closed) := normalRigid (tagNormal i)
  induction h generalizing Y with
  | pair l r =>
    obtain ⟨_,u,rfl⟩ := armRed l
    cases s with
    | app d v =>
      rw [tagEq v]
      cases d with
      | app m n => exact .pair (l.trans (.step m .refl)) (r.trans (.step n .refl))
      | root m n =>
        cases m with
        | lam a =>
          obtain ⟨_,w,rfl⟩ := unrenameStep _ a
          rw [sub,BohmSeed.shift]
          have rr := r.trans (.step n .refl)
          exact .wait (.layer (enter g (u.trans (.step w .refl)) _) (.pair rr rr))
  | wait _ ih =>
    cases s with
    | app l r =>
      cases l with
      | lam a =>
        obtain ⟨_,w,rfl⟩ := unrenameStep _ a
        rw [tagEq r]
        exact .wait (ih w)
    | root d _ =>
      obtain ⟨_,w,rfl⟩ := unrenameStep _ d
      rw [cancel]
      exact ih w
  | layer d _ ih =>
    obtain ⟨_,w,k⟩ := atStep d s
    exact .layer k (ih w)

theorem stateRed (g : Protected p b) (h : State p b i X) (r : Red X Y) :
    State p b i Y := by
  induction r with
  | refl => exact h
  | step t _ ih => exact ih (stateStep g h t)

theorem cannotLayer (ne : p ≠ []) (h : At p (X ·ₗ Y) Z) : Inert X := by
  cases h with
  | here => contradiction
  | left d _ => exact d
  | right d _ => exact d

theorem pairActive (l : Red (arm b i) X) (Y : Closed) : ¬ Inert (X ·ₗ Y) := by
  obtain ⟨d,_,rfl⟩ := armRed l
  have r : Red (lam (const d) ·ₗ Y) (const (sub (plug Y) d)) := by
    apply Red.trans fire
    rw [const,sub,BohmSeed.shift]
    exact .refl
  exact fun a => a _ r

theorem readTag (ne : p ≠ []) (h : State p b i X) (eq : X = Y ·ₗ Z)
    (active : ¬ Inert Y) : Z = tag i := by
  cases h with
  | pair => exact (T.app.inj eq).2.symm
  | wait => exact (T.app.inj eq).2.symm
  | layer w _ =>
    rw [eq] at w
    exact (active (cannotLayer ne w)).elim

/-- Until the address ends at a pending call, the two derivations must
    follow the same subterm. The position of the tag is then forced. -/
theorem stateUnique (ne : p ≠ []) (h : State p b i X) (d : State p b j X) : i = j := by
  induction h with
  | pair l _ => exact tagInj _ _ (readTag ne d rfl (pairActive l _))
  | wait _ _ => exact tagInj _ _ (readTag ne d rfl (fun a => a _ .refl))
  | layer w _ ih =>
    cases d with
    | pair l _ => exact (pairActive l _ (cannotLayer ne w)).elim
    | wait => exact (cannotLayer ne w _ .refl).elim
    | layer a z =>
      cases atUnique w a
      exact ih z

theorem startInj (ne : p ≠ []) (g : Protected p b)
    (h : Beta (start b i) (start b j)) : i = j := by
  obtain ⟨_,r,s⟩ := churchRosser.mp h
  exact stateUnique ne (stateRed g (.pair .refl .refl) r)
    (stateRed g (.pair .refl .refl) s)

theorem infinite (g : Protected p b) (h : Beta F (lam b)) : Infinite F := by
  by_cases ne : p = []
  · subst p
    refine ⟨witness,fun i => ?_,witnessDistinct⟩
    have a := g (witness i)
    have eq : insert b (witness i) = witness i := by
      generalize insert b (witness i) = u at a ⊢
      cases a; rfl
    apply (Beta.app h .refl).trans
    apply (applyBody _ _).trans
    rw [eq]
    exact .refl
  · exact ⟨start b,fun i => (Beta.app h .refl).trans (startFixed _ i),
      fun _ _ => startInj ne g⟩

/-- Only the values after application matter. No eta rule is used. -/
theorem applied (g : Protected p b) (h : ∀ X, Beta (F ·ₗ X) (insert b X)) :
    Infinite F := by
  obtain ⟨u,a,d⟩ := infinite g .refl
  exact ⟨u,fun i => (h _).trans ((applyBody b _).symm.trans (a i)),d⟩

theorem inertRen (h : Inert m) (f : A → B) : Inert (ren f m) := by
  intro b v
  obtain ⟨z,r,e⟩ := unrename m v
  cases z with
  | var | app => contradiction
  | lam => exact h _ r

theorem inertAppStep (h : Inert m) (r : Par (m ·ₗ x) n) :
    ∃ a b, n = a ·ₗ b ∧ Inert a := by
  cases r with
  | app d _ => exact ⟨_,_,rfl,inertStep h d⟩
  | root => exact (h _ .refl).elim

theorem inertApp (h : Inert m) (x : T A) : Inert (m ·ₗ x) := by
  have f {a b n : T A} (z : Inert a) (r : Red (a ·ₗ b) n) : ∃ c d, n = c ·ₗ d := by
    generalize eq : a ·ₗ b = t at r
    induction r generalizing a b with
    | refl => exact ⟨_,_,eq.symm⟩
    | step w _ ih =>
      rw [← eq] at w
      obtain ⟨_,_,u,v⟩ := inertAppStep z w
      exact ih v u.symm
  intro b r
  obtain ⟨_,_,e⟩ := f h r
  cases e

theorem inertVar (x : A) : Inert (var x) := by
  intro b r
  have f : Rigid (var x) := normalRigid rfl
  cases f.eq r

def etaBody (F : Closed) : Body := ren some F ·ₗ var none

theorem etaInsert (F : Closed) (x : T A) :
    insert (etaBody F) x = Bohm.closedIn F ·ₗ x := by
  rw [insert,etaBody,sub,subRen,sub,Bohm.closedIn,renAsSub]
  have e : (fun _ : Empty => x) = (fun a => var (Empty.elim a)) := by
    funext a; cases a
  rw [e]

theorem lastArgument (h : Inert F) : Protected [.right] (etaBody F) := by
  intro _ x
  rw [etaInsert]
  exact .right (inertRen h _) .here

/-- The closed case of MPSS Proposition 4.4. The proof uses the
    abstraction λx.F x after application only. -/
theorem zeroFunction (h : Inert F) : Infinite F := by
  apply applied (lastArgument h)
  intro X
  rw [etaInsert,Bohm.closedSelf]
  exact .refl

theorem omegaInert : Inert omegaTerm := by
  intro d r
  cases Bohm.omegaRigid.eq r

/-- A007. U need not normalize. Its presence does not obstruct the proof. -/
theorem hiddenExample :
    Infinite (lam (etaBody (omegaTerm ·ₗ AllPoints.U))) :=
  infinite (lastArgument (inertApp omegaInert _)) .refl

/-- The chosen occurrence under a binder survives. Other occurrences
    of x are free to interact. This body is λy.y x (x x). -/
def twiceBody : Body := lam (var none ·ₗ var (some none) ·ₗ
    (var (some none) ·ₗ var (some none)))

theorem twiceProtected : Protected [.body,.left,.right] twiceBody := by
  intro _ x
  exact .body (.left (inertApp (inertVar _) _) (.right (inertVar _) .here))

theorem twiceInfinite : Infinite (lam twiceBody) := infinite twiceProtected .refl

/-- A syntactic right argument alone is insufficient. In λx.(λz.I) x
    the selected occurrence disappears and there is just one class. -/
theorem erasedControl :
    ¬ Protected [.right] (etaBody (const ident)) ∧ Unique (lam (etaBody (const ident))) := by
  constructor
  · intro h
    have a := h ident
    rw [etaInsert,Bohm.closedSelf] at a
    cases a with | right d _ => exact d _ .refl
  · have k (X : Closed) : Beta (lam (etaBody (const ident)) ·ₗ X) ident := by
      apply (applyBody _ _).trans
      rw [etaInsert,Bohm.closedSelf]
      exact constApply _ _
    exact ⟨ident,k _,fun _ h => h.symm.trans (k _)⟩

end FrontierResearch.Address
