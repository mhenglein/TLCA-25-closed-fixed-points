import FrontierResearch.Address

/-! Extension of C009 (Address.lean) to bodies all of whose closed instances
    never reach an abstraction (the body has no weak head normal form).
    Then the address needs stability only for fillers that never reach an
    abstraction, so it may pass through operators headed by the argument.

    Exploration file: lives outside the repository on purpose. -/
namespace FrontierResearch.ZAddress
open T Factor BohmView BohmSeed Recurrence Generator Address
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n x y : T A} {X Y Z F : Closed}
variable {p : Route} {i j : Nat} {b : Body}

/-- Every closed instance of the body never reduces to an abstraction. -/
def ZBody (b : Body) : Prop := ∀ X : Closed, Inert (insert b X)

/-- The address is stable for every filler that never reaches an abstraction. -/
def ProtectedI (p : Route) (b : Body) : Prop :=
  ∀ {A : Type} (x : T A), Inert x → At p (insert b x) x

theorem ofProtected (g : Protected p b) : ProtectedI p b := fun x _ => g x

theorem callInert (i : Nat) : Inert (call i) :=
  inertApp (inertApp (inertVar _) _) _

/-! A coarse description of every reduct of two arms applied to the tag.
    It needs no address, which avoids a circularity below. -/
inductive Coarse (b : Body) (i : Nat) : Closed → Prop where
  | pair {X Y : Closed} : Red (arm b i) X → Red (arm b i) Y → Coarse b i (X ·ₗ Y ·ₗ tag i)
  | wait {e Z : Closed} : Red (insert b Z) e → Coarse b i (const e ·ₗ tag i)
  | body {e Z : Closed} : Red (insert b Z) e → Coarse b i e

theorem fillRed {d : Body} (h : Red (insert b (call i)) d) (Y : Closed) :
    Red (insert b (Y ·ₗ Y ·ₗ tag i)) (sub (plug Y) d) := by
  have v := h.map (f := sub (plug Y)) (fun t => t.subst (fun _ => .refl _))
  rw [insertSub, callSub] at v
  exact v

theorem coarseStep (h : Coarse b i X) (s : Par X Y) : Coarse b i Y := by
  have tagEq : Rigid (tag i : Closed) := normalRigid (tagNormal i)
  cases h with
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
          exact .wait (fillRed (u.trans (.step w .refl)) _)
  | wait hr =>
    cases s with
    | app l r =>
      cases l with
      | lam a =>
        obtain ⟨_,w,rfl⟩ := unrenameStep _ a
        rw [tagEq r]
        exact .wait (hr.trans (.step w .refl))
    | root d _ =>
      obtain ⟨_,w,rfl⟩ := unrenameStep _ d
      rw [cancel]
      exact .body (hr.trans (.step w .refl))
  | body hr => exact .body (hr.trans (.step s .refl))

theorem coarseRed (h : Coarse b i X) (r : Red X Y) : Coarse b i Y := by
  induction r with
  | refl => exact h
  | step t _ ih => exact ih (coarseStep h t)

theorem coarseNotLam (hz : ZBody b) (h : Coarse b i X) (d : T (Option Empty)) :
    X ≠ lam d := by
  cases h with
  | pair => intro e; cases e
  | wait => intro e; cases e
  | body hr => intro e; subst e; exact hz _ d hr

/-- The tag terms never reach an abstraction when the body is Z-valued. -/
theorem pairInert (hz : ZBody b) (l : Red (arm b i) X) (r : Red (arm b i) Y) :
    Inert (X ·ₗ Y ·ₗ tag i) := fun d red =>
  coarseNotLam hz (coarseRed (.pair l r) red) d rfl

theorem enterI (g : ProtectedI p b) (hz : ZBody b) {d : Body}
    (h : Red (insert b (call i)) d) {Y : Closed} (hY : Red (arm b i) Y) :
    At p (sub (plug Y) d) (Y ·ₗ Y ·ₗ tag i) := by
  obtain ⟨_,r,a⟩ := atRed (g _ (callInert i)) h
  have rigid : Rigid (call i) := normalRigid (by
    simp only [call,normal,tagNormal]; rfl)
  rw [rigid.eq r] at a
  have v := h.map (f := sub (plug Y)) (fun t => t.subst (fun _ => .refl _))
  rw [insertSub] at v
  have yi : Inert (sub (plug Y) (call i)) := by
    rw [callSub]; exact pairInert hz hY hY
  obtain ⟨_,_,c⟩ := atRed (g _ yi) v
  rw [atSub a _ c,callSub] at c
  exact c

theorem stateStepI (g : ProtectedI p b) (hz : ZBody b) (h : State p b i X) (s : Par X Y) :
    State p b i Y := by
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
          exact .wait (.layer (enterI g hz (u.trans (.step w .refl)) rr) (.pair rr rr))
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

theorem stateRedI (g : ProtectedI p b) (hz : ZBody b) (h : State p b i X) (r : Red X Y) :
    State p b i Y := by
  induction r with
  | refl => exact h
  | step t _ ih => exact ih (stateStepI g hz h t)

/-- A Z-valued body cannot be the bare argument. -/
theorem routeNonempty (g : ProtectedI p b) (hz : ZBody b) : p ≠ [] := by
  intro e
  subst e
  have a := g (A := Option Empty) (var none) (inertVar _)
  have eq : insert b (var none : T (Option Empty)) = var none := by
    generalize insert b (var none : T (Option Empty)) = u at a ⊢
    cases a; rfl
  have hb : b = var none := by
    cases b with
    | var v =>
      cases v with
      | none => rfl
      | some e => exact e.elim
    | app _ _ => simp [Address.insert, sub] at eq
    | lam _ => simp [Address.insert, sub] at eq
  subst hb
  exact hz ident (var none) .refl

theorem startInjI (g : ProtectedI p b) (hz : ZBody b)
    (h : Beta (start b i) (start b j)) : i = j := by
  obtain ⟨_,r,s⟩ := churchRosser.mp h
  exact stateUnique (routeNonempty g hz) (stateRedI g hz (.pair .refl .refl) r)
    (stateRedI g hz (.pair .refl .refl) s)

/-- Main theorem. Z-valued body with an address stable for inert fillers. -/
theorem infiniteI (g : ProtectedI p b) (hz : ZBody b) (h : Beta F (lam b)) : Infinite F :=
  ⟨start b, fun i => (Beta.app h .refl).trans (startFixed _ i),
    fun _ _ => startInjI g hz⟩

/-- Only the values after application matter. No eta rule is used. -/
theorem appliedI (g : ProtectedI p b) (hz : ZBody b)
    (h : ∀ X, Beta (F ·ₗ X) (insert b X)) : Infinite F := by
  obtain ⟨u,a,d⟩ := infiniteI g hz .refl
  exact ⟨u,fun i => (h _).trans ((applyBody b _).symm.trans (a i)),d⟩

/-! The original criterion of C009 forces injectivity on closed classes. -/
theorem protectedInjective (g : Protected p b) (h : ∀ X, Beta (F ·ₗ X) (insert b X))
    {X Y : Closed} (e : Beta (F ·ₗ X) (F ·ₗ Y)) : Beta X Y := by
  have e' : Beta (insert b X) (insert b Y) := (h X).symm.trans (e.trans (h Y))
  obtain ⟨_,r,s⟩ := churchRosser.mp e'
  obtain ⟨_,rx,ax⟩ := atRed (g X) r
  obtain ⟨_,ry,ay⟩ := atRed (g Y) s
  cases atUnique ax ay
  exact rx.sound.trans ry.sound.symm

/-! Example: F = λx. Ω (x K). Not covered by C009 with any body or route,
    since F is not injective. Covered by the extension. -/
def kTerm : Closed := lam (lam (var (some none)))

def exampleBody : Body := Bohm.closedIn omegaTerm ·ₗ (var none ·ₗ Bohm.closedIn kTerm)

theorem exampleInsert (x : T A) :
    insert exampleBody x = Bohm.closedIn omegaTerm ·ₗ (x ·ₗ Bohm.closedIn kTerm) := by
  simp only [Address.insert, exampleBody, sub, Bohm.closedSub]

theorem exampleZ : ZBody exampleBody := by
  intro X
  rw [exampleInsert]
  exact inertApp (inertRen omegaInert _) _

theorem exampleProtected : ProtectedI [.right, .left] exampleBody := by
  intro _ x hx
  rw [exampleInsert]
  exact .right (inertRen omegaInert _) (.left hx .here)

theorem exampleInfinite : Infinite (lam exampleBody) :=
  infiniteI exampleProtected exampleZ .refl

/-- λy. y I I and λy z. z. -/
def leftInput : Closed := lam (var none ·ₗ lam (var none) ·ₗ lam (var none))
def rightInput : Closed := lam (lam (var none))

theorem leftK : Red (leftInput ·ₗ kTerm) ident := by
  apply Red.trans fire
  show Red (kTerm ·ₗ lam (var none) ·ₗ lam (var none)) ident
  apply Red.trans (Red.app fire .refl)
  apply Red.trans fire
  exact .refl

theorem rightK : Red (rightInput ·ₗ kTerm) ident := by
  apply Red.trans fire
  exact .refl

theorem exampleNotInjective :
    Beta (lam exampleBody ·ₗ leftInput) (lam exampleBody ·ₗ rightInput) ∧
      ¬ Beta leftInput rightInput := by
  constructor
  · have hl := applyBody exampleBody leftInput
    have hr := applyBody exampleBody rightInput
    rw [exampleInsert, Bohm.closedSelf, Bohm.closedSelf] at hl hr
    refine hl.trans (Beta.trans ?_ hr.symm)
    exact Beta.app .refl (leftK.sound.trans rightK.sound.symm)
  · intro h
    obtain ⟨_,r,s⟩ := churchRosser.mp h
    have a : Rigid leftInput := normalRigid rfl
    have b : Rigid rightInput := normalRigid rfl
    rw [a.eq r] at s
    have := b.eq s
    simp [leftInput, rightInput] at this

/-- Hence no body and route satisfy the hypothesis of C009 for this F. -/
theorem exampleOutsideC009 (b : Body) (p : Route)
    (h : ∀ X, Beta (lam exampleBody ·ₗ X) (insert b X)) : ¬ Protected p b := by
  intro g
  exact exampleNotInjective.2 (protectedInjective g h exampleNotInjective.1)

end FrontierResearch.ZAddress
