import FrontierResearch.ZAddress

/-! Relay addresses. A set of closed operators relays its argument if every
    parallel step of an application with such an operator keeps an operator
    of the set in place and moves only inside the argument. Inert operators
    never fire. A relay may fire, but only to hand the same argument on.
    Example: D D with D = λy z. y y z, which reduces to λz. D D z.

    Exploration file: lives outside the repository on purpose. -/
namespace FrontierResearch.Relay
open T Factor BohmView BohmSeed Recurrence Generator Address ZAddress
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n x y : T A} {X Y Z F : Closed}
variable {p : Route} {i j : Nat} {b : Body}

/-- The relay property of a set of closed operators. -/
def Relays (Q : Closed → Prop) : Prop :=
  ∀ {A : Type} {R : Closed} {n N : T A}, Q R → Par (Bohm.closedIn R ·ₗ n) N →
    ∃ R' n', Q R' ∧ Par n n' ∧ N = Bohm.closedIn R' ·ₗ n'

def Relay (Q : Closed → Prop) {A : Type} (m : T A) : Prop :=
  ∃ R : Closed, Q R ∧ m = Bohm.closedIn R

section
variable {Q : Closed → Prop}

theorem relayRed' (hQ : Relays Q) {t N : T A} (r : Red t N) :
    ∀ {R : Closed} {n : T A}, Q R → t = Bohm.closedIn R ·ₗ n →
      ∃ R' n', Q R' ∧ Red n n' ∧ N = Bohm.closedIn R' ·ₗ n' := by
  induction r with
  | refl => intro R n h e; exact ⟨R, n, h, .refl, e⟩
  | step s _ ih =>
    intro R n h e
    subst e
    obtain ⟨R₁, n₁, h₁, s₁, rfl⟩ := hQ h s
    obtain ⟨R₂, n₂, h₂, r₂, eq⟩ := ih h₁ rfl
    exact ⟨R₂, n₂, h₂, .step s₁ r₂, eq⟩

theorem relayRed (hQ : Relays Q) {R : Closed} {n N : T A} (h : Q R)
    (r : Red (Bohm.closedIn R ·ₗ n) N) :
    ∃ R' n', Q R' ∧ Red n n' ∧ N = Bohm.closedIn R' ·ₗ n' :=
  relayRed' hQ r h rfl

theorem relayInert (hQ : Relays Q) {R : Closed} (h : Q R) (n : T A) :
    Inert (Bohm.closedIn R ·ₗ n) := by
  intro d r
  obtain ⟨_,_,_,_,e⟩ := relayRed hQ h r
  cases e

/-- Addresses through binders, through inert operators on either side,
    and to the right of relays. -/
inductive AtR (Q : Closed → Prop) : {A : Type} → Route → T A → T A → Prop where
  | here {A : Type} {x : T A} : AtR Q [] x x
  | body {A : Type} {p : Route} {m : T (Option A)} {x : T A} :
      AtR Q p m (ren some x) → AtR Q (.body :: p) (lam m) x
  | left {A : Type} {p : Route} {m n x : T A} :
      Inert m → AtR Q p m x → AtR Q (.left :: p) (m ·ₗ n) x
  | right {A : Type} {p : Route} {m n x : T A} :
      Inert m → AtR Q p n x → AtR Q (.right :: p) (m ·ₗ n) x
  | relay {A : Type} {p : Route} {m n x : T A} :
      Relay Q m → AtR Q p n x → AtR Q (.right :: p) (m ·ₗ n) x

theorem atToR (a : At p m x) : AtR Q p m x := by
  induction a with
  | here => exact .here
  | body _ ih => exact .body ih
  | left z _ ih => exact .left z ih
  | right z _ ih => exact .right z ih

theorem atUniqueR (a : AtR Q p m x) (b : AtR Q p m y) : x = y := by
  induction a with
  | here => cases b; rfl
  | body _ ih =>
    cases b with | body d => exact renInj some (fun _ _ => Option.some.inj) (ih d)
  | left _ _ ih => cases b with | left _ d => exact ih d
  | right _ _ ih =>
    cases b with
    | right _ d => exact ih d
    | relay _ d => exact ih d
  | relay _ _ ih =>
    cases b with
    | right _ d => exact ih d
    | relay _ d => exact ih d

theorem atSubR (a : AtR Q p m x) (s : A → T B) {z : T B} (b : AtR Q p (sub s m) z) :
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
  | right _ _ ih =>
    rw [sub] at b
    cases b with
    | right _ d => exact ih _ d
    | relay _ d => exact ih _ d
  | relay _ _ ih =>
    rw [sub] at b
    cases b with
    | right _ d => exact ih _ d
    | relay _ d => exact ih _ d

theorem atStepR (hQ : Relays Q) (a : AtR Q p m x) (h : Par m n) :
    ∃ y, Par x y ∧ AtR Q p n y := by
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
  | relay q _ ih =>
    obtain ⟨R,hR,rfl⟩ := q
    obtain ⟨R',n',hR',r,rfl⟩ := hQ hR h
    obtain ⟨_,v,k⟩ := ih r
    exact ⟨_,v,.relay ⟨R',hR',rfl⟩ k⟩

theorem atRedR (hQ : Relays Q) (a : AtR Q p m x) (h : Red m n) :
    ∃ y, Red x y ∧ AtR Q p n y := by
  induction h generalizing x with
  | refl => exact ⟨_,.refl,a⟩
  | step r _ ih =>
    obtain ⟨_,b,c⟩ := atStepR hQ a r
    obtain ⟨_,d,e⟩ := ih c
    exact ⟨_,.step b d,e⟩

/-- The address is stable for every filler that never reaches an abstraction. -/
def ProtectedR (Q : Closed → Prop) (p : Route) (b : Body) : Prop :=
  ∀ {A : Type} (x : T A), Inert x → AtR Q p (insert b x) x

theorem ofProtectedI (g : ProtectedI p b) : ProtectedR Q p b := fun x hx => atToR (g x hx)

theorem enterR (hQ : Relays Q) (g : ProtectedR Q p b) (hz : ZBody b) {d : Body}
    (h : Red (insert b (call i)) d) {Y : Closed} (hY : Red (arm b i) Y) :
    AtR Q p (sub (plug Y) d) (Y ·ₗ Y ·ₗ tag i) := by
  obtain ⟨_,r,a⟩ := atRedR hQ (g _ (callInert i)) h
  have rigid : Rigid (call i) := normalRigid (by
    simp only [call,normal,tagNormal]; rfl)
  rw [rigid.eq r] at a
  have v := h.map (f := sub (plug Y)) (fun t => t.subst (fun _ => .refl _))
  rw [insertSub] at v
  have yi : Inert (sub (plug Y) (call i)) := by
    rw [callSub]; exact pairInert hz hY hY
  obtain ⟨_,_,c⟩ := atRedR hQ (g _ yi) v
  rw [atSubR a _ c,callSub] at c
  exact c

inductive StateR (Q : Closed → Prop) (p : Route) (b : Body) (i : Nat) : Closed → Prop where
  | pair {X Y : Closed} : Red (arm b i) X → Red (arm b i) Y →
      StateR Q p b i (X ·ₗ Y ·ₗ tag i)
  | wait {X : Closed} : StateR Q p b i X → StateR Q p b i (const X ·ₗ tag i)
  | layer {X Y : Closed} : AtR Q p X Y → StateR Q p b i Y → StateR Q p b i X

theorem stateStepR (hQ : Relays Q) (g : ProtectedR Q p b) (hz : ZBody b)
    (h : StateR Q p b i X) (s : Par X Y) : StateR Q p b i Y := by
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
          exact .wait (.layer (enterR hQ g hz (u.trans (.step w .refl)) rr) (.pair rr rr))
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
    obtain ⟨_,w,k⟩ := atStepR hQ d s
    exact .layer k (ih w)

theorem stateRedR (hQ : Relays Q) (g : ProtectedR Q p b) (hz : ZBody b)
    (h : StateR Q p b i X) (r : Red X Y) : StateR Q p b i Y := by
  induction r with
  | refl => exact h
  | step t _ ih => exact ih (stateStepR hQ g hz h t)

theorem cannotLayerR (ne : p ≠ []) (h : AtR Q p (X ·ₗ Y) Z) : Inert X ∨ Relay Q X := by
  cases h with
  | here => contradiction
  | left d _ => exact .inl d
  | right d _ => exact .inl d
  | relay d _ => exact .inr d

/-- An operator that erases its argument cannot be a relay. -/
theorem notRelay (hQ : Relays Q) {m e : Closed} (h : Relay Q m)
    (r : ∀ W : Closed, Red (m ·ₗ W) e) : False := by
  obtain ⟨R,hR,rfl⟩ := h
  obtain ⟨_,a,_,ra,ea⟩ := relayRed hQ hR (r (tag 0))
  obtain ⟨_,c,_,rc,ec⟩ := relayRed hQ hR (r (tag 1))
  have e := (T.app.inj (ea.symm.trans ec)).2
  have t0 : Rigid (tag 0 : Closed) := normalRigid (tagNormal 0)
  have t1 : Rigid (tag 1 : Closed) := normalRigid (tagNormal 1)
  rw [t0.eq ra, t1.eq rc] at e
  exact absurd (tagInj _ _ e) (by decide)

theorem pairNotRelay (hQ : Relays Q) (l : Red (arm b i) X) (Y : Closed) :
    ¬ Relay Q (X ·ₗ Y) := by
  obtain ⟨d,_,rfl⟩ := armRed l
  intro h
  apply notRelay hQ h (e := sub (plug Y) d)
  intro W
  have r : Red (lam (const d) ·ₗ Y) (const (sub (plug Y) d)) := by
    apply Red.trans fire
    rw [const,sub,BohmSeed.shift]
    exact .refl
  apply Red.trans (Red.app r .refl)
  apply Red.trans fire
  rw [cancel]
  exact .refl

theorem constNotRelay (hQ : Relays Q) (X : Closed) : ¬ Relay Q (const X) := by
  intro h
  apply notRelay hQ h (e := X)
  intro W
  apply Red.trans fire
  rw [cancel]
  exact .refl

theorem readTagR (ne : p ≠ []) (h : StateR Q p b i X) (eq : X = Y ·ₗ Z)
    (active : ¬ Inert Y) (passive : ¬ Relay Q Y) : Z = tag i := by
  cases h with
  | pair => exact (T.app.inj eq).2.symm
  | wait => exact (T.app.inj eq).2.symm
  | layer w _ =>
    rw [eq] at w
    rcases cannotLayerR ne w with a | a
    · exact (active a).elim
    · exact (passive a).elim

theorem stateUniqueR (hQ : Relays Q) (ne : p ≠ []) (h : StateR Q p b i X)
    (d : StateR Q p b j X) : i = j := by
  induction h with
  | pair l _ =>
    exact tagInj _ _ (readTagR ne d rfl (pairActive l _) (pairNotRelay hQ l _))
  | wait _ _ =>
    exact tagInj _ _ (readTagR ne d rfl (fun a => a _ .refl) (constNotRelay hQ _))
  | layer w _ ih =>
    cases d with
    | pair l _ =>
      rcases cannotLayerR ne w with a | a
      · exact (pairActive l _ a).elim
      · exact (pairNotRelay hQ l _ a).elim
    | wait =>
      rcases cannotLayerR ne w with a | a
      · exact (a _ .refl).elim
      · exact (constNotRelay hQ _ a).elim
    | layer a z =>
      cases atUniqueR w a
      exact ih z

theorem routeNonemptyR (g : ProtectedR Q p b) (hz : ZBody b) : p ≠ [] := by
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

theorem startInjR (hQ : Relays Q) (g : ProtectedR Q p b) (hz : ZBody b)
    (h : Beta (start b i) (start b j)) : i = j := by
  obtain ⟨_,r,s⟩ := churchRosser.mp h
  exact stateUniqueR hQ (routeNonemptyR g hz) (stateRedR hQ g hz (.pair .refl .refl) r)
    (stateRedR hQ g hz (.pair .refl .refl) s)

/-- Main theorem. Z-valued body with an address through binders, inert
    operators and relays. -/
theorem infiniteR (hQ : Relays Q) (g : ProtectedR Q p b) (hz : ZBody b)
    (h : Beta F (lam b)) : Infinite F :=
  ⟨start b, fun i => (Beta.app h .refl).trans (startFixed _ i),
    fun _ _ => startInjR hQ g hz⟩

end

/-- With no relays the theorem is the inert-filler extension of C009. -/
theorem noRelays : Relays (fun _ => False) := fun h _ => h.elim

example (g : ProtectedI p b) (hz : ZBody b) (h : Beta F (lam b)) : Infinite F :=
  infiniteR noRelays (ofProtectedI g) hz h

/-! The relay family of D D. -/

def dBody : Body := lam (var (some none) ·ₗ var (some none) ·ₗ var none)
/-- D = λy z. y y z. -/
def dTerm : Closed := lam dBody
def loopTerm : Closed := dTerm ·ₗ dTerm
/-- λz. R z for closed R. -/
def etaExp (R : Closed) : Closed := lam (Bohm.closedIn R ·ₗ var none)

inductive Loop : Closed → Prop where
  | base : Loop loopTerm
  | expand {R : Closed} : Loop R → Loop (etaExp R)

theorem renEmpty {A : Type} (f g : Empty → A) (m : Closed) : ren f m = ren g m := by
  rw [show f = g from funext (fun e => e.elim)]

theorem closedEta (R : Closed) :
    (Bohm.closedIn (etaExp R) : T A) = lam (Bohm.closedIn R ·ₗ var none) := by
  show lam (ren (Option.map Empty.elim) (ren Empty.elim R) ·ₗ var none) =
    lam (ren Empty.elim R ·ₗ var none)
  rw [renRen, renEmpty (fun x => Option.map Empty.elim (Empty.elim x)) Empty.elim R]

theorem closedRed {M N : Closed} (r : Red M N) :
    Red (Bohm.closedIn M : T A) (Bohm.closedIn N) := by
  unfold Bohm.closedIn
  rw [renAsSub, renAsSub]
  exact r.map (fun t => t.subst (fun _ => .refl _))

theorem loopFire : sub (plug dTerm) dBody = etaExp loopTerm := by
  show lam (ren some dTerm ·ₗ ren some dTerm ·ₗ var none) =
    lam (Bohm.closedIn loopTerm ·ₗ var none)
  rw [renEmpty some Empty.elim dTerm]
  rfl

theorem dRigid : Rigid dTerm := normalRigid rfl
theorem dBodyRigid : Rigid dBody := normalRigid rfl

theorem closureBase {R' : Closed} (s : Par loopTerm R') : Loop R' := by
  change Par (lam dBody ·ₗ lam dBody) R' at s
  cases s with
  | app l r =>
    rw [dRigid l, dRigid r]
    exact .base
  | root l r =>
    rw [dBodyRigid l, dRigid r, loopFire]
    exact .expand .base

theorem loopStep {R : Closed} (h : Loop R) :
    (∀ {R' : Closed}, Par R R' → Loop R') ∧
    (∀ {A : Type} {n N : T A}, Par (Bohm.closedIn R ·ₗ n) N →
      ∃ R' n', Loop R' ∧ Par n n' ∧ N = Bohm.closedIn R' ·ₗ n') := by
  induction h with
  | base =>
    refine ⟨fun s => closureBase s, ?_⟩
    intro A n N s
    change Par ((Bohm.closedIn dTerm ·ₗ Bohm.closedIn dTerm) ·ₗ n) N at s
    cases s with
    | app l r =>
      obtain ⟨R', l', rfl⟩ := unrenameStep loopTerm (r := Empty.elim) l
      exact ⟨R', _, closureBase l', r, rfl⟩
  | @expand R₀ _ ih =>
    have closure : ∀ {R' : Closed}, Par (etaExp R₀) R' → Loop R' := by
      intro R' s
      unfold etaExp at s
      cases s with
      | lam d =>
        obtain ⟨R₀', v, h₀', pv, rfl⟩ := ih.2 d
        cases pv
        exact .expand h₀'
    refine ⟨closure, ?_⟩
    intro A n N s
    rw [closedEta] at s
    cases s with
    | app l r =>
      rw [← closedEta R₀] at l
      obtain ⟨R', l', rfl⟩ := unrenameStep (etaExp R₀) (r := Empty.elim) l
      exact ⟨R', _, closure l', r, rfl⟩
    | root l r =>
      obtain ⟨R₀', v, h₀', pv, rfl⟩ := ih.2 l
      cases pv
      refine ⟨R₀', _, h₀', r, ?_⟩
      rw [sub, Bohm.closedSub]
      rfl

theorem loopRelays : Relays Loop := fun h s => (loopStep h).2 s

/-- No member of the family is inert: each reaches an abstraction. -/
theorem loopActive {R : Closed} (h : Loop R) : ¬ Inert (Bohm.closedIn R : T A) := by
  cases h with
  | base =>
    intro z
    have r : Red loopTerm (etaExp loopTerm) := by
      apply Red.trans fire
      rw [loopFire]
      exact .refl
    have r' := closedRed (A := A) r
    rw [closedEta] at r'
    exact z _ r'
  | expand _ =>
    intro z
    rw [closedEta] at z
    exact z _ .refl

/-! Example: F = λx. D D (x K). Its body is mute, so the argument does not
    occur in the Berarducci tree of the body. -/

def relayBody : Body := Bohm.closedIn loopTerm ·ₗ (var none ·ₗ Bohm.closedIn kTerm)

theorem relayInsert (x : T A) :
    insert relayBody x = Bohm.closedIn loopTerm ·ₗ (x ·ₗ Bohm.closedIn kTerm) := by
  simp only [Address.insert, relayBody, sub, Bohm.closedSub]

theorem relayZ : ZBody relayBody := by
  intro X
  rw [relayInsert]
  exact relayInert loopRelays .base _

theorem relayProtected : ProtectedR Loop [.right, .left] relayBody := by
  intro _ x hx
  rw [relayInsert]
  exact .relay ⟨loopTerm, .base, rfl⟩ (.left hx .here)

theorem relayInfinite : Infinite (lam relayBody) :=
  infiniteR loopRelays relayProtected relayZ .refl

/-! This function lies outside C009 and outside the inert-filler extension. -/

theorem relayNotInjective :
    Beta (lam relayBody ·ₗ leftInput) (lam relayBody ·ₗ rightInput) := by
  have hl := applyBody relayBody leftInput
  have hr := applyBody relayBody rightInput
  rw [relayInsert, Bohm.closedSelf, Bohm.closedSelf] at hl hr
  refine hl.trans (Beta.trans ?_ hr.symm)
  exact Beta.app .refl (leftK.sound.trans rightK.sound.symm)

theorem relayOutsideC009 (b : Body) (p : Route)
    (h : ∀ X, Beta (lam relayBody ·ₗ X) (insert b X)) : ¬ Protected p b := fun g =>
  exampleNotInjective.2 (protectedInjective g h relayNotInjective)

theorem insertVar (b : Body) : insert b (var none : T (Option Empty)) = b := by
  unfold Address.insert
  have e : (fun _ : Option Empty => (var none : T (Option Empty))) = var := by
    funext v
    cases v with
    | none => rfl
    | some e => exact e.elim
  rw [e, subId]

theorem varRigid (v : A) : Rigid (var v) := fun h => by cases h; rfl

/-- No body convertible with this function has an address stable for inert
    fillers: every reduct keeps a non-inert relay at its root. -/
theorem relayOutsideZAddress (p : Route) (b : Body)
    (e : Beta (lam relayBody) (lam b)) : ¬ ProtectedI p b := by
  intro g
  obtain ⟨t, r1, r2⟩ := churchRosser.mp e
  obtain ⟨c, rc, rfl⟩ := lamRed r1
  obtain ⟨c', rc', ec⟩ := lamRed r2
  have cc := T.lam.inj ec
  subst cc
  have a := g (A := Option Empty) (var none) (inertVar _)
  rw [insertVar] at a
  obtain ⟨y, ry, ay⟩ := atRed a rc'
  rw [Rigid.eq (varRigid (none : Option Empty)) ry] at ay
  obtain ⟨R', n', hR', _, rfl⟩ := relayRed loopRelays .base rc
  cases ay with
  | left z _ => exact loopActive hR' z
  | right z _ => exact loopActive hR' z

end FrontierResearch.Relay
