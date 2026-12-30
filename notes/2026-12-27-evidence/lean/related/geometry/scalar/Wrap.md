# Wrap.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Peaks.lean and Fare.lean. §33. Test the actual restart
   after a string of roots with normal children and the price of
   projecting a long finishing wait through two normal halves. -/
namespace Geometry.Wrap
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Recurrence FrontierResearch.Factor
open Geometry.Split Geometry.Budget Geometry.Peaks
open Geometry.Tags (code codeSub codeRen I)
set_option autoImplicit false
local infixl:70 " ◇ " => T.app
variable {A B C : Type} {x y z u v : T A} {Q a b X Y Z U V W : Closed}
    {m k h n i j : Nat} {s t : One}

def J (x : T A) := lam (var none ◇ ren some x)
def wrap : Nat → T A → T A
  | 0, x => x
  | j+1, x => J (wrap j x)

def E (v : T A) :=
  lam (lam (ren some (ren some v) ◇ Tags.I ◇ (var (some none) ◇ var none)))
def skip (x : T A) := const (const (const (const (const x))))
def D : T A := lam (lam (skip (E (var none))))
def P (h : Nat) (Q a : Closed) : T A :=
  lam (var none ◇ D ◇ code Q ◇ code a ◇ wrap h (var none) ◇ wrap h (var none))

theorem js (x : T A) (f : A → T B) : sub f (J x) = J (sub f x) := by
  simp only [J,sub,oldSub]; rfl

theorem ws (h : Nat) (x : T A) (f : A → T B) :
    sub f (wrap h x) = wrap h (sub f x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [wrap,js,ih,wrap]

theorem es (x : T A) (f : A → T B) : sub f (E x) = E (sub f x) := by
  simp only [E,sub,oldSub,up,Tags.I]; rfl

theorem ss (x : T A) (f : A → T B) : sub f (skip x) = skip (sub f x) := by
  simp only [skip,Tags.constSub]

theorem makeP (h : Nat) (Q a : Closed) (v : T A) :
    Head (P h Q a ◇ v) (v ◇ D ◇ code Q ◇ code a ◇ wrap h v ◇ wrap h v) := by
  have g : Head (P h Q a ◇ v) (sub (plug v) (var none ◇ D ◇ code Q ◇ code a ◇ wrap h (var none) ◇ wrap h (var none))) := .root
  have ds {A B : Type} (f : A → T B) : sub f D = D := by
    simp only [D,sub,ss,es,up]
  simp only [sub,ws,codeSub,plug,ds] at g
  exact g

theorem supply (x y : T A) : Head (J x ◇ y) (y ◇ x) := by
  have a : Head (J x ◇ y) (sub (plug y) (var none ◇ ren some x)) := .root
  rwa [sub,cancel,sub,plug] at a

theorem takeE (q a b : T A) : Red (E q ◇ a ◇ b) (q ◇ Tags.I ◇ (a ◇ b)) := by
  have h : Red (E q ◇ a) (lam (ren some q ◇ Tags.I ◇ (ren some a ◇ var none))) := by
    refine Red.trans (.step Head.root.par .refl) ?_
    simp only [sub,oldSub,up,plug,cancel,Tags.I]
    exact .refl
  apply (h.app .refl).trans
  refine Red.trans (.step Head.root.par .refl) ?_
  simp only [sub,cancel,plug,Tags.I]
  exact .refl

theorem takeAll (d q a b c e f g k : T A) :
    Red (D ◇ d ◇ q ◇ a ◇ b ◇ c ◇ e ◇ f ◇ g ◇ k) (q ◇ Tags.I ◇ (g ◇ k)) := by
  have h : Red (D ◇ d ◇ q) (skip (E q)) := by
    have l : Head (lam (skip (E (var (none : Option A)))) ◇ q)
        (sub (plug q) (skip (E (var none)))) := .root
    rw [ss,es,sub,plug] at l
    exact .step (Head.left (x := q) .root).par (.step l.par .refl)
  have cut {x z : T A} (y : T A) (e : Red z (const x)) :
      Red (z ◇ y) x := (e.app .refl).trans (.step (Tags.drop _ _).par .refl)
  have r := cut f (cut e (cut c (cut b (cut a h))))
  exact ((r.app .refl).app .refl).trans (takeE q g k)


def item (Q : Closed) (h j : Nat) : Closed := wrap j (P h Q (witness h))
def start (Q : Closed) (h j : Nat) := item Q h j ◇ item Q h j
def turn (Q : Closed) (h j : Nat) := item Q h (j+1) ◇ item Q h j
def point (Q : Closed) (h : Nat) := start Q h h
def G (Q : Closed) := Q ◇ Tags.I

theorem pair₁ : Head (start Q h (j+1)) (turn Q h j) := supply _ _
theorem pair₂ : Head (turn Q h j) (start Q h j) := supply _ _

theorem expose : Red (start Q h j) (start Q h 0) := by
  induction j with
  | zero => exact .refl
  | succ j ih => exact .step pair₁.par (.step pair₂.par ih)

theorem restart : Red (start Q h 0) (G Q ◇ point Q h) := by
  apply Red.step (makeP h Q (witness h) (P h Q (witness h) : Closed)).par
  apply Red.step (Head.left (Head.left (Head.left (Head.left
      (makeP h Q (witness h) (D : Closed)))))).par
  rw [codeSelf]
  exact takeAll _ _ _ _ _ _ _ _ _

theorem fix (Q : Closed) (h : Nat) : Fixed (G Q) (point Q h) :=
  (expose.trans restart).sound.symm

theorem sn (x : A) (n : Nat) : normal (spine x n) = true := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [spine,normal,absHead,ih]; rfl

theorem wn (x : T A) (p : normal x = true) (j : Nat) : normal (wrap j x) = true := by
  induction j with
  | zero => exact p
  | succ _ ih => simp only [wrap,J,normal,absHead,normalRen,ih]; rfl

theorem itemNF (nq : normal Q = true) : normal (item Q h j) = true := by
  apply wn
  have a : normal (code (witness h) : One) = true := normalCode (sn _ _)
  have w : normal (wrap h name) = true := wn name rfl h
  have d : normal (D : One) = true := rfl
  simp only [P,normal,absHead,normalCode nq,a,d,show var (none : Option Empty) = name by rfl,w]
  rfl

theorem itemEq (e : item Q h j = item Q k i) : h = k ∧ j = i := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero =>
      have g := (app.inj (app.inj (app.inj (lam.inj e)).1).1).2
      have c : witness h = witness k := codeInj g
      exact ⟨witnessDistinct _ _ (by rw [c]; exact .refl),rfl⟩
    | succ i =>
      cases (app.inj (lam.inj e)).1
  | succ j ih =>
    cases i with
    | zero => cases (app.inj (lam.inj e)).1
    | succ i =>
      have g : ren some (item Q h j) = ren some (item Q k i) := (app.inj (lam.inj e)).2
      have c := congrArg (sub (plug ident)) g
      rw [cancel,cancel] at c
      obtain ⟨u,v⟩ := ih c
      exact ⟨u,congrArg Nat.succ v⟩

theorem uniqueHeight (nq : normal Q = true) (e : Beta (item Q h j) (item Q k i)) :
    h = k := (itemEq (rigidBeta (normalRigid (itemNF nq)) (normalRigid (itemNF nq)) e)).1

inductive Pair (Q : Closed) (h : Nat) : Closed → Closed → Prop where
  | first {j : Nat} : j < h → Pair Q h (item Q h (j+1)) (item Q h (j+1))
  | last {j : Nat} : j < h → Pair Q h (item Q h (j+1)) (item Q h j)

theorem part (p : Pair Q h X Y) : (∃ i, X = item Q h i) ∧ (∃ j, Y = item Q h j) := by
  cases p <;> exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem safe (nq : normal Q = true) (z : ¬Can (G Q ◇ point Q h)) (p : Pair Q h X Y) :
    Fare.Target (X ◇ Y) := by
  have a : Red (X ◇ Y) (G Q ◇ point Q h) := by
    cases p with
    | first => exact expose.trans restart
    | last => exact .step pair₂.par (expose.trans restart)
  refine ⟨fun r => z (canEq a.sound r),?_⟩
  intro l r e
  cases e
  obtain ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩ := part p
  exact ⟨itemNF nq,itemNF nq⟩

#print axioms fix
#print axioms uniqueHeight
#print axioms safe

def CanPay (Q : Closed) (h : Nat) (l r : T A) :=
  ∃ (f : A → Closed) (X Y : Closed), Pair Q h X Y ∧ Beta (sub f l) X ∧ Beta (sub f r) Y

theorem CanPay.back {x' y' : T B} {f : A → T B} (d : CanPay Q h x' y')
    (p : Beta (sub f x) x') (q : Beta (sub f y) y') : CanPay Q h x y := by
  obtain ⟨g,X,Y,a,r,t⟩ := d
  refine ⟨fun i => sub g (f i),X,Y,a,?_,?_⟩
  · rw [← subSub]
    exact (sb p g).trans r
  · rw [← subSub]
    exact (sb q g).trans t

theorem CanPay.down {x' y' : T A} (d : CanPay Q h x' y')
    (p : Par x x') (q : Par y y') : CanPay Q h x y :=
  d.back (f := var) (by rw [subId];exact p.sound) (by rw [subId];exact q.sound)

theorem CanPay.pre (f : A → B) (d : CanPay Q h (ren f x) (ren f y)) : CanPay Q h x y := by
  obtain ⟨g,X,Y,a,r,t⟩ := d
  rw [subRen] at r t
  exact ⟨_,_,_,a,r,t⟩

theorem CanPay.lit (r : Pair Q h X Y) : CanPay Q h X Y :=
  ⟨var,_,_,r,by rw [subId]; exact .refl,by rw [subId]; exact .refl⟩

theorem CanPay.closed (d : CanPay Q h X Y) :
    ∃ U V, Pair Q h U V ∧ Beta X U ∧ Beta Y V := by
  obtain ⟨f,U,V,k,r,t⟩ := d
  have b : f = var := by funext i;cases i
  rw [b,subId] at r t
  exact ⟨_,_,k,r,t⟩

theorem singleHeight (nq : normal Q = true)
    (d : CanPay Q h x y) (e : CanPay Q k x y)
    (w : (∃ X, x = Tags.code X) ∨ ∃ Y, y = Tags.code Y) : h = k := by
  obtain ⟨f,_,_,p,r,s⟩ := d
  obtain ⟨g,_,_,q,u,v⟩ := e
  obtain ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩ := part p
  obtain ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩ := part q
  rcases w with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · rw [codeSub] at r u
    exact uniqueHeight nq (r.symm.trans u)
  · rw [codeSub] at s v
    exact uniqueHeight nq (s.symm.trans v)

/-- Common bound on one parallel selection, so one is always possible.
    A zero bound forbids every selected eligible root. -/
inductive Burst (Q : Closed) (h n : Nat) : {A : Type} → T A → T A → Prop where
  | var {A : Type} (i : A) : Burst Q h n (var i) (var i)
  | lam {A : Type} {a b : T (Option A)} : Burst Q h n a b → Burst Q h n (lam a) (lam b)
  | app {A : Type} {a b c d : T A} :
      Burst Q h n a c → Burst Q h n b d → Burst Q h n (a ◇ b) (c ◇ d)
  | root {A : Type} {a b : T (Option A)} {x y : T A} :
      Burst Q h n a b → Burst Q h n x y → (CanPay Q h (lam a) x → 0 < n) →
      Burst Q h n (lam a ◇ x) (sub (plug y) b)

theorem Burst.refl (x : T A) : Burst Q h n x x := by
  induction x with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l

theorem Burst.par (a : Burst Q h n x y) : Par x y := by
  induction a with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root _ _ _ l r => exact .root l r

theorem full (a : Par x y) : Burst Q h 1 x y := by
  induction a with
  | var => exact .var _
  | app _ _ l r => exact .app l r
  | lam _ l => exact .lam l
  | root _ _ l r => exact .root l r (fun _ => Nat.zero_lt_one)

/- Adapt the parallel diamond at formal/FrontierResearch.lean 127-199,
   retaining the two independent bounds in the cross cases. -/
theorem Burst.rename (a : Burst Q h n x y) (f : A → B) :
    Burst Q h n (ren f x) (ren f y) := by
  induction a generalizing B with
  | var => exact .var _
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ l => exact .lam (l _)
  | root _ _ d l r =>
    rw [contractRen]
    exact .root (l _) (r _) (fun e => d (CanPay.pre f e))

theorem upBurst {f g : A → T B} (d : ∀ i, Burst Q h n (f i) (g i)) :
    ∀ i, Burst Q h n (up f i) (up g i)
  | none => .var _
  | some i => (d i).rename some

theorem Burst.subst (a : Burst Q h n x y) {f g : A → T B}
    (d : ∀ i, Burst Q h n (f i) (g i)) :
    Burst Q h n (sub f x) (sub g y) := by
  induction a generalizing B with
  | var => exact d _
  | app _ _ l r => exact .app (l d) (r d)
  | lam _ l => exact .lam (l (upBurst d))
  | root _ _ u l r =>
    rw [contractSub]
    exact .root (l (upBurst d)) (r d) (fun e => u (e.back (f := f) .refl .refl))

theorem Burst.offer {a b : T (Option A)} (p : Burst Q h n a b)
    (q : Burst Q h n x y) : Burst Q h n (sub (plug x) a) (sub (plug y) b) := by
  apply p.subst
  rintro (_|i)
  · exact q
  · exact .var _

theorem Burst.diamond (a : Burst Q h n x y) (b : Burst Q h m x z) :
    ∃ w, Burst Q h m y w ∧ Burst Q h n z w := by
  induction a with
  | var => cases b; exact ⟨_,.var _,.var _⟩
  | lam _ ih =>
    cases b with
    | lam j =>
      obtain ⟨_,f,g⟩ := ih j
      exact ⟨_,.lam f,.lam g⟩
  | app l r il ir =>
    cases b with
    | app j k =>
      obtain ⟨_,f,f'⟩ := il j
      obtain ⟨_,g,g'⟩ := ir k
      exact ⟨_,.app f g,.app f' g'⟩
    | root j k d =>
      have t := l.par
      cases l
      obtain ⟨_,f,f'⟩ := il (.lam j)
      obtain ⟨_,g,g'⟩ := ir k
      cases f' with
      | lam u =>
        cases f with
        | lam v =>
          exact ⟨_,.root v g (fun e => d (e.down t r.par)),u.offer g'⟩
  | root _ _ d il ir =>
    cases b with
    | app j k =>
      have t := j.par
      cases j with
      | lam u =>
        obtain ⟨_,f,f'⟩ := il u
        obtain ⟨_,g,g'⟩ := ir k
        exact ⟨_,f.offer g,.root f' g' (fun e => d (e.down t k.par))⟩
    | root j k _ =>
      obtain ⟨_,f,f'⟩ := il j
      obtain ⟨_,g,g'⟩ := ir k
      exact ⟨_,f.offer g,f'.offer g'⟩

#print axioms singleHeight
#print axioms Burst.diamond

inductive Rounds (Q : Closed) (h : Nat) : Nat → T A → T A → Prop where
  | nil {x : T A} {n : Nat} : Rounds Q h n x x
  | step {x y z : T A} {i j k : Nat} :
      Burst Q h i x y → Rounds Q h j y z → i+j ≤ k → Rounds Q h k x z

theorem Rounds.bound (p : Rounds Q h n x y) (l : n ≤ m) : Rounds Q h m x y := by
  cases p with
  | nil => exact .nil
  | step a b e => exact .step a b (Nat.le_trans e l)

theorem Rounds.red (p : Rounds Q h n x y) : Red x y := by
  induction p with
  | nil => exact .refl
  | step a _ _ ih => exact .step a.par ih

theorem Rounds.chain (p : Rounds Q h n x y) (s : Rounds Q h m y z) :
    Rounds Q h (n+m) x z := by
  induction p with
  | nil => exact s.bound (by omega)
  | step a _ _ ih => exact .step a (ih s) (by omega)

theorem Rounds.strip (p : Rounds Q h n x y) (s : Burst Q h m x z) :
    ∃ t, Burst Q h m y t ∧ Rounds Q h n z t := by
  induction p generalizing z with
  | nil => exact ⟨_,s,.nil⟩
  | step a _ l ih =>
    obtain ⟨_,u,v⟩ := a.diamond s
    obtain ⟨_,c,d⟩ := ih u
    exact ⟨_,c,.step v d l⟩

theorem Rounds.rectangle (p : Rounds Q h n x y) (s : Rounds Q h m x z) :
    ∃ t, Rounds Q h m y t ∧ Rounds Q h n z t := by
  induction p generalizing z with
  | nil => exact ⟨_,s,.nil⟩
  | step a _ l ih =>
    obtain ⟨_,u,v⟩ := s.strip a
    obtain ⟨_,c,d⟩ := ih v
    exact ⟨_,c,.step u d l⟩

theorem budget (p : Red x y) : ∃ n, ∀ h Q, Rounds Q h n x y := by
  induction p with
  | refl => exact ⟨0,fun _ _ => .nil⟩
  | step a _ ih =>
    obtain ⟨n,k⟩ := ih
    exact ⟨1+n,fun h Q => .step (full a) (k h Q) (by omega)⟩

def Link (Q : Closed) (h n : Nat) (x y : T A) :=
  ∃ z, Rounds Q h n x z ∧ Red y z

theorem Link.move (c : Link Q h n x y) (p : Red x z) : Link Q h n z y := by
  obtain ⟨_,a,b⟩ := c
  obtain ⟨_,j⟩ := budget p
  obtain ⟨_,u,v⟩ := a.rectangle (j h Q)
  exact ⟨_,v,b.trans u.red⟩

theorem Link.plus (c : Link Q h n x y) (l : Link Q h m y z) : Link Q h (n+m) x z := by
  obtain ⟨_,p,r⟩ := c
  obtain ⟨_,q,s⟩ := l.move r
  exact ⟨_,p.chain q,s⟩

theorem blocked (g : Active (G Q)) (v : ¬Can V) (n₁ : normal X = true)
    (n₂ : normal Y = true) (p : Red (G Q ◇ V) (X ◇ Y)) : False := by
  have hr : Beta (sub var (G Q)) (G Q) := by rw [subId];exact .refl
  have z : ¬Can (sub var V) := by rwa [subId]
  obtain ⟨_,h,c,k⟩ := slotMain g hr z p
  obtain ⟨_,_,rfl,l,j⟩ := mustSplit h c
  rw [← subId X] at n₁
  rw [← subId Y] at n₂
  exact k (by rw [cleanRigid l (slotClean z) n₁,cleanRigid j (slotClean z) n₂];rfl)

theorem oneTick (nq : normal Q = true) (p : Pair Q h X Y) (step : Head (X ◇ Y) Z)
    (c : Rounds Q h n (X ◇ Y) W) (w : X ◇ Y ≠ W) :
    ∃ k, k+1 ≤ n ∧ Rounds Q h k Z W := by
  obtain ⟨⟨_,e⟩,⟨_,f⟩⟩ := part p
  have nr : Rigid X := by rw [e];exact normalRigid (itemNF nq)
  have ns : Rigid Y := by rw [f];exact normalRigid (itemNF nq)
  generalize eq : X ◇ Y = L at c
  induction c with
  | nil => exact (w eq).elim
  | step a b l ih =>
    cases eq
    cases a with
    | app j k =>
      cases nr j.par
      cases ns k.par
      obtain ⟨_,i,h⟩ := ih w rfl
      exact ⟨_,by omega,h⟩
    | root j k d =>
      have t := d (CanPay.lit p)
      cases T.lam.inj (nr (.lam j.par))
      cases ns k.par
      cases Head.det step .root
      exact ⟨_,by omega,b⟩

theorem pay (g : Active (G Q)) (v : ¬Can V) (nq : normal Q = true) (l : j ≤ h)
    (c : Link Q h n (start Q h j) (G Q ◇ V)) :
    ∃ i, 2*j+i ≤ n ∧ Link Q h i (start Q h 0) (G Q ◇ V) := by
  induction j generalizing n with
  | zero => exact ⟨n,by omega,c⟩
  | succ j ih =>
    obtain ⟨_,p,q⟩ := c
    have d : j < h := l
    obtain ⟨_,m,t⟩ := oneTick nq (.first d) pair₁ p
        (by rintro rfl;exact blocked g v (itemNF nq) (itemNF nq) q)
    obtain ⟨_,k,u⟩ := oneTick nq (.last d) pair₂ t
        (by rintro rfl;exact blocked g v (itemNF nq) (itemNF nq) q)
    obtain ⟨_,a,b⟩ := ih (by omega) ⟨_,u,q⟩
    exact ⟨_,by omega,b⟩

theorem price (g : Active (G Q)) (v : ¬Can V) (nq : normal Q = true)
    (c : Link Q h n (point Q h) (G Q ◇ V)) :
    ∃ i, 2*h+i ≤ n ∧ Link Q h i (G Q ◇ point Q h) (G Q ◇ V) := by
  obtain ⟨_,r,j⟩ := pay g v nq (Nat.le_refl h) c
  exact ⟨_,r,j.move restart⟩

#print axioms Rounds.rectangle
#print axioms price

def Slow (Q : Closed) (h : Nat) :=
  ∀ X Y, Pair Q h X Y → Fare.Target (X ◇ Y)

theorem noFee (u : Slow Q h) (v : ¬Can V)
    (l : Put (Slot V) s X) (r : Put (Slot V) t Y)
    (c : Can (fill (s ◇ t) ident)) : ¬CanPay Q h X Y := by
  intro d
  obtain ⟨A,B,q,p,k⟩ := d.closed
  have g := u _ _ q
  obtain ⟨m,n⟩ := g.halves _ _ rfl
  obtain ⟨_,i,j⟩ := projectSlot l v (fixedNF m p)
  obtain ⟨_,e,w⟩ := projectSlot r v (fixedNF n k)
  have f : clean (Slot V) some var := slotClean (by rwa [subId])
  have ua : normal (sub var A) = true := by rwa [subId]
  have ub : normal (sub var B) = true := by rwa [subId]
  rw [cleanRigid j f ua] at i
  rw [cleanRigid w f ub] at e
  have late := canEq (sb (i.app e).sound (plug ident)) c
  rw [sub,cancel,cancel] at late
  exact g.zero late

theorem freeHead (u : Slow Q h) (v : ¬Can V)
    (a : Head s t) (p : Put (Slot V) s X) (c : Can (fill s ident)) :
    ∃ Y, Burst Q h 0 X Y ∧ Put (Slot V) t Y := by
  induction a generalizing X with
  | root =>
    cases p with
    | app l r =>
      have q := noFee u v l r c
      cases l with
      | lam b =>
        exact ⟨_,.root (.refl _) (.refl _) (fun e => (q e).elim),b.beta r⟩
  | left _ ih =>
    cases p with
    | app l r =>
      obtain ⟨_,j,k⟩ := ih l (canLeft c)
      exact ⟨_,.app j (.refl _),.app k r⟩

theorem freePath (u : Slow Q h) (v : ¬Can V)
    (a : Path s t) (p : Put (Slot V) s X) (c : Can (fill s ident)) :
    ∃ Y, Rounds Q h 0 X Y ∧ Put (Slot V) t Y := by
  induction a generalizing X with
  | refl => exact ⟨_,.nil,p⟩
  | step a _ ih =>
    obtain ⟨_,j,k⟩ := freeHead u v a p c
    obtain ⟨_,l,q⟩ := ih k (canEq (sb (Red.step a.par .refl).sound (plug ident)) c)
    exact ⟨_,.step j l (by omega),q⟩

theorem finish (u : Slow Q h) (v : ¬Can V)
    (a : Red s name) (p : Put (Slot V) s X) :
    ∃ Y, Rounds Q h 0 X Y ∧ Red V Y := by
  have c : Can (fill s ident) := ⟨_,sr a _⟩
  obtain ⟨_,q,d⟩ := factor a
  cases d
  obtain ⟨_,l,r⟩ := freePath u v q p c
  cases r with
  | var k => exact ⟨_,l,k⟩

def Allow (Q : Closed) (h n : Nat) : Option Empty → Closed → Prop :=
  fun _ x => Rounds Q h n (point Q h) x

theorem returnBoth (u : Slow Q h) (v : ¬Can V)
    (a : Red s name) (g : Red t name)
    (p : Put (Allow Q h n) s X) (q : Put (Slot V) t X) :
    Link Q h n (point Q h) V := by
  obtain ⟨_,r,j⟩ := Put.play a p
  cases j with
  | var f =>
    obtain ⟨_,d,k⟩ := projectSlot q v r
    obtain ⟨_,b,e⟩ := d.confluent g
    cases Rigid.eq (normalRigid (m := name) rfl) e
    obtain ⟨_,z,w⟩ := finish u v b k
    exact ⟨_,Rounds.chain f z,w⟩

theorem inspect (u : Slow Q h) (v : ¬Can V) (path : Fare.Seek s t)
    (p : Put (Allow Q h n) s X) (q : Put (Slot V) t X) :
    Link Q h n (point Q h) V := by
  induction path generalizing X with
  | done a b => exact returnBoth u v a b p q
  | step a b _ ih =>
    obtain ⟨_,j,k⟩ := Put.head a p
    obtain ⟨_,l,r⟩ := Put.head b q
    cases j.det l
    exact ih k r
  | left _ ih =>
    cases p with
    | app f _ =>
      cases q with
      | app g _ => exact ih f g
  | right _ ih =>
    cases p with
    | app _ f =>
      cases q with
      | app _ g => exact ih f g
  | body _ ih =>
    cases p with
    | lam f =>
      cases q with
      | lam g => exact ih (Fare.closeOne f) (Fare.closeOne g)

variable {R S : A → T B → Prop} {p q : T B}

def Plus (Q : Closed) (h n : Nat) (R S : A → T B → Prop) :=
  ∀ i w t, R i w → Burst Q h n w t → S i t

theorem Plus.up (p : Plus Q h n R S) : Plus Q h n (Up R) (Up S) := by
  intro i w t e f
  cases e with
  | here => cases f; exact .here
  | @old j a k =>
    obtain ⟨_,l,rfl⟩ := unrenameStep a f.par
    have d := f.subst (f := plug Tags.I) (g := plug Tags.I) (fun _ => .refl _)
    rw [cancel,cancel] at d
    exact .old (p _ _ _ k d)

theorem playOne (d : Put R x p) (k : Burst Q h n p q) (w : Wall R) (g : Plus Q h n R S) :
    ∃ t, Par x t ∧ Put S t q := by
  induction d with
  | var a => exact ⟨_,.var _,.var (g _ _ _ a k)⟩
  | lam _ ih =>
    cases k with
    | lam a =>
      obtain ⟨_,v,l⟩ := ih a w.more g.up
      exact ⟨_,.lam v,.lam l⟩
  | app a _ ih jh =>
    cases k with
    | app f y =>
      obtain ⟨_,v,l⟩ := ih f w g
      obtain ⟨_,o,r⟩ := jh y w g
      exact ⟨_,.app v o,.app l r⟩
    | root j x _ =>
      obtain ⟨_,rfl,i⟩ := a.abs w
      obtain ⟨_,v,l⟩ := ih (.lam j) w g
      cases v with
      | lam v =>
        cases l with
        | lam l =>
          obtain ⟨_,o,r⟩ := jh x w g
          exact ⟨_,.root v o,l.beta r⟩

theorem allowAdd : Plus Q h n (Allow Q h m) (Allow Q h (m+n)) :=
  fun _ _ _ q a => Rounds.chain q (.step a (j := 0) .nil (by omega))

theorem liftTarget (d : Put (Allow Q h m) s X) (k : Rounds Q h n X Y) (u : ¬Can (point Q h)) :
    ∃ t, Red s t ∧ Put (Allow Q h (m+n)) t Y := by
  induction k generalizing s m with
  | nil =>
    have w : Wall (Allow Q h m) := fun _ _ f => u ⟨_,Rounds.red f⟩
    obtain ⟨_,i,j⟩ := playOne d (.refl _) w (allowAdd (n := _))
    exact ⟨_,.step i .refl,j⟩
  | @step _ _ _ _ _ k a _ l ih =>
    have w : Wall (Allow Q h m) := fun _ _ f => u ⟨_,Rounds.red f⟩
    obtain ⟨_,i,j⟩ := playOne d a w allowAdd
    obtain ⟨t,v,r⟩ := ih j
    have widen {i j : Nat} (hi : i ≤ j) (r : One) (w : Closed)
        (p : Put (Allow Q h i) r w) : ∃ t, Par r t ∧ Put (Allow Q h j) t w := by
      have wa : Wall (Allow Q h i) := fun _ _ f => u ⟨_,Rounds.red f⟩
      have g := playOne p (.refl _) wa (allowAdd (n := j - i))
      rwa [show i+(j-i)=j by omega] at g
    obtain ⟨_,f,g⟩ := widen (j := m+k) (by omega) _ _ r
    exact ⟨_,.step i (v.trans (.step f .refl)),g⟩

#print axioms finish
#print axioms inspect
#print axioms liftTarget

/-- The extra cost L is uniform in the price and the shift of the
    comparison to which the correction is applied. -/
def Align (Q : Closed) (h : Nat) (V : Closed) (L : Nat) :=
  ∀ n X, Rounds Q h n (G Q ◇ point Q h) X → Red (G Q ◇ V) X →
    ∃ (Y : Closed) (s t : One),
      Put (Allow Q h (n+L)) s Y ∧ Put (Slot V) t Y ∧ Fare.Seek s t

theorem limit (g : Active (G Q)) (v : ¬Can V) (nq : normal Q = true)
    (z : ¬Can (G Q ◇ point Q h)) (old : Link Q h k V (G Q ◇ V))
    (p : Beta (point Q h) V) (a : Align Q h V m) : 2*h ≤ m+k := by
  apply Classical.byContradiction
  intro big
  have none : ∀ i, Link Q h i (G Q ◇ point Q h) (G Q ◇ V) → False := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rintro ⟨X,r,s⟩
      obtain ⟨Y,f,l,p,q,c⟩ := a _ _ r s
      have u : Slow Q h := fun _ _ e => safe nq z e
      have found := inspect u v c p q
      obtain ⟨j,o,w⟩ := price g v nq (found.plus old)
      exact ih j (by omega) w
  have d : Beta (G Q ◇ point Q h) (G Q ◇ V) := .app .refl p
  obtain ⟨_,j,k⟩ := churchRosser.mp d
  obtain ⟨_,r⟩ := budget j
  exact none _ ⟨_,r _ _,k⟩

#print axioms limit
end Geometry.Wrap

```
