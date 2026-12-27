# Budget.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Shorten
/- Can an arbitrarily late common inspection give a strictly earlier
   comparison on just one arm? Bound parallel rounds only inside the
   returned zero, allowing different reducts of its copies under binders.
   The comparison test on root index sets is an ordinary application. -/
namespace Geometry.Tags
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
set_option autoImplicit false
variable {A B : Type} {m n p q z v u w : T A} {Q : Closed}
local infixl:70 " ◇ " => T.app

def I : T A := lam (var none)
def erase4 (m : T A) := const (const (const (const m)))
def D : T A := lam (lam (erase4 (var none ◇ I)))
def code (Q : Closed) : T A := ren Empty.elim Q
def P (Q : Closed) (a : T A) :=
  lam (var none ◇ D ◇ ren some (code Q : T A) ◇ ren some a ◇ (var none ◇ var none))
def U (Q : Closed) (a b : T A) := P Q a ◇ P Q b
def K (Q : Closed) (a b : T A) := P Q b ◇ D ◇ code Q ◇ a

theorem codeSub (Q : Closed) (s : A → T B) :
    sub s (code Q) = code Q := by
  have eq : (fun x : Empty => s (Empty.elim x)) =
      (fun x : Empty => var (Empty.elim x : B)) := by funext x; cases x
  rw [code,subRen,eq,code,← subRen Q Empty.elim T.var,subId]

theorem codeRen (Q : Closed) (r : A → B) :
    ren r (code Q) = code Q := by
  rw [code,renRen,code]
  congr 1
  funext x; cases x

theorem USub (Q : Closed) (a b : T A) (s : A → T B) :
    sub s (U Q a b) = U Q (sub s a) (sub s b) := by
  have e (x : T A) : sub (up s) (ren some x) = ren some (sub s x) := by
    rw [subRen,renSub]; rfl
  simp only [U,P,sub,e,codeSub]
  rfl

theorem URen (Q : Closed) (a b : T A) (r : A → B) :
    ren r (U Q a b) = U Q (ren r a) (ren r b) := by
  have e (x : T A) : ren (Option.map r) (ren some x) = ren some (ren r x) := by
    rw [renRen,renRen]; rfl
  simp only [U,P,ren,e,codeRen]
  rfl

theorem Pstep (Q : Closed) (a b : T A) :
    Head (P Q a ◇ b) (b ◇ D ◇ code Q ◇ a ◇ (b ◇ b)) := by
  unfold P
  have h (c : T (Option A)) : Head (lam c ◇ b) (sub (plug b) c) := .root
  have d := h (var none ◇ D ◇ ren some (code Q : T A) ◇ ren some a ◇ (var none ◇ var none))
  simp only [sub,plug,cancel] at d
  exact d

theorem openU (Q : Closed) (a b : T A) : Head (U Q a b) (K Q a b ◇ U Q b b) :=
  Pstep Q a (P Q b)

theorem constSub (x : T A) (s : A → T B) :
    sub s (const x) = const (sub s x) := by
  rw [const,sub,subRen,const,renSub]; rfl

theorem drop (x y : T A) : Head (const x ◇ y) x := by
  have h : Head (lam (ren some x) ◇ y) (sub (plug y) (ren some x)) := .root
  rwa [cancel] at h

/- The two applications take equally many left-spine steps up to
   the next root contraction, then the displayed root contraction. -/
inductive Spike : T A → T A → T A → T A → Prop where
  | root {a b : T (Option A)} {x y : T A} :
      Spike (lam a ◇ x) (lam b ◇ y) (sub (plug x) a) (sub (plug y) b)
  | left {l r j k x y t u : T A} :
      Head l j → Head r k → Spike (j ◇ x) (k ◇ y) t u →
      Spike (l ◇ x) (r ◇ y) t u

theorem last4 (a b : T A) (l r : T A) : Spike (const a ◇ l) (const b ◇ r) a b := by
  have h : Spike (lam (ren some a) ◇ l) (lam (ren some b) ◇ r)
      (sub (plug l) (ren some a)) (sub (plug r) (ren some b)) := .root
  rwa [cancel,cancel] at h

theorem prepare (Q : Closed) (a b c d : T A) :
    Spike (K Q a b) (K Q c d) (code Q ◇ I) (code Q ◇ I) := by
  have h₀ (r : T A) : Head (D ◇ D ◇ r) (lam (erase4 (var none ◇ I)) ◇ r) :=
    .left .root
  have h₁ (r : T A) : Head (lam (erase4 (var none ◇ I)) ◇ r) (erase4 (r ◇ I)) := by
    have h : Head (lam (erase4 (var none ◇ I)) ◇ r)
        (sub (plug r) (erase4 (var none ◇ I))) := .root
    simp only [erase4,constSub,sub,plug] at h
    exact h
  refine .left (.left (Pstep Q b D)) (.left (Pstep Q d D)) ?_
  refine .left (.left (.left (.left (h₀ _)))) (.left (.left (.left (h₀ _)))) ?_
  refine .left (.left (.left (.left (h₁ _)))) (.left (.left (.left (h₁ _)))) ?_
  refine .left (.left (.left (drop _ _))) (.left (.left (drop _ _))) ?_
  refine .left (.left (drop _ _)) (.left (drop _ _)) ?_
  refine .left (drop _ _) (drop _ _) ?_
  exact last4 _ _ _ _
end Geometry.Tags

namespace Geometry.Split
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Factor FrontierResearch.Recurrence
open Geometry.Tags
set_option autoImplicit false
variable {A B : Type} {x y z u v w m n r s : T A}
variable {Q a b X : Closed}
local infixl:70 " ◇ " => T.app

def Can (x : T A) := ∃ c, Red x (lam c)
abbrev half (Q a : Closed) : T A := P Q (code a)
abbrev call (Q a : Closed) : T A := half Q a ◇ half Q a
abbrev pending (Q a : Closed) : T A := Tags.K Q (code a) (code a)

theorem codeInj (h : (code a : T A) = code b) : a = b := by
  have e := congrArg (sub (fun _ : A => ident)) h
  have k : (fun x : Empty => (fun _ : A => ident) (Empty.elim x)) = var := by
    funext x; cases x
  simp only [Tags.code,subRen,k,subId] at e
  exact e

theorem callInj (h : (call Q a : T A) = call Q b) : a = b := by
  have e := (T.app.inj (T.app.inj (T.lam.inj (T.app.inj h).1)).1).2
  have k := congrArg (sub (plug (Tags.I : T A))) e
  rw [cancel,cancel] at k
  exact codeInj k

theorem normalRen (x : T A) (f : A → B) : normal (ren f x) = normal x := by
  induction x generalizing B with
  | var => rfl
  | lam _ t => exact t _
  | app m n l r =>
    have e : absHead (ren f m) = absHead m := by cases m <;> rfl
    simp only [ren,normal,e,l,r]

theorem halfNormal (q : normal Q = true) (d : normal a = true) :
    normal (half Q a : T A) = true := by
  simp only [half,P,normal,absHead,Tags.code,normalRen,q,d]
  rfl

theorem callPar (h : Par (call Q a : T A) z) (q : normal Q = true) (d : normal a = true) :
    z = call Q a ∨ z = pending Q a ◇ call Q a := by
  have f : Rigid (half Q a : T A) := normalRigid (halfNormal q d)
  cases h with
  | app l r => exact .inl (by rw [f l,f r])
  | root l r =>
    cases T.lam.inj (f (.lam l))
    cases f r
    exact .inr (Head.det .root (openU Q (code a) (code a)))

theorem renId (x : T A) (f : A → A) (e : ∀ i, f i = i) : ren f x = x := by
  induction x with
  | var i => exact congrArg T.var (e i)
  | app _ _ l r => rw [ren,l _ e,r _ e]
  | lam _ l =>
    rw [ren]
    apply congrArg T.lam
    apply l
    rintro (_|i)
    · rfl
    · exact congrArg some (e i)

theorem codeSelf (X : Closed) : (code X : Closed) = X := renId X _ (by intro i; cases i)
end Geometry.Split

namespace Geometry.Budget
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Recurrence FrontierResearch.Factor
open Geometry.Split Geometry.Tags
set_option autoImplicit false
variable {A B C D : Type} {x y z : T A} {u v w : T B}
variable {R S : A → T B → Prop} {V : C → T D → Prop}
local infixl:70 " ◇ " => T.app

/-- Each occurrence gets an independent allowed filling. -/
inductive Up (R : A → T B → Prop) : Option A → T (Option B) → Prop where
  | here : Up R none (var none)
  | old {i u} : R i u → Up R (some i) (ren some u)

inductive Put : {A B : Type} → (A → T B → Prop) → T A → T B → Prop where
  | var {A B : Type} {R : A → T B → Prop} {i : A} {x : T B} :
      R i x → Put R (.var i) x
  | app {A B : Type} {R : A → T B → Prop} {x y : T A} {u v : T B} :
      Put R x u → Put R y v → Put R (x ◇ y) (u ◇ v)
  | lam {A B : Type} {R : A → T B → Prop} {x : T (Option A)} {u : T (Option B)} :
      Put (Up R) x u → Put R (.lam x) (.lam u)

theorem Put.rename (p : Put R x u) (f : A → C) (g : B → D)
    (h : ∀ i w, R i w → V (f i) (ren g w)) :
    Put V (ren f x) (ren g u) := by
  induction p generalizing C D with
  | var e => exact .var (h _ _ e)
  | app _ _ l r => exact .app (l _ _ h) (r _ _ h)
  | lam _ l =>
    refine .lam (l _ _ ?_)
    intro i w e
    cases e with
    | here => exact .here
    | old t =>
      rw [renRen]
      have a := Up.old (h _ _ t)
      rw [renRen] at a
      exact a

theorem Put.subst (p : Put R x u) (f : A → T C) (g : B → T D)
    (h : ∀ i w, R i w → Put V (f i) (sub g w)) :
    Put V (sub f x) (sub g u) := by
  induction p generalizing C D with
  | var e => exact h _ _ e
  | app _ _ l r => exact .app (l _ _ h) (r _ _ h)
  | lam _ l =>
    refine .lam (l _ _ ?_)
    intro i w e
    cases e with
    | here => exact .var .here
    | old t =>
      rw [subRen]
      have a := (h _ _ t).rename some some (V := Up V) (fun _ _ q => Up.old q)
      rw [renSub] at a
      exact a

theorem Put.beta {c : T (Option A)} {d : T (Option B)}
    (p : Put (Up R) c d) (q : Put R x u) :
    Put R (sub (plug x) c) (sub (plug u) d) := by
  refine p.subst _ _ ?_
  intro i w e
  cases e with
  | here => exact q
  | old t => rw [cancel]; exact .var t

theorem exactPut (x : T A) (f : A → T B) (h : ∀ i, R i (f i)) :
    Put R x (sub f x) := by
  induction x generalizing B with
  | var => exact .var (h _)
  | app _ _ l r => exact .app (l _ h) (r _ h)
  | lam _ l =>
    refine .lam (l _ ?_)
    rintro (_|i)
    · exact .here
    · exact .old (h _)

/-- Arbitrary further open work never requires reducing a filling. -/
theorem Put.replay (p : Par x y) (d : Put R x u) : ∃ t, Par u t ∧ Put R y t := by
  induction p generalizing B with
  | var => exact ⟨_, .refl _, d⟩
  | lam _ l =>
    cases d with
    | lam e =>
      obtain ⟨_,k,a⟩ := l e
      exact ⟨_,.lam k,.lam a⟩
  | app _ _ l r =>
    cases d with
    | app e f =>
      obtain ⟨_,k,a⟩ := l e
      obtain ⟨_,j,b⟩ := r f
      exact ⟨_,.app k j,.app a b⟩
  | root _ _ l r =>
    cases d with
    | app e f =>
      cases e with
      | lam g =>
        obtain ⟨_,k,a⟩ := l g
        obtain ⟨_,j,b⟩ := r f
        exact ⟨_,.root k j,a.beta b⟩

theorem Put.play (p : Red x y) (d : Put R x u) : ∃ t, Red u t ∧ Put R y t := by
  induction p generalizing u with
  | refl => exact ⟨_,.refl,d⟩
  | step a _ l =>
    obtain ⟨_,b,e⟩ := Put.replay a d
    obtain ⟨_,t,h⟩ := l e
    exact ⟨_,.step b t,h⟩

theorem Put.head (p : Head x y) (d : Put R x u) : ∃ t, Head u t ∧ Put R y t := by
  induction p generalizing u with
  | root =>
    cases d with
    | app e f => cases e with
        | lam g => exact ⟨_,.root,g.beta f⟩
  | left _ l =>
    cases d with
    | app e f =>
      obtain ⟨_,k,a⟩ := l e
      exact ⟨_,.left k,.app a f⟩


def Wall (R : A → T B → Prop) := ∀ i c, ¬ R i (lam c)
def Widen (R S : A → T B → Prop) := ∀ i t v, R i t → Par t v → S i v

theorem Wall.more (p : Wall R) : Wall (Up R) := by
  intro i c d
  generalize e : lam c = m at d
  cases d with
  | here => cases e
  | @old j a f =>
    cases a with
    | var | app => cases e
    | lam => exact p _ _ f

theorem Widen.more (p : Widen R S) : Widen (Up R) (Up S) := by
  intro i t v e f
  cases e with
  | here => cases f; exact .here
  | @old j a k =>
    obtain ⟨_,l,rfl⟩ := unrenameStep a f
    exact .old (p _ _ _ k l)

theorem Put.abs {c : T (Option B)} (d : Put R x (.lam c)) (f : Wall R) :
    ∃ b, x = T.lam b ∧ Put (Up R) b c := by
  cases d with
  | var h => exact False.elim (f _ _ h)
  | lam k => exact ⟨_,rfl,k⟩

/-- A parallel round in a filled word projects to one parallel round
    on the skeleton and at most one round for each resulting box. -/
theorem Put.project (d : Put R x u) (k : Par u v) (f : Wall R) (g : Widen R S) :
    ∃ t, Par x t ∧ Put S t v := by
  induction d with
  | var h => exact ⟨_,.var _,.var (g _ _ _ h k)⟩
  | lam _ l =>
    cases k with
    | lam e =>
      obtain ⟨_,j,h⟩ := l e f.more g.more
      exact ⟨_,.lam j,.lam h⟩
  | app e _ l r =>
    cases k with
    | app j h =>
      obtain ⟨_,p,a⟩ := l j f g
      obtain ⟨_,q,b⟩ := r h f g
      exact ⟨_,.app p q,.app a b⟩
    | root j h =>
      obtain ⟨_,rfl,_⟩ := e.abs f
      obtain ⟨_,p,a⟩ := l (.lam j) f g
      cases p with
      | lam p =>
        cases a with
        | lam a =>
          obtain ⟨_,q,b⟩ := r h f g
          exact ⟨_,.root p q,a.beta b⟩

/-- `Par` permits a reflexive round. -/
inductive Rounds : Nat → T A → T A → Prop where
  | nil {x : T A} : Rounds 0 x x
  | cons {x y z : T A} {n : Nat} : Par x y → Rounds n y z → Rounds (n+1) x z

variable {i n : Nat} {U X Y Q a b : Closed}

theorem Rounds.red (p : Rounds n x y) : Red x y := by
  induction p with
  | nil => exact .refl
  | cons a _ l => exact .step a l

theorem Rounds.more (p : Rounds n x y) (q : Par y z) : Rounds (n+1) x z := by
  induction p with
  | nil => exact .cons q .nil
  | cons a _ l => exact .cons a (l q)

theorem counted (p : Red x y) : ∃ n, Rounds n x y := by
  induction p with
  | refl => exact ⟨_,.nil⟩
  | step a _ h => obtain ⟨_,q⟩ := h; exact ⟨_,.cons a q⟩

abbrev Body := T (Option Empty)
def Allow (U : Closed) (n : Nat) : Option Empty → Closed → Prop :=
  fun _ x => Rounds n U x

theorem allowWall (p : ¬Can X) : Wall (Allow X n) :=
  fun _ _ h => p ⟨_, Rounds.red h⟩

theorem allowMore : Widen (Allow X n) (Allow X (n+1)) :=
  fun _ _ _ h q => Rounds.more h q

theorem bounded {m : Body} (d : Put (Allow U i) m X) (p : Rounds n X Y) (f : ¬ Can U) :
    ∃ t, Red m t ∧ Put (Allow U (i+n)) t Y := by
  induction p generalizing m i with
  | nil => exact ⟨_,.refl,d⟩
  | @cons x y z n a _ l =>
    obtain ⟨_,k,h⟩ := d.project a (allowWall f) allowMore
    obtain ⟨t,r,u⟩ := l h
    rw [show i+1+n = i+(n+1) by omega] at u
    exact ⟨t,.step k r,u⟩

def launch (K : Closed) : Body := ren some K ◇ var none

theorem initial (K U : Closed) : Put (Allow U 0) (launch K) (K ◇ U) := by
  have p := exactPut (R := Allow U 0) (launch K) (plug U) (by
    rintro (_|i)
    · exact Rounds.nil
    · cases i)
  rwa [launch,sub,cancel,sub,plug] at p

theorem exposeLayer {K : Closed} (f : ¬ Can U) (p : Rounds n (K ◇ U) Y) :
    ∃ t, Red (launch K) t ∧ Put (Allow U n) t Y := by
  obtain ⟨t,h,g⟩ := bounded (initial K U) p f
  rw [Nat.zero_add] at g
  exact ⟨_,h,g⟩


/-- The selected variable after any number of lambda openings still
    receives a closed box with the same bound. -/
def Cap (U : Closed) (n : Nat) (R : A → T B → Prop) (i : A) :=
  ∀ t, R i t → ∃ z, Rounds n U z ∧ t = Tags.code z

theorem Cap.more {j : A} (p : Cap U n R j) : Cap U n (Up R) (some j) := by
  intro t d
  cases d with
  | old h =>
    obtain ⟨z,f,rfl⟩ := p _ h
    exact ⟨z,f,codeRen _ _⟩

theorem capBase (n : Nat) (U : Closed) : Cap U n (Allow U n) none :=
  fun t d => ⟨t,d,(codeSelf _).symm⟩

theorem codeRed (h : Red (Tags.code X : T A) (Tags.code U)) : Red X U := by
  obtain ⟨_,r,e⟩ := unrename X h
  cases codeInj e
  exact r

/-- Synchronized inspection on the open first arm and the concrete
    second arm. At the end only the first arm needs further steps.
    It is legal to take any number of deterministic weak head steps,
    including steps in an operator, before inspecting an application. -/
inductive Seek (Y : Closed) : {A B : Type} → A → T A → T B → Prop where
  | hit {A B : Type} {j : A} {m : T A} {t : T B} :
      Red m (var j) → Red (Tags.code Y) t → Seek Y j m t
  | move {A B : Type} {j : A} {m m' : T A} {t t' : T B} :
      Head m m' → Head t t' → Seek Y j m' t' → Seek Y j m t
  | left {A B : Type} {j : A} {m w : T A} {t r : T B} :
      Seek Y j m t → Seek Y j (m ◇ w) (t ◇ r)
  | right {A B : Type} {j : A} {m w : T A} {t r : T B} :
      Seek Y j w r → Seek Y j (m ◇ w) (t ◇ r)
  | body {A B : Type} {j : A} {m : T (Option A)} {t : T (Option B)} :
      Seek Y (some j) m t → Seek Y j (lam m) (lam t)

theorem earlier {j : A} (k : Seek Y j x u) (d : Put R x u) (s : Cap X n R j) :
    ∃ Z, Rounds n X Z ∧ Red Y Z := by
  induction k with
  | hit p q =>
    obtain ⟨_,h,m⟩ := Put.play p d
    cases m with
    | var e =>
      obtain ⟨Z,y,rfl⟩ := s _ e
      exact ⟨Z,y,codeRed (q.trans h)⟩
  | move p q _ l =>
    obtain ⟨_,h,m⟩ := Put.head p d
    cases h.det q
    exact l m s
  | left _ l => cases d with | app p _ => exact l p s
  | right _ l => cases d with | app _ p => exact l p s
  | body _ l => cases d with | lam p => exact l p s.more

/-- Sufficient inspection test on the one layer following a call.
    The second arm is unrestricted. -/
def Test (Q a Y : Closed) := ∀ (n : Nat) (m : Body) (S : Closed),
    Red (launch (pending Q a)) m →
    Put (Allow (call Q a) n) m S →
    Red Y S → Seek Y none m S

theorem exclude (q : normal Q = true) (h : normal a = true) (f : ¬ Can (call Q a : Closed))
    (base : ¬ Red Y (call Q a)) (s : Test Q a Y)
    (k : Rounds n (call Q a) X) (r : Red Y X) : False := by
  induction n generalizing X with
  | zero => cases k; exact base r
  | succ n ih =>
    cases k with
    | cons l g =>
      rcases callPar l q h with e|e
      · rw [e] at g
        exact ih g r
      · rw [e] at g
        obtain ⟨_,p,t⟩ := exposeLayer f g
        obtain ⟨_,v,u⟩ := earlier (s n _ _ p t r) t (capBase n _)
        exact ih v u

theorem separate (q : normal Q = true) (h : normal a = true) (f : ¬ Can (call Q a : Closed))
    (base : ¬ Red (call Q b : Closed) (call Q a)) (s : Test Q a (call Q b)) :
    ¬ Beta (call Q a : Closed) (call Q b) := by
  intro e
  obtain ⟨_,p,r⟩ := churchRosser.mp e
  obtain ⟨_,g⟩ := counted p
  exact exclude q h f base s g r

#print axioms Put.project
#print axioms bounded
#print axioms earlier
#print axioms separate
end Geometry.Budget


```
