# Peaks.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Shorten
/- Can one lambda term reduce to two different literal normal calls?
   This uses the call, scope and projection rules tested in Split and Budget. -/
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
def Blind (x : T A) := ∀ {B : Type} (e : A → T B), ¬ Can (sub e x)

theorem blindCode (h : ¬ Can X) : Blind (code X : T A) := by
  intro B e
  rw [codeSub]
  rintro ⟨c,d⟩
  obtain ⟨t,p,k⟩ := unrename X d
  cases t with
  | var x => cases x
  | lam => exact h ⟨_,p⟩
  | app => cases k

theorem Blind.under (d : Blind x) (e : A → T B) : Blind (sub e x) := by
  intro C f
  rw [subSub]
  exact d _

theorem Blind.step (d : Blind x) (h : Par x y) : Blind y := by
  rintro B f ⟨c,k⟩
  exact d f ⟨c, .step (h.subst (fun _ => .refl _)) k⟩

theorem notBlind {b : T (Option A)} : ¬ Blind (lam b) :=
  fun d => d (@var A) ⟨_,.refl⟩

/-- Only head convergence is transported, not conversion. -/
inductive Veil : {A : Type} → T A → T A → Prop where
  | var {A : Type} (x : A) : Veil (.var x) (.var x)
  | leaf {A : Type} {x y : T A} : Blind x → Blind y → Veil x y
  | app {A : Type} {x y u v : T A} : Veil x y → Veil u v → Veil (x ◇ u) (y ◇ v)
  | lam {A : Type} {x y : T (Option A)} : Veil x y → Veil (.lam x) (.lam y)

theorem Veil.symm (h : Veil x y) : Veil y x := by
  induction h with
  | var => exact .var _
  | leaf f g => exact .leaf g f
  | app _ _ f g => exact .app f g
  | lam _ f => exact .lam f

theorem Veil.rename (h : Veil x y) (e : A → B) : Veil (ren e x) (ren e y) := by
  induction h generalizing B with
  | var => exact .var _
  | leaf f g =>
    apply Veil.leaf
    · intro C v
      rw [subRen]
      exact f _
    · intro C v
      rw [subRen]
      exact g _
  | app _ _ f g => exact .app (f _) (g _)
  | lam _ f => exact .lam (f _)

theorem Veil.subst (h : Veil x y) {e f : A → T B} (d : ∀ i, Veil (e i) (f i)) :
    Veil (sub e x) (sub f y) := by
  induction h generalizing B with
  | var => exact d _
  | leaf a b => exact .leaf (a.under _) (b.under _)
  | app _ _ a b => exact .app (a d) (b d)
  | lam _ a =>
    refine .lam (a ?_)
    rintro (_|i)
    · exact .var _
    · exact (d i).rename _

theorem Veil.abs {a : T (Option A)} (h : Veil (T.lam a) x) :
    ∃ b, x = T.lam b ∧ Veil a b := by
  cases h with
  | leaf f _ => exact False.elim (notBlind f)
  | lam f => exact ⟨_,rfl,f⟩

theorem Veil.step (p : Par x z) (h : Veil x y) : ∃ t, Par y t ∧ Veil z t := by
  induction p with
  | var => exact ⟨_,.refl _,h⟩
  | lam p f =>
    obtain ⟨_,rfl,a⟩ := h.abs
    obtain ⟨_,q,e⟩ := f a
    exact ⟨_,.lam q,.lam e⟩
  | app p q f g =>
    cases h with
    | leaf a b => exact ⟨_,.refl _,.leaf (a.step (.app p q)) b⟩
    | app a b =>
      obtain ⟨_,k,c⟩ := f a
      obtain ⟨_,l,d⟩ := g b
      exact ⟨_,.app k l,.app c d⟩
  | root p q f g =>
    cases h with
    | leaf a b => exact ⟨_,.refl _,.leaf (a.step (.root p q)) b⟩
    | app a b =>
      obtain ⟨_,rfl,e⟩ := a.abs
      obtain ⟨_,k,c⟩ := f e
      obtain ⟨_,l,d⟩ := g b
      refine ⟨_,.root k l,c.subst ?_⟩
      rintro (_|i)
      · exact d
      · exact .var _

theorem Veil.transfer (p : Red x z) (h : Veil x y) : ∃ t, Red y t ∧ Veil z t := by
  induction p generalizing y with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ f =>
    obtain ⟨_,q,e⟩ := Veil.step a h
    obtain ⟨_,k,g⟩ := f e
    exact ⟨_,.step q k,g⟩

theorem Veil.can (h : Veil x y) (k : Can x) : Can y := by
  obtain ⟨b,p⟩ := k
  obtain ⟨_,q,e⟩ := Veil.transfer p h
  obtain ⟨_,rfl,_⟩ := e.abs
  exact ⟨_,q⟩

theorem zeroApp (d : ¬ Can x) (e : Red (x ◇ y) z) :
    ∃ f t, z = f ◇ t ∧ Red x f ∧ Red y t := by
  generalize he : x ◇ y = h at e
  induction e generalizing x y with
  | refl => exact ⟨_,_,he.symm,.refl,.refl⟩
  | step p _ f =>
    cases he
    cases p with
    | root => exact False.elim (d ⟨_,.refl⟩)
    | app a b =>
      have k : ¬ Can _ := fun ⟨c,l⟩ => d ⟨c,.step a l⟩
      obtain ⟨_,_,rfl,r,s⟩ := f k rfl
      exact ⟨_,_,rfl,.step a r,.step b s⟩

theorem cancelZero (a : ¬ Can x) (b : ¬ Can u) (p : Beta (x ◇ y) (u ◇ v)) :
    Beta x u ∧ Beta y v := by
  obtain ⟨_,r,s⟩ := churchRosser.mp p
  obtain ⟨_,_,rfl,f,g⟩ := zeroApp a r
  obtain ⟨_,_,e,i,j⟩ := zeroApp b s
  cases e
  exact ⟨churchRosser.mpr ⟨_,f,i⟩,churchRosser.mpr ⟨_,g,j⟩⟩

theorem cancelLam {c d : T (Option A)} (p : Beta (lam c) (lam d)) : Beta c d := by
  obtain ⟨_,r,s⟩ := churchRosser.mp p
  obtain ⟨_,rfl,f⟩ := Shorten.binder r
  obtain ⟨_,e,g⟩ := Shorten.binder s
  cases e
  exact churchRosser.mpr ⟨_,f,g⟩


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

theorem kStep (Q a : Closed) : Path (pending Q a : T A) (code Q ◇ Tags.I) := by
  have h : ∀ {i j k l : T A}, Tags.Spike i j k l → Path i k := by
    intro i j k l g
    induction g with
    | root => exact .step .root .refl
    | left p _ _ ih => exact .step (.left p) ih
  exact h (prepare Q (code a) (code a) (code a) (code a))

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
end Geometry.Budget

namespace Geometry.Peaks
open FrontierResearch FrontierResearch.T FrontierResearch.WeakHead
open FrontierResearch.Recurrence FrontierResearch.Factor
open Geometry.Split Geometry.Tags Geometry.Budget
set_option autoImplicit false
local infixl:70 " ◇ " => T.app
variable {A B C : Type} {x y z u v : T A} {Q a b X Y : Closed}
abbrev One := T (Option Empty)
abbrev Two := T (Option (Option Empty))
abbrev name : One := var none
abbrev short : One := name ◇ name
abbrev pref (Q a : Closed) : One := name ◇ Tags.D ◇ code Q ◇ code a
abbrev long (Q a : Closed) : One := pref Q a ◇ short
abbrev dec (Q : Closed) : Closed := code Q ◇ Tags.I
abbrev fill (x : One) (w : Closed) := sub (plug w) x
abbrev inX (t : Two) (w : Closed) := sub (up (plug w)) t
abbrev inY (t : Two) (w : One) := sub (plug w) t
abbrev op (R : Closed) : One := ren some R ◇ name

structure Active (H : Closed) : Prop where
  funHead : Can H
  use : ∃ U V, ¬ Beta (H ◇ U) (H ◇ V)
  noVar : ¬ Beta (op H) name

structure Data (Q a b : Closed) : Prop where
  nq : normal Q = true
  na : normal a = true
  nb : normal b = true
  diff : a ≠ b
  za : ¬ Can (call Q a : Closed)
  zb : ¬ Can (call Q b : Closed)
  run : Active (dec Q)

theorem Data.swap (h : Data Q a b) : Data Q b a :=
  ⟨h.nq,h.nb,h.na,h.diff.symm,h.zb,h.za,h.run⟩

theorem fixedNF (n : normal y = true) (h : Beta x y) : Red x y := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  cases Rigid.eq (normalRigid n) q
  exact p

theorem sr (h : Red x y) (f : A → T B) : Red (sub f x) (sub f y) :=
  h.map (fun k => k.subst (fun _ => .refl _))

theorem sb (h : Beta x y) (f : A → T B) : Beta (sub f x) (sub f y) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h
  exact (sr p f).sound.trans (sr q f).sound.symm

theorem sbArg (t : T A) {f g : A → T B} (h : ∀ i, Beta (f i) (g i)) :
    Beta (sub f t) (sub g t) := by
  induction t generalizing B with
  | var i => exact h i
  | app _ _ l r => exact .app (l h) (r h)
  | lam _ l =>
    refine .lam (l ?_)
    rintro (_|i)
    · exact .refl
    · exact Factor.weaken (h i) some

theorem sbPlug (t : T (Option A)) (h : Beta x y) :
    Beta (sub (plug x) t) (sub (plug y) t) := by
  apply sbArg
  rintro (_|i)
  · exact h
  · exact .refl

theorem canEq (h : Beta x y) (hx : Can x) : Can y := by
  obtain ⟨_,f⟩ := hx
  obtain ⟨_,g,j⟩ := churchRosser.mp (f.sound.symm.trans h)
  obtain ⟨_,rfl,_⟩ := Shorten.binder g
  exact ⟨_,j⟩

theorem canLeft (h : Can (x ◇ y)) : Can x := by
  by_cases k : Can x
  · exact k
  obtain ⟨_,f⟩ := h
  obtain ⟨_,_,e,_⟩ := zeroApp k f
  cases e

theorem oldSub (x : T A) (f : A → T B) :
    sub (up f) (ren some x) = ren some (sub f x) := by
  rw [subRen,renSub]; rfl

theorem fillY (x : Two) (t : One) (p : Closed) :
    fill (inY x t) p = fill (inX x p) (fill t p) := contractSub x t (plug p)

theorem normalCode (q : normal X = true) : normal (code X : T A) = true := by
  rw [Tags.code,normalRen,q]

theorem normalPref (q : normal Q = true) (t : normal a = true) :
    normal (long Q a) = true := by
  simp only [normal,absHead,Tags.code,normalRen,q,t]
  rfl

theorem halfEq (Q a : Closed) : (half Q a : Closed) = lam (long Q a) := by
  have hc : ∀ x : Closed, ren some (code x : Closed) = (code x : One) :=
    fun x => codeRen x some
  simp only [half,P,hc]

theorem fillPref (Q a : Closed) :
    fill (pref Q a) (half Q a) = pending Q a := by
  simp only [fill,sub,plug,codeSub]
  rfl

theorem kCan (d : Data Q a b) : Can (pending Q a : Closed) :=
  canEq (kStep Q a).red.sound.symm d.run.funHead

theorem normalClosed (p : normal x = true) (d : A → False) : absHead x = true := by
  induction x with
  | var i => exact False.elim (d i)
  | lam => rfl
  | app m n l _ =>
    have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).1)
    have f := l e.2 d
    rw [f] at e
    have := e.1
    contradiction

theorem nc (h : normal X = true) : Can X := by
  have q := normalClosed h Empty.elim
  cases X with
  | var | app => contradiction
  | lam => exact ⟨_,.refl⟩


def clean (R : A → T B → Prop) (r : B → A) (f : B → T C) :=
  ∀ i w, R i w → normal (sub f w) = true → (T.var i : T A) = ren r w

theorem clean.up {R : A → T B → Prop} {r : B → A} {f : B → T C}
    (h : clean R r f) : clean (Up R) (Option.map r) (FrontierResearch.up f) := by
  intro i w e n
  cases e with
  | here => rfl
  | @old j a e =>
    rw [oldSub,normalRen] at n
    have g := congrArg (ren some) (h _ _ e n)
    rw [renRen] at g
    rw [renRen]
    exact g

theorem cleanRigid {R : A → T B → Prop} {r : B → A} {f : B → T C}
    {w : T B} (h : Put R x w) (c : clean R r f) (n : normal (sub f w) = true) :
    x = ren r w := by
  induction h generalizing C with
  | var e => exact c _ _ e n
  | lam _ l => exact congrArg T.lam (l c.up n)
  | app _ _ l k =>
    have e := Bool.and_eq_true_iff.mp n
    rw [l c (Bool.and_eq_true_iff.mp e.1).2,k c e.2]
    rfl

def Slot (v : T A) : Option A → T A → Prop
  | none, t => Red v t
  | some i, t => t = var i

theorem slotWall (h : ¬ Can v) : Wall (Slot v) := by
  rintro (_|i) c e
  · exact h ⟨_,e⟩
  · cases e

theorem slotWiden (v : T A) : Widen (Slot v) (Slot v) := by
  rintro (_|i) t w e q
  · exact Red.trans e (.step q .refl)
  · change t = var i at e
    cases e
    cases q
    rfl

theorem projectSlot {m : T (Option A)} (d : Put (Slot v) m x)
    (h : ¬ Can v) (p : Red x y) :
    ∃ t, Red m t ∧ Put (Slot v) t y := by
  induction p generalizing m with
  | refl => exact ⟨_,.refl,d⟩
  | step a _ l =>
    obtain ⟨_,g,j⟩ := d.project a (slotWall h) (slotWiden v)
    obtain ⟨_,q,e⟩ := l j
    exact ⟨_,.step g q,e⟩

theorem slotClean {f : A → Closed} (d : ¬ Can (sub f v)) : clean (Slot v) some f := by
  rintro (_|i) w e n
  · exact False.elim (d (canEq (sr e f).sound.symm (nc n)))
  · change w = var i at e
    cases e
    rfl

/-- Exclude a hidden occurrence in the entire term, not just at a lambda. -/
theorem slotApp {f : A → Closed} {m : T (Option A)} (d : ¬ Can (sub f v))
    (p : Put (Slot v) m (x ◇ y)) (k : Can (sub f (x ◇ y))) :
    ∃ r s, m = r ◇ s ∧ Put (Slot v) r x ∧ Put (Slot v) s y := by
  cases p with
  | @var _ _ _ i _ e =>
    cases i with
    | none => exact False.elim (d (canEq (sr e f).sound.symm k))
    | some => cases e
  | app r s => exact ⟨_,_,rfl,r,s⟩

theorem slotPref {m : T (Option (Option Empty))} {v : One}
    (d : Data Q a b) (w : ¬ Can (fill v (half Q a))) (p : Put (Slot v) m (pref Q a)) :
    m = ren some (pref Q a) := by
  have k := kCan d
  rw [←fillPref] at k
  obtain ⟨_,_,rfl,e,g⟩ := slotApp w p k
  obtain ⟨_,_,rfl,h,i⟩ := slotApp w e (canLeft k)
  obtain ⟨_,_,rfl,j,l⟩ := slotApp w h (canLeft (canLeft k))
  have c := slotClean w
  rw [cleanRigid j c (halfNormal d.nq d.na),cleanRigid l c (by rfl)]
  have nq : normal (sub (plug (half Q a : Closed)) (code Q)) = true := by
    rw [codeSub]; exact normalCode d.nq
  have na : normal (sub (plug (half Q a : Closed)) (code a)) = true := by
    rw [codeSub]; exact normalCode d.na
  rw [cleanRigid i c nq, cleanRigid g c na]
  rfl

theorem slotStart (r v : T A) :
    Put (Slot v) (ren some r ◇ var none) (r ◇ v) := by
  have h := exactPut (R := Slot v) (ren some r ◇ var none) (plug v) (by
    rintro (_|i)
    · exact Red.refl
    · rfl)
  rwa [sub,cancel,sub,plug] at h

theorem slotMain {f : A → Closed} {H : Closed}
    (act : Active H) (r : Beta (sub f x) H)
    (d : ¬ Can (sub f v)) (h : Red (x ◇ v) y) :
    ∃ m, Put (Slot v) m y ∧ m ≠ var none ∧ m ≠ ren some y := by
  have h₀ : ¬ Can v := by
    rintro ⟨_,p⟩
    exact d ⟨_,sr p f⟩
  obtain ⟨m,j,g⟩ := projectSlot (slotStart x v) h₀ h
  refine ⟨m,g,?_,?_⟩
  · rintro rfl
    have a := (sr j (up f)).sound
    simp only [sub,oldSub] at a
    exact act.noVar ((Beta.app (Factor.weaken r.symm some) Beta.refl).trans a)
  · rintro rfl
    have a := (sr j (up f)).sound
    rw [sub,oldSub,oldSub] at a
    have b : Beta (op H) (ren some (sub f y)) :=
      (Beta.app (Factor.weaken r.symm some) Beta.refl).trans a
    have eq (Z : Closed) : Beta (H ◇ Z) (sub f y) := by
      have l := sb b (plug Z)
      rw [op,sub,cancel,cancel] at l
      exact l
    obtain ⟨u,w,z⟩ := act.use
    exact z ((eq u).trans (eq w).symm)


theorem mustSplit {m : T (Option A)} (p : Put (Slot v) m (x ◇ y))
    (d : m ≠ var none) :
    ∃ r s, m = r ◇ s ∧ Put (Slot v) r x ∧ Put (Slot v) s y := by
  cases p with
  | @var _ _ _ i _ e =>
    cases i with
    | none => exact False.elim (d rfl)
    | some => cases e
  | app r s => exact ⟨_,_,rfl,r,s⟩

theorem noLater (d : Data Q a b) {r v : Closed} (e : Beta r (dec Q))
    (w : ¬ Can v) (p : Red (r ◇ v) (call Q b)) : False := by
  have hr : Beta (sub var r) (dec Q) := by rwa [subId]
  have hv : ¬ Can (sub var v) := by rwa [subId]
  obtain ⟨_,h,c,k⟩ := slotMain d.run hr hv p
  obtain ⟨_,_,rfl,l,j⟩ := mustSplit h c
  have hn : normal (sub var (half Q b : Closed)) = true := by
    rw [subId]; exact halfNormal d.nq d.nb
  exact k (by rw [cleanRigid l (slotClean hv) hn,cleanRigid j (slotClean hv) hn]; rfl)

theorem noShort (d : Data Q a b) {r v : One} (e : Beta (fill r (half Q a)) (dec Q))
    (w : ¬ Can (fill v (half Q a))) (p : Red (r ◇ v) short) : False := by
  obtain ⟨_,h,c,k⟩ := slotMain d.run e w p
  obtain ⟨_,_,rfl,l,j⟩ := mustSplit h c
  have hn : normal (sub (plug (half Q a : Closed)) name) = true := halfNormal d.nq d.na
  exact k (by rw [cleanRigid l (slotClean w) hn,cleanRigid j (slotClean w) hn]; rfl)

theorem getShort (d : Data Q a b) {r v : One} (e : Beta (fill r (half Q a)) (dec Q))
    (w : ¬ Can (fill v (half Q a))) (p : Red (r ◇ v) (long Q a)) : Red v short := by
  obtain ⟨_,h,c,k⟩ := slotMain d.run e w p
  obtain ⟨_,s,rfl,l,j⟩ := mustSplit h c
  cases slotPref d w l
  by_cases a₀ : s = var none
  · rw [a₀] at j
    cases j with
    | var h => exact h
  obtain ⟨_,_,rfl,m,n⟩ := mustSplit j a₀
  have hn : normal (sub (plug (half Q a : Closed)) name) = true := halfNormal d.nq d.na
  exact False.elim (k (by
    rw [cleanRigid m (slotClean w) hn,cleanRigid n (slotClean w) hn]
    rfl))


inductive Row (i : A) : T A → Prop where
  | start : Row i (var i)
  | next {m n} : Row i m → Row i (m ◇ n)

theorem rowNo {i : A} (h : Row i x) : ¬Can x := by
  induction h with
  | start =>
    rintro ⟨_,q⟩
    have d := Rigid.eq (m := var i) (normalRigid rfl) q
    cases d
  | next _ l => exact fun d => l (canLeft d)

theorem rowHead {i : A} (h : Row i x) (q : Head x y) : False := by
  induction h generalizing y with
  | start => cases q
  | next h ih =>
    cases q with
    | root => cases h
    | left f => exact ih f

theorem rowSub {i : A} {j : B} (h : Row i x) {f : A → T B} (d : f i = var j) :
    Row j (sub f x) := by
  induction h with
  | start => rw [sub,d]; exact .start
  | next _ l => exact .next l

theorem rowBack {i : A} (h : Row i y) (q : Below x y) : Row i x := by
  induction h generalizing x with
  | start => cases q; exact .start
  | next _ l => cases q with | app a _ => exact .next (l a)

theorem casesHead (x : T A) :
    (∃ i, Row i x) ∨ (∃ b, x = lam b) ∨ (∃ v, Head x v) := by
  induction x with
  | var i => exact .inl ⟨i,.start⟩
  | lam => exact .inr (.inl ⟨_,rfl⟩)
  | app _ _ f _ =>
    rcases f with ⟨i,e⟩|⟨b,rfl⟩|⟨t,k⟩
    · exact .inl ⟨i,.next e⟩
    · exact .inr (.inr ⟨_,.root⟩)
    · exact .inr (.inr ⟨_,.left k⟩)

theorem hs (h : Head x y) (s : A → T B) : Head (sub s x) (sub s y) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ l => exact .left l

theorem ps (h : Path x y) (s : A → T B) : Path (sub s x) (sub s y) := by
  induction h with
  | refl => exact .refl
  | step a _ l => exact .step (hs a s) l

theorem expose {f : A → T B} {w : T B} {j : B} (h : Red (sub f x) w) (r : Row j w) :
    ∃ i m, Path x m ∧ Row i m := by
  obtain ⟨_,p,q⟩ := factor h
  have g := rowBack r q
  clear h q r
  generalize e : sub f x = z at p
  induction p generalizing x with
  | refl =>
    rw [←e] at g
    rcases casesHead x with ⟨_,d⟩|⟨_,rfl⟩|⟨_,d⟩
    · exact ⟨_,_,.refl,d⟩
    · cases g
    · exact False.elim (rowHead g (hs d f))
  | step a _ l =>
    rw [←e] at a
    rcases casesHead x with ⟨_,d⟩|⟨_,rfl⟩|⟨_,d⟩
    · exact ⟨_,_,.refl,d⟩
    · cases a
    · cases a.det (hs d f)
      obtain ⟨_,_,k,s⟩ := l g rfl
      exact ⟨_,_,.step d k,s⟩

theorem atRow {i : A} {j : B} {f : A → T B} {m n : T B}
    (h : Row i x) (e : f i = var j) (p : Red (sub f x) (m ◇ n)) :
    ∃ u v, x = u ◇ v ∧ Row i u ∧ Red (sub f u) m ∧ Red (sub f v) n := by
  cases h with
  | start =>
    rw [sub,e] at p
    have k := Rigid.eq (m := var j) (normalRigid rfl) p
    cases k
  | next a =>
    obtain ⟨_,_,g,r,s⟩ := zeroApp (rowNo (rowSub a e)) p
    cases g
    exact ⟨_,_,rfl,a,r,s⟩

theorem startRow {i : A} {j : B} {f : A → T B}
    (h : Row i x) (e : f i = var j) (p : Red (sub f x) (var j)) :
    x = var i := by
  cases h with
  | start => rfl
  | next a =>
    obtain ⟨_,_,g,_⟩ := zeroApp (rowNo (rowSub a e)) p
    cases g

theorem oneRow {i : A} {f : A → One}
    (h : Row i x) (e : f i = name) (p : Red (sub f x) short) :
    ∃ u, x = var i ◇ u ∧ Red (sub f u) name := by
  obtain ⟨_,v,rfl,a,r,s⟩ := atRow h e p
  cases startRow a e r
  exact ⟨_,rfl,s⟩

theorem fourRow {i : A} {f : A → One}
    (h : Row i x) (e : f i = name) (p : Red (sub f x) (long Q a)) :
    ∃ k l m n, x = var i ◇ k ◇ l ◇ m ◇ n ∧ Red (sub f k) Tags.D ∧
      Red (sub f l) (code Q) ∧ Red (sub f m) (code a) ∧ Red (sub f n) short := by
  obtain ⟨_,n,rfl,a₁,r,s⟩ := atRow h e p
  obtain ⟨_,m,rfl,a₂,t,u⟩ := atRow a₁ e r
  obtain ⟨_,l,rfl,a₃,d,z⟩ := atRow a₂ e t
  obtain ⟨_,k,rfl,a₄,o,v⟩ := atRow a₃ e d
  cases startRow a₄ e o
  exact ⟨_,_,_,_,rfl,v,z,u,s⟩

theorem shortRow : Row none short := .next .start
theorem longRow (Q a : Closed) : Row none (long Q a) := .next (.next (.next (.next .start)))
theorem nshort : normal short = true := rfl
theorem nname : normal name = true := rfl

abbrev yy : Option (Option Empty) := none
abbrev xx : Option (Option Empty) := some none
theorem choice {w : One} {m : Two} {x : One} (h : Red (inY m w) x) (r : Row none x) :
    ∃ t, Red m t ∧ (Row xx t ∨ Row yy t) := by
  obtain ⟨i,t,p,h⟩ := expose h r
  refine ⟨t,p.red,?_⟩
  rcases i with _|(_|i)
  · exact .inr h
  · exact .inl h
  · cases i


theorem rowClosed {f : Empty → A} {i : A} (w : Closed) (r : Row i (ren f w)) : False := by
  generalize e : ren f w = t at r
  induction r generalizing w with
  | start =>
    cases w with
    | var i => cases i
    | app | lam => cases e
  | next _ l =>
    cases w with
    | var | lam => cases e
    | app => exact l _ (T.app.inj e).1

theorem afterNF {f : A → T B} {w : T B} (h : Red (sub f x) w)
    (n : normal w = true) (p : Red x y) : Red (sub f y) w :=
  fixedNF n ((sr p f).sound.symm.trans h.sound)

theorem halfNe (d : Data Q a b) (p : Beta (half Q a : Closed) (half Q b)) : False := by
  have e := rigidBeta (normalRigid (halfNormal d.nq d.na))
    (normalRigid (halfNormal d.nq d.nb)) p
  apply d.diff
  apply callInj (A := Empty) (Q := Q)
  rw [call,e]

theorem badX (d : Data Q a b) {m : Two} {f L : One}
    (j : Red (fill f (half Q a)) (half Q b)) (k : Red (inY m f) name)
    (p : Red (ren some (half Q a : Closed) ◇ inX m (half Q a)) L)
    (alts : L = short ∨ L = long Q b) : False := by
  have n : normal L = true := by
    rcases alts with rfl|rfl
    · exact nshort
    · exact normalPref d.nq d.nb
  have w : Row none L := by
    rcases alts with rfl|rfl
    · exact shortRow
    · exact longRow Q b
  obtain ⟨t,q,r|r⟩ := choice k Row.start
  · have a₁ := afterNF k nname q
    cases startRow r (f := plug f) (j := none) rfl a₁
    have e : Red (ren some (call Q a : Closed)) L :=
      fixedNF n ((Beta.app .refl (sr q (up (plug (half Q a : Closed)))).sound).symm.trans p.sound)
    obtain ⟨_,_,rfl⟩ := unrename _ e
    exact rowClosed _ w
  have u := afterNF k nname q
  have a₁ : Red (half Q a ◇ inX t (half Q a)) L := by
    have h : ren some (half Q a : Closed) = (half Q a : One) := by
      have g := URen Q (code a : Closed) (code a) (some : Empty → Option Empty)
      rw [codeRen] at g
      exact (T.app.inj g).1
    rw [h] at p
    exact fixedNF n ((Beta.app .refl (sr q _).sound).symm.trans p.sound)
  have a₂ := fixedNF n ((Pstep Q (code a) (inX t (half Q a))).par.sound.symm.trans a₁.sound)
  have r₁ := rowSub r (f := up (plug (half Q a : Closed))) (j := none) rfl
  rcases alts with rfl|rfl
  · obtain ⟨_,_,g,h,_⟩ := zeroApp (rowNo (.next (.next (.next r₁)))) a₂
    cases g
    obtain ⟨_,_,g,_⟩ := zeroApp (rowNo (.next (.next r₁))) h
    cases g
  · obtain ⟨_,_,e,h,_⟩ := zeroApp (rowNo (.next (.next (.next r₁)))) a₂
    cases e
    obtain ⟨_,_,e,h,_⟩ := zeroApp (rowNo (.next (.next r₁))) h
    cases e
    obtain ⟨_,_,e,h,_⟩ := zeroApp (rowNo (.next r₁)) h
    cases e
    obtain ⟨_,_,e,h,_⟩ := zeroApp (rowNo r₁) h
    cases e
    cases startRow r (f := up (plug (half Q a : Closed))) (j := none) rfl h
    exact halfNe d ((sr u (plug (half Q a : Closed))).sound.symm.trans j.sound)


def Mixed (Q a b : Closed) (m : Two) (f L : One) : Prop :=
  Red (fill f (half Q a)) (half Q b) ∧ Red (inX m (half Q a)) (long Q b) ∧
  Red (inY m f) L

theorem kEnd {p d q t : Closed} (e : Beta p (half Q a))
    (h : Beta d Tags.D) (l : Beta q (code Q)) (j : Beta t (code a)) :
    Beta (p ◇ d ◇ q ◇ t) (dec Q) :=
  (((e.app h).app l).app j).trans (kStep Q a).red.sound

theorem yFour {m : Two} {f L : One}
    (mx : Mixed Q a b m f L) (r : Row yy m) :
    ∃ R V : One, Beta (fill R (half Q a)) (dec Q) ∧
      Red (fill V (half Q a)) (call Q b) ∧ Red (R ◇ V) L := by
  obtain ⟨j,h,l⟩ := mx
  obtain ⟨k,s,t,v,rfl,hk,hs,ht,hv⟩ := fourRow r
    (f := up (plug (half Q a : Closed))) rfl h
  let R := f ◇ inY k f ◇ inY s f ◇ inY t f
  refine ⟨R,inY v f,?_,?_,l⟩
  · have rd : Red (fill (inY k f) (half Q a)) Tags.D := by
      rw [fillY]
      exact sr hk _
    have rq : Red (fill (inY s f) (half Q a)) (code Q) := by
      rw [fillY]
      have g := sr hs (plug (fill f (half Q a)))
      rw [codeSub] at g
      exact g
    have rb : Red (fill (inY t f) (half Q a)) (code b) := by
      rw [fillY]
      have g := sr ht (plug (fill f (half Q a)))
      rw [codeSub] at g
      exact g
    exact kEnd j.sound rd.sound rq.sound rb.sound
  · rw [fillY]
    exact (sr hv (plug (fill f (half Q a)))).trans (j.app j)

theorem mixRow {m : Two} {f L : One}
    (d : Data Q a b) (mx : Mixed Q a b m f L) (n : normal L = true) (r : Row none L) :
    ∃ t, Mixed Q a b t f L ∧ (Row xx t ∨ Row yy t) := by
  obtain ⟨t,q,h⟩ := choice mx.2.2 r
  exact ⟨_,⟨mx.1,afterNF mx.2.1 (normalPref d.nq d.nb) q,afterNF mx.2.2 n q⟩,h⟩

theorem mixedShort (d : Data Q a b) {m : Two} {f : One}
    (mx : Mixed Q a b m f short) : False := by
  obtain ⟨t,k,r|r⟩ := mixRow d mx nshort shortRow
  · obtain ⟨v,rfl,q⟩ := oneRow r (f := plug f) rfl k.2.2
    exact badX d k.1 q k.2.1 (.inr rfl)
  · obtain ⟨_,_,h,j,e⟩ := yFour k r
    exact noShort d h (fun u => d.zb (canEq j.sound u)) e


theorem leftShape {m : T (Option A)} {x y : T A}
    (p : Below x (lam m ◇ y)) :
    ∃ b v, x = lam b ◇ v ∧ Red b m ∧ Red v y := by
  cases p with
  | app e g => cases e with | lam h => exact ⟨_,_,rfl,h,g⟩

theorem singlePeak (d : Data Q a b) {n n' L : One} (w : Red X (half Q a))
    (p : Below (fill n X) (call Q b)) (h : Head n n')
    (v : Red n L) (nl : normal L = true) : ∃ t f, Mixed Q a b t f L := by
  obtain ⟨c,t,e,f,g⟩ := leftShape p
  cases h with
  | root =>
    rw [fill,sub,sub] at e
    cases e
    rename_i m s
    have hh := sbPlug (lam m) w.sound
    have eq : Beta (lam (inX m (half Q a))) (half Q b) :=
      hh.symm.trans f.lam.sound
    rw [halfEq Q b] at eq
    exact ⟨m,s, fixedNF (halfNormal d.nq d.nb) ((sbPlug s w.sound).symm.trans g.sound),
      fixedNF (normalPref d.nq d.nb) (cancelLam eq), fixedNF nl (Beta.root.symm.trans v.sound)⟩
  | left k =>
    rw [fill,sub] at e
    have y := (T.app.inj e).1
    have r := hs k (plug X)
    rw [y] at r
    cases r

theorem descend (d : Data Q a b) {n t L : One} {u : Closed}
    (w : Red X (half Q a)) (nl : normal L = true)
    (openPath : Path n t) (v : Red n L)
    (closedPath : Path (fill n X) u) (endPoint : Below u (call Q b)) :
    (∃ m f, Mixed Q a b m f L) ∨ Red (fill t X) (call Q b) := by
  induction openPath generalizing u with
  | refl => exact .inr (closedPath.red.trans endPoint.red)
  | step h _ l =>
    generalize e : fill _ X = r at closedPath
    cases closedPath with
    | refl =>
      rw [←e] at endPoint
      exact .inl (singlePeak d w endPoint h v nl)
    | step k p =>
      rw [←e] at k
      cases k.det (hs h (plug X))
      exact l (fixedNF nl (h.par.sound.symm.trans v.sound)) p endPoint

theorem compareTarget (d : Data Q a b) {n L : One}
    (w : Red X (half Q a)) (nl : normal L = true)
    (v : Red n L) (p : Red (fill n X) (call Q b)) :
    (∃ m f, Mixed Q a b m f L) ∨
    ∃ t, Below t L ∧ Red (fill t X) (call Q b) := by
  obtain ⟨t,g,j⟩ := factor v
  obtain ⟨_,i,k⟩ := factor p
  rcases descend d w nl g v i k with f|e
  · exact .inl f
  · exact .inr ⟨_,j,e⟩

theorem shortPeak (d : Data Q a b) {n : One}
    (v : Red n short) (p : Red (fill n (half Q a)) (call Q b)) : False := by
  rcases compareTarget d .refl nshort v p with ⟨m,f,mx⟩|⟨t,j,k⟩
  · exact mixedShort d mx
  cases j with
  | @app _ m _ _ e l =>
    cases e
    let w := fill m (half Q a)
    have h : Red w (half Q a) := sr l (plug (half Q a : Closed))
    obtain ⟨_,i,j⟩ := factor k
    generalize eq : fill _ _ = s at i
    cases i with
    | refl =>
      rw [←eq] at j
      cases j with
      | app a₁ _ => exact halfNe d a₁.red.sound
    | step h₀ s =>
      rw [←eq] at h₀
      cases h₀.det (Pstep Q (code a) w)
      have e : Beta (w ◇ Tags.D ◇ code Q ◇ code a) (dec Q) :=
        kEnd h.sound .refl .refl .refl
      have g : ¬Can (w ◇ w) := fun c => d.za (canEq (h.app h).sound c)
      exact noLater d e g (s.red.trans j.red)


theorem twoShort (d : Data Q a b) {m : Two} {f : One}
    (j : Red (fill f (half Q a)) (half Q b))
    (p : Red (inX m (half Q a)) short) (h : Red (inY m f) short) : False := by
  obtain ⟨t,q,r|r⟩ := choice h shortRow
  · have x := afterNF h nshort q
    obtain ⟨_,rfl,i⟩ := oneRow r (f := plug f) rfl x
    exact badX d j i (afterNF p nshort q) (.inl rfl)
  · have y := afterNF p nshort q
    obtain ⟨v,rfl,i⟩ := oneRow r (f := up (plug (half Q a : Closed))) rfl y
    apply shortPeak d (afterNF h nshort q)
    have z : Red (fill (inY v f) (half Q a)) (half Q b) := by
      rw [fillY]
      exact (sr i (plug (fill f (half Q a)))).trans j
    exact j.app z

theorem flipFill {f : One} {u : Two} {x y t : Closed}
    (j : Red (fill f x) y) {v : One}
    (p : Red (inY u f) v) (q : fill v x = t) : Beta (fill (inX u x) y) t := by
  have e := (sr p (plug x)).sound
  change Beta (fill (inY u f) x) (fill v x) at e
  rw [fillY,q] at e
  exact (sbPlug (inX u x) j.sound).symm.trans e

theorem mixedLong (d : Data Q a b) {m : Two} {f : One}
    (mx : Mixed Q a b m f (long Q a)) : False := by
  obtain ⟨t,k,r|r⟩ := mixRow d mx (normalPref d.nq d.na) (longRow Q a)
  · obtain ⟨j,h,l⟩ := k
    obtain ⟨i,s,w,v,rfl,hi,hs,hw,hv⟩ := fourRow r (f := plug f) rfl l
    have e₁ : Beta (fill (inX i (half Q a)) (half Q b)) Tags.D := flipFill j hi rfl
    have e₂ : Beta (fill (inX s (half Q a)) (half Q b)) (code Q) :=
      flipFill j hs (codeSub Q _)
    have e₃ : Beta (fill (inX w (half Q a)) (half Q b)) (code a) :=
      flipFill j hw (codeSub a _)
    have e₄ : Beta (fill (inX v (half Q a)) (half Q b)) (call Q a) :=
      flipFill j hv rfl
    let R := ren some (half Q a : Closed) ◇ inX i (half Q a) ◇ inX s (half Q a) ◇ inX w (half Q a)
    have e : Beta (fill R (half Q b)) (dec Q) := by
      have g : Beta (fill (ren some (half Q a : Closed)) (half Q b)) (half Q a) := by
        rw [fill,cancel]
        exact .refl
      exact kEnd g e₁ e₂ e₃
    have z : ¬ Can (fill (inX v (half Q a)) (half Q b)) := fun c => d.za (canEq e₄ c)
    exact twoShort d j (getShort d.swap e z h) hv
  · obtain ⟨_,_,h,j,e⟩ := yFour k r
    exact shortPeak d (getShort d h (fun u => d.zb (canEq j.sound u)) e) j

theorem longPeak (d : Data Q a b) {n : One}
    (w : Red X (half Q a)) (v : Red n (long Q a)) (p : Red (fill n X) (call Q b)) : False := by
  rcases compareTarget d w (normalPref d.nq d.na) v p with ⟨m,f,mx⟩|⟨t,j,k⟩
  · exact mixedLong d mx
  cases j with
  | @app r s _ _ e l =>
    have g : Beta (fill r X) (dec Q) := by
      have q := (sr e.red (plug X)).sound
      have h := sbPlug (pref Q a) w.sound
      change Beta (fill (pref Q a) X) (fill (pref Q a) (half Q a)) at h
      rw [fillPref] at h
      exact q.trans (h.trans (kStep Q a).red.sound)
    have z : ¬Can (fill s X) := by
      intro c
      have u : Beta (fill s X) (call Q a) :=
        (sr l (plug X)).sound.trans (w.app w).sound
      exact d.za (canEq u c)
    exact noLater d g z k


theorem ordered (p : Path x y) (q : Path x z) : Path y z ∨ Path z y := by
  induction p with
  | refl => exact .inl q
  | step a h l =>
    cases q with
    | refl => exact .inr (.step a h)
    | step b r =>
      cases a.det b
      exact l r

theorem advance (d : Data Q a b)
    (j : Below X (call Q a)) (p : Path X Y) (k : Below Y (call Q b)) : False := by
  obtain ⟨m,v,rfl,h,t⟩ := leftShape j
  have v₀ : Red m (long Q a) := by
    have e : Red (lam m) (half Q a : Closed) := h.lam
    rw [halfEq] at e
    obtain ⟨_,g,f⟩ := Shorten.binder e
    cases T.lam.inj g
    exact f
  cases p with
  | refl =>
    cases k with
    | app _ u => exact halfNe d (t.sound.symm.trans u.sound)
  | step a₀ s =>
    cases a₀ with
    | root => exact longPeak d t v₀ (s.red.trans k.red)
    | left h => cases h

/-- Literal starts cannot both come from a single closed term. -/
theorem oneSource (d : Data Q a b) (p : Red X (call Q a)) (r : Red X (call Q b)) : False := by
  obtain ⟨_,q,e⟩ := factor p
  obtain ⟨_,s,g⟩ := factor r
  rcases ordered q s with h|h
  · exact advance d e h g
  · exact advance d.swap g h e

theorem closeCall (f : A → Closed) (Q a : Closed) :
    sub f (call Q a) = call Q a := by
  change sub f (U Q _ _) = _
  rw [USub,codeSub]
  rfl

theorem noPeak (d : Data Q a b) (p : Red x (call Q a)) (r : Red x (call Q b)) : False := by
  have e := sr p (fun _ => ident)
  have f := sr r (fun _ => ident)
  rw [closeCall] at e f
  exact oneSource d e f

#print axioms getShort
#print axioms mixedShort
#print axioms shortPeak
#print axioms mixedLong
#print axioms longPeak
#print axioms noPeak
end Geometry.Peaks


```
