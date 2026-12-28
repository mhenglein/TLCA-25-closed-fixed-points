# A late observation on two test operators · Lean input

28 December 2026 · [Reproduction](actions-replay.md)

[Argument](actions.md). The cover is supplied. The value in the final test is a single reading on a fresh variable under a binder. No decision procedure for the cover is used.

SHA-256 `5e524281ebe6f19339d85678693d74bf15684e2684beb5596c2101af9654e7a2`

```lean
import FrontierResearch.Size13Audit.Cycles
import FrontierResearch.DuplicationGroups.Chooser
import FrontierResearch.DuplicationGroups.Normal
import FrontierResearch.ZeroReturn.Sequence
import FrontierResearch.ClosedChoices.Mark
import FrontierResearch.DuplicationGroups.Views
import FrontierResearch.ClosedChoices.Peel
import FrontierResearch.Probes
import FrontierResearch.FiniteTemplates.Mask
import FrontierResearch.Probes
import FrontierResearch.OpenLabels.Wait
import FrontierResearch.ClosedChoices.Peel

namespace FrontierResearch.P28Action
open T Factor BohmSeed
open FiniteTemplates.Guard (guard guardRen guardSub parts)
open FiniteTemplates.Mask (Trace)
open Bohm (closedIn closedSub closedSelf)
open Injective (it itSub itCongr OneToOne)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {i j m n : Nat} {X Y Z H A B C D : Closed} {u v : Stages.Body}
abbrev Exp := T Unit
def f : Exp := var ()
def act (i : Nat) (u : Stages.Body) : Closed := lam (guard i ·ₗ u)
def atOp (t : Exp) (X : Closed) := sub (fun _ => X) t
variable {p q : Exp}

theorem app (p q : Exp) (X : Closed) :
    atOp (p ·ₗ q) X = atOp p X ·ₗ atOp q X := rfl
theorem red {x : Closed} (e : Red p q) : Red (atOp p x) (atOp q x) :=
  Probes.subRed _ e
theorem applied (u : Stages.Body) (X : Closed) :
    Beta (act i u ·ₗ X) (guard i ·ₗ sub (plug X) u) := by
  apply Beta.trans Beta.root
  rw [sub,guardSub]
  exact .refl

theorem lift {Y : Closed} (e : Red (atOp p (act i u)) Y) :
    ∃ r : Exp, Red p r ∧ Trace i () () () r (closedIn Y) := by
  have t := FiniteTemplates.Mask.subst
    (FiniteTemplates.Mask.self i () () () p) (s := var)
    (t := fun _ => closedIn (act i u)) rfl rfl rfl (by
      intro
      simp only [act,closedIn,ren,guardRen]
      exact .active)
  have w : Trace i () () () p (closedIn (atOp p (act i u))) := by
    unfold closedIn at t
    rw [subId,← renSub] at t
    exact t
  exact FiniteTemplates.Mask.lift w (e.map (f := ren (Empty.elim : Empty → Unit))
    (fun l => l.rename _))

theorem bare (x : Closed) : ¬ Beta (act i u) (guard j ·ₗ x) := by
  intro b
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  obtain ⟨_,rfl,_⟩ := Shorten.binder l
  obtain ⟨_,h,_⟩ := parts r
  cases h

theorem expose (e : Beta (atOp p (act i u)) (act i u ·ₗ X)) :
    (∃ q, Red p (f ·ₗ q)) ∨ (∃ q, Red p (guard i ·ₗ q)) := by
  have b := e.trans (applied _ _)
  obtain ⟨_,l,r⟩ := churchRosser.mp b
  obtain ⟨_,rfl,_⟩ := parts r
  obtain ⟨d,k,w⟩ := lift l
  unfold closedIn at w
  rw [ren,guardRen] at w
  rcases FiniteTemplates.Mask.origin w with h|⟨q,rfl⟩
  · cases h with
    | left | right => exact (bare _ ((red k).sound.symm.trans b)).elim
    | step => exact .inl ⟨_,k⟩
  exact .inr ⟨q,k⟩

#print axioms expose

def Plain (X : Closed) := ∀ i (p : Exp), Trace i () () () p (closedIn X) → p = closedIn X
theorem omegaPlain : Plain omegaTerm := by
  intro i p h
  change Trace i () () () p (Probes.loopZero : Exp) at h
  cases h with
  | app a b =>
    rw [FiniteTemplates.Mask.clean a (tagNormal _),FiniteTemplates.Mask.clean b (tagNormal _)]
    rfl
theorem identPlain : Plain ident := by
  intro _ _ h
  exact FiniteTemplates.Mask.clean h rfl

theorem atClosed (x y : Closed) : atOp (closedIn x) y = x := by
  rw [atOp,closedSub,closedSelf]
theorem base (e : Beta (atOp p (act i u)) X) (r : Rigid X) (a : Plain X) :
    Red p (closedIn X) := by
  obtain ⟨_,l,t⟩ := churchRosser.mp e
  cases r.eq t
  obtain ⟨_,g,s⟩ := lift l
  rwa [a _ _ s] at g
theorem diff (h : i ≠ j) (x y : Closed) : ¬ Beta (guard i ·ₗ x) (guard j ·ₗ y) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,_⟩ := parts l
  obtain ⟨_,a,_⟩ := parts r
  exact h (tagInj _ _ (T.app.inj (T.app.inj a).1).2)

theorem peel (d : i ≠ j) (e : Beta (atOp p (act i u)) (act i u ·ₗ X))
    (g : Beta (atOp p (act j v)) (act j v ·ₗ Y)) : ∃ q, Red p (f ·ₗ q) := by
  rcases expose e with a|⟨q,r⟩
  · exact a
  have b := (red r).sound.symm.trans (g.trans (applied _ _))
  simp only [atOp,sub,guardSub] at b
  exact (diff d _ _ b).elim

#print axioms omegaPlain
#print axioms peel

def EndPt (X : Closed) := Rigid X ∧ Plain X
theorem notHit (a : EndPt X) : ¬ Beta X (act i u ·ₗ Y) := by
  intro t
  obtain ⟨_,l,r⟩ := churchRosser.mp (t.trans (applied _ _))
  cases Rigid.eq a.1 l
  obtain ⟨_,rfl,_⟩ := parts r
  have wrong := a.2 i (var ()) (by
    simp only [closedIn,ren,guardRen]
    exact .done .left)
  cases wrong

theorem terminal (e : Beta (atOp p (act i u)) X) (a : EndPt X)
    (g : Beta (atOp p (act j v)) (act j v ·ₗ Y)) : False := by
  have b := (red (base e a.1 a.2)).sound.symm.trans g
  rw [atClosed] at b
  exact notHit a b

def Cancellable (A : Closed) (n : Nat) (X : Closed) :=
  ∀ k, k < n → ∀ w, Beta (A ·ₗ w) (A ·ₗ it A k X) → Beta w (it A k X)
theorem down (a : Cancellable A (n+1) X) : Cancellable A n X :=
  fun _ h => a _ (by omega)

theorem powers (d : i ≠ j) (a : EndPt X) (b : EndPt Y)
    (l : Cancellable (act i u) m X) (r : Cancellable (act j v) n Y)
    (e : Beta (atOp p (act i u)) (it (act i u) m X))
    (g : Beta (atOp p (act j v)) (it (act j v) n Y)) :
    m = n ∧ Beta X Y ∧ Red p (it f m (closedIn X)) := by
  induction m generalizing p n with
  | zero =>
    have t := base e a.1 a.2
    cases n with
    | zero =>
      have y := (red t).sound.symm.trans g
      rw [atClosed] at y
      exact ⟨rfl,y,t⟩
    | succ _ => exact (terminal e a g).elim
  | succ m ih =>
    cases n with
    | zero => exact (terminal g b e).elim
    | succ n =>
      obtain ⟨q,o⟩ := peel d e g
      have s := l m (by omega) (atOp q (act i u)) ((red o).sound.symm.trans e)
      have t := r n (by omega) (atOp q (act j v)) ((red o).sound.symm.trans g)
      obtain ⟨w,z,k⟩ := ih (down l) (down r) s t
      exact ⟨congrArg Nat.succ w,z,o.trans (Red.app .refl k)⟩

#print axioms powers

theorem allCancel (h : OneToOne A) (n : Nat) (X : Closed) : Cancellable A n X :=
  fun _ _ _ e => h _ _ e
theorem hitI : EndPt ident := ⟨normalRigid rfl,identPlain⟩
theorem hitO : EndPt omegaTerm := ⟨Bohm.omegaRigid,omegaPlain⟩

theorem trivial (x : Closed) (n : Nat) : Beta (it ident n x) x := by
  induction n with
  | zero => exact .refl
  | succ _ ih => exact (Beta.app .refl ih).trans .root

theorem erase (d : i ≠ j) (a : EndPt X) (b : EndPt Y)
    (l : OneToOne (act i u)) (r : OneToOne (act j v))
    (e : Beta (atOp p (act i u)) (it (act i u) m X))
    (g : Beta (atOp p (act j v)) (it (act j v) n Y)) :
    m = n ∧ Beta X Y ∧ Beta (atOp p ident) X := by
  obtain ⟨k,s,t⟩ := powers d a b (allCancel l _ _) (allCancel r _ _) e g
  refine ⟨k,s,(red t).sound.trans ?_⟩
  simp only [atOp,itSub,f,sub,closedSub,closedSelf]
  exact trivial _ _

def Probe (X : Closed) := X = ident ∨ X = omegaTerm
def Reads (A : Closed) (p : Exp) (X : Closed) :=
  ∃ n, Beta (atOp p A) (it A n X)

theorem anyHeight (d : i ≠ j) (a : Probe X)
    (l : OneToOne (act i u)) (r : OneToOne (act j v))
    (e : Reads (act i u) p X) (g : Reads (act j v) p X) : Beta (atOp p ident) X := by
  have b : EndPt X := by rcases a with rfl|rfl; exact hitI; exact hitO
  obtain ⟨_,e⟩ := e
  obtain ⟨_,g⟩ := g
  exact (erase d b b l r e g).2.2

#print axioms erase
#print axioms anyHeight

end FrontierResearch.P28Action

namespace FrontierResearch.P28Cover
open T Factor WeakHead
open Injective (it itSub itCongr)
open DuplicationGroups.Views (Pair Agree Dark darkSub)
open Bohm (closedIn closedSub closedSelf)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n p : T A} {r t : T B} {F X Y H J D : Closed} {i j : Nat}

def Active (m : T A) := ∀ n, Red m n →
  ∃ l r b, n = l ·ₗ r ∧ Red l (lam b)

theorem activeRed (h : Active m) (e : Red m n) : Active n :=
  fun _ r => h _ (e.trans r)

theorem moving (h : Active m) : ∃ n, Head m n := by
  obtain ⟨l,r,b,rfl,e⟩ := h _ .refl
  obtain ⟨_,p,a⟩ := WeakHead.factor e
  cases a with
  | lam _ =>
    cases p with
    | refl => exact ⟨_,.root⟩
    | step g _ => exact ⟨_,.left g⟩

theorem always (h : Active m) (s : A → T B) (a : Path (sub s m) r) :
    ∃ t, Head r t := by
  generalize e : sub s m = x at a
  induction a generalizing m with
  | refl =>
    obtain ⟨_,q⟩ := moving h
    exact e ▸ (show ∃ y, Head (sub s m) y from ⟨_,Canonical.headSub q s⟩)
  | step g _ ih =>
    cases e
    obtain ⟨_,q⟩ := moving h
    exact ih (activeRed h (.step q.par .refl)) ((Canonical.headSub q s).det g)

theorem belowStep (h : Head m n) (e : Below m p) : ∃ q, Head p q := by
  induction h generalizing p with
  | root =>
    cases e with
    | app a _ =>
      cases a with | lam _ => exact ⟨_,.root⟩
  | left _ ih =>
    cases e with
    | app a _ =>
      obtain ⟨_,k⟩ := ih a
      exact ⟨_,.left k⟩

theorem clash {x : A} (h : Head m n) (a : BohmView.Head x m) : False := by
  induction h with
  | root => cases a with | app b => cases b
  | left _ ih => cases a with | app b => exact ih b

theorem dark (h : Active m) : Dark m := by
  intro B s t a
  obtain ⟨_,k,d⟩ := WeakHead.factor a
  obtain ⟨_,l⟩ := always h s k
  obtain ⟨_,g⟩ := belowStep l d
  exact ⟨(by rintro _ rfl; cases g),fun _ => clash g⟩

#print axioms dark

inductive Shield : {A : Type} → A → T A → Prop where
  | hidden {A : Type} {x : A} {m : T A} : Dark m → Shield x m
  | other {A : Type} {x y : A} : y ≠ x → Shield x (var y)
  | app {A : Type} {x : A} {l r : T A} : Shield x l → Shield x r → Shield x (l ·ₗ r)
  | lam {A : Type} {x : A} {b : T (Option A)} : Shield (some x) b → Shield x (lam b)

theorem noDifference {x : A} (h : Shield x m) (s t : A → T B)
    (e : ∀ y, y ≠ x → s y = t y) : Pair (sub s m) (sub t m) := by
  induction h generalizing B with
  | hidden k => exact .hide (darkSub k _) (darkSub k _)
  | other d =>
    rw [sub,sub,e _ d]
    exact DuplicationGroups.Views.self _
  | app _ _ l r => exact .app (l _ _ e) (r _ _ e)
  | lam _ ih =>
    apply Pair.lam
    apply ih
    rintro (_|z) a
    · rfl
    simp only [up,e z (fun p => a (congrArg _ p))]

def Covered (F : Closed) (n : Nat) :=
  ∃ m, Beta (it (closedIn F) n (var ())) m ∧ Shield () m

theorem blind (h : Covered F i) (x y : Closed) :
    Agree (it F i x) (it F i y) := by
  obtain ⟨m,e,d⟩ := h
  have special (z : Closed) : Beta (it F i z) (sub (fun _ => z) m) := by
    have a := DuplicationGroups.Context.applySub e (fun _ => z)
    simp only [itSub,closedSub,closedSelf,sub] at a
    exact a
  exact .trans (.beta (special x)) (.trans
    (.pair (noDifference d _ _ (by rintro ⟨⟩ a; exact (a rfl).elim))) (.beta (special y).symm))

theorem copies (F : Closed) (n : Nat) (a : Agree X Y) : Agree (it F n X) (it F n Y) := by
  induction n with
  | zero => exact a
  | succ _ ih => exact DuplicationGroups.Views.apply (.beta .refl) ih

theorem later (h : Covered F i) (b : i ≤ j) (x y : Closed) :
    Agree (it F j x) (it F j y) := by
  rw [show j = i + (j-i) by omega,Injective.itAdd,Injective.itAdd]
  exact copies F _ (blind h x y)

#print axioms later

theorem after (h : Covered F i) (b : i ≤ j) (D x y : Closed) :
    Agree (D ·ₗ it F j x) (D ·ₗ it F j y) :=
  DuplicationGroups.Views.apply (.beta .refl) (later h b x y)

theorem nf (h : Covered F i) (b : i ≤ j) (a : normal X = true)
    (e : Beta (D ·ₗ it F j Y) X) (w : Closed) : Beta (D ·ₗ it F j w) X :=
  DuplicationGroups.Views.normal ((after h b D w Y).trans (.beta e)) a

def Separates (F : Closed) (j : Nat) :=
  ∃ D x y : Closed, ¬ Agree (D ·ₗ it F j x) (D ·ₗ it F j y)

def Traces (F : Closed) := ∀ i, ∃ j, i ≤ j ∧ Separates F j

theorem uncovered (s : Traces F) (i : Nat) : ¬ Covered F i := by
  intro h
  obtain ⟨_,u,D,x,y,r⟩ := s i
  exact r (after h u D x y)

theorem probes (e : Beta (D ·ₗ it F j X) omegaTerm)
    (b : Beta (D ·ₗ it F j Y) ident) : Separates F j := by
  refine ⟨D,X,Y,fun d => Probes.omegaNotI (e.symm.trans ?_)⟩
  exact DuplicationGroups.Views.normal (d.trans (.beta b)) rfl

#print axioms nf
#print axioms probes
#print axioms uncovered

open P28Action (act EndPt Reads atOp powers)
variable {U V : Closed} {z : T Unit}

/-- The two tests may vary from one source to the next. -/
def Row (D x y : Closed) :=
  ∃ (a b m n : Nat) (u v : Stages.Body), a ≠ b ∧ EndPt y ∧
    P28Action.Cancellable (act a u) m y ∧ P28Action.Cancellable (act b v) n y ∧
    Beta (D ·ₗ act a u ·ₗ x) (it (act a u) m y) ∧ Beta (D ·ₗ act b v ·ₗ x) (it (act b v) n y)

def openD (D x : Closed) : T Unit := closedIn D ·ₗ var () ·ₗ closedIn x

theorem closeD (D t x : Closed) : atOp (openD D x) t = D ·ₗ t ·ₗ x := by
  simp only [openD,atOp,sub,closedSub,closedSelf]

theorem eraseRow (h : Row D X Y) : Beta (D ·ₗ ident ·ₗ X) Y := by
  obtain ⟨a,b,m,n,u,v,d,k,l,r,e,g⟩ := h
  rw [← closeD] at e g ⊢
  obtain ⟨_,_,p⟩ := powers d k k l r e g
  refine (P28Action.red p).sound.trans ?_
  simp only [atOp,itSub,P28Action.f,sub,closedSub,closedSelf]
  exact P28Action.trivial _ _

theorem rowTest (e : Row D (it F j X) U) (t : Row D (it F j Y) V) (w : ¬ Agree U V) :
    Separates F j :=
  ⟨D ·ₗ ident,X,Y,fun d => w (.trans (.beta (eraseRow e).symm)
    (d.trans (.beta (eraseRow t))))⟩

theorem rowNF (e : Row D (it F j X) U) (t : Row D (it F j Y) V)
    (b : normal V = true) (w : ¬ Beta U V) : Separates F j :=
  rowTest e t (fun d => w (DuplicationGroups.Views.normal d b))

def Four (F : Closed) (j : Nat) :=
  ∃ D x y, Row D (it F j x) omegaTerm ∧ Row D (it F j y) ident

theorem fourTest (s : ∀ i, ∃ j, i ≤ j ∧ Four F j) (i : Nat) : ¬ Covered F i := by
  apply uncovered _ i
  intro k
  obtain ⟨j,b,_,_,_,e,t⟩ := s k
  exact ⟨j,b,rowNF e t rfl Probes.omegaNotI⟩

#print axioms eraseRow
#print axioms rowTest
#print axioms fourTest

open FrontierResearch.Injective (box subBox fstBox sndBox fst snd)
open DuplicationGroups.Views (reverse)
variable {m n : Nat}
def pairUp (b : Closed) := lam (box (ren some b) (var none))

theorem pairAction (b x : Closed) : Beta (pairUp b ·ₗ x) (box b x) := by
  apply Beta.trans Beta.root
  rw [subBox,cancel]
  exact .refl

theorem transport {p q l r : Closed} (u : Beta p l) (v : Beta q r) (a : Agree p q) :
    Agree l r := .trans (.beta u.symm) (a.trans (.beta v))

theorem erasePair (a : Agree (pairUp D ·ₗ X) (pairUp D ·ₗ Y)) : Agree X Y := by
  have b := transport (pairAction _ _) (pairAction _ _) a
  exact transport (sndBox D X) (sndBox D Y) (DuplicationGroups.Views.apply b (.beta .refl))

theorem firstPair (a : Agree X (pairUp D ·ₗ Y)) : Agree (fst X) D :=
  (DuplicationGroups.Views.apply a (.beta .refl)).trans
    (.beta ((Beta.app (pairAction _ _) .refl).trans (fstBox _ _)))

theorem noExtra (h : ∀ b, Agree X (pairUp b ·ₗ it (pairUp b) n Y)) : False := by
  have l := firstPair (h omegaTerm)
  have r := firstPair (h ident)
  exact Probes.omegaNotI (DuplicationGroups.Views.normal ((reverse l).trans r) rfl)

theorem sizes (h : ∀ b, Agree (it (pairUp b) m X) (it (pairUp b) n Y)) :
    m = n ∧ Agree X Y := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,h ident⟩
    | succ n => exact (noExtra (n := n) (X := X) (Y := Y) h).elim
  | succ m ih =>
    cases n with
    | zero => exact (noExtra (n := m) (X := Y) (Y := X) (fun b => reverse (h b))).elim
    | succ n =>
      obtain ⟨e,d⟩ := ih (n := n) (fun b => erasePair (h b))
      exact ⟨congrArg _ e,d⟩

def Print (D x : Closed) (n : Nat) (y : Closed) :=
  ∃ (a b : Nat) (u v : Stages.Body), a ≠ b ∧ EndPt y ∧
    P28Action.Cancellable (act a u) n y ∧ P28Action.Cancellable (act b v) n y ∧
    Beta (D ·ₗ act a u ·ₗ x) (it (act a u) n y) ∧ Beta (D ·ₗ act b v ·ₗ x) (it (act b v) n y)

theorem change (h : Print D X n Y) (T : Closed) : Beta (D ·ₗ T ·ₗ X) (it T n Y) := by
  obtain ⟨a,b,u,v,d,k,l,r,e,g⟩ := h
  rw [← closeD] at e g ⊢
  obtain ⟨_,_,p⟩ := powers d k k l r e g
  refine (P28Action.red p).sound.trans ?_
  simp only [atOp,itSub,P28Action.f,sub,closedSub,closedSelf]
  exact .refl

theorem uniform (h : Covered F i) (b : i ≤ j)
    (e : Print D (it F j X) m U) (t : Print D (it F j Y) n V) : m = n ∧ Agree U V := by
  apply sizes
  intro c
  exact transport (change e (pairUp c)) (change t (pairUp c))
    (after h b (D ·ₗ pairUp c) _ _)

#print axioms sizes
#print axioms change
#print axioms uniform

end FrontierResearch.P28Cover

namespace FrontierResearch.P28Clean
open T Factor BohmSeed
open Bohm (closedIn closedSub closedSelf)
open DuplicationGroups.Views (Dark Pair Agree)
open DuplicationGroups.Chooser (loop chain half shape curry)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n p q : T A} {x : A} {i j : Nat} {X Y S H D : Closed}

def Spotless (m : T A) := ∀ n, Pair m n → m = n
def Clear (m : T A) := ∀ n, Red m n → ∃ p, Red n p ∧ Spotless p

theorem norm (a : normal m = true) : Spotless m := by
  intro n g
  induction g with
  | hide b => exact (DuplicationGroups.Normal.hiddenNF b .refl a).elim
  | var => rfl
  | lam _ ih => exact congrArg _ (ih a)
  | app _ _ ih jh =>
    simp only [normal,Bool.and_eq_true] at a
    rw [ih a.1.2,jh a.2]

theorem Spotless.lam {b : T (Option A)} (h : Spotless b) : Spotless (lam b) := by
  intro n g
  cases g with
  | hide a => exact ((DuplicationGroups.Views.current a).1 _ rfl).elim
  | lam t => exact congrArg _ (h _ t)

theorem Spotless.ap (a : Spotless m) (b : Spotless n) (t : ¬ Dark (m ·ₗ n)) :
    Spotless (m ·ₗ n) := by
  intro k g
  cases g with
  | hide d => exact (t d).elim
  | app u v => rw [a _ u,b _ v]

theorem exposed (e : Red m (var x ·ₗ n)) : ¬ Dark m :=
  fun h => (DuplicationGroups.Views.current (DuplicationGroups.Views.darker h e)).2 _ (.app .var)

theorem pureChain (f : A) (i : Nat) : Spotless (chain f i) := by
  induction i with
  | zero =>
    exact Spotless.ap (m := half f) (n := half f) (norm rfl) (norm rfl)
      (exposed (x := f) (n := loop f) (.step (Par.root (.refl _) (.refl _)) .refl))
  | succ i ih =>
    exact Spotless.ap (m := var f) (norm rfl) ih (exposed .refl)

theorem pureLoop (f : A) : Clear (loop f) := by
  intro _ e
  obtain ⟨k,rfl⟩ := shape e
  exact ⟨_,.refl,pureChain f k⟩

theorem pureCurry : Clear curry := by
  intro _ e
  obtain ⟨_,rfl,u⟩ := Shorten.binder e
  obtain ⟨k,rfl⟩ := shape u
  exact ⟨_,.refl,(pureChain _ k).lam⟩

theorem simulate (d : Pair m n) (e : Red m p) : ∃ q, Red n q ∧ Pair p q := by
  induction e generalizing n with
  | refl => exact ⟨_,.refl,d⟩
  | step a _ ih =>
    obtain ⟨_,t,w⟩ := DuplicationGroups.Views.simulate a d
    obtain ⟨_,u,v⟩ := ih w
    exact ⟨_,.step t u,v⟩

theorem Clear.move (c : Clear m) (e : Beta m n) : Clear n := by
  intro _ g
  obtain ⟨_,l,r⟩ := churchRosser.mp (e.trans g.sound)
  obtain ⟨_,t,w⟩ := c _ l
  exact ⟨_,r.trans t,w⟩

theorem exactValue (c : Clear m) (h : Agree m n) : Beta m n := by
  induction h with
  | beta a => exact a
  | pair a =>
    obtain ⟨_,r,w⟩ := c _ .refl
    obtain ⟨_,t,l⟩ := simulate a r
    cases w _ l
    exact r.sound.trans t.sound.symm
  | trans _ _ ih jh =>
    have b := ih c
    exact b.trans (jh (c.move b))

#print axioms exactValue
#print axioms pureCurry

def long (f : A) := lam (var (some f) ·ₗ var none)
inductive E : {A : Type} → A → T A → T A → Prop where
  | front {A : Type} (f : A) : E f (var f) (long f)
  | leaf {A : Type} (f y : A) : E f (var y) (var y)
  | ap {A : Type} {f : A} {m n p q : T A} : E f m n → E f p q → E f (m ·ₗ p) (n ·ₗ q)
  | abs {A : Type} {f : A} {m n : T (Option A)} :
      E (some f) m n → E f (lam m) (lam n)

theorem E.identical (x : A) (m : T A) : E x m m := by
  induction m with
  | var => exact .leaf _ _
  | app _ _ ih jh => exact .ap (ih _) (jh _)
  | lam _ ih => exact .abs (ih _)

theorem E.rename (d : E x m n) (r : A → B) : E (r x) (ren r m) (ren r n) := by
  induction d generalizing B with
  | front => exact .front _
  | leaf => exact .leaf _ _
  | ap _ _ ih jh => exact .ap (ih r) (jh r)
  | abs _ ih => exact .abs (ih (Option.map r))

theorem E.subst (d : E x m n) {s t : A → T B} {y : B} (e : s x = var y)
    (a : ∀ i, E y (s i) (t i)) (b : t x = var y) : E y (sub s m) (sub t n) := by
  induction d generalizing B with
  | front =>
    simp only [long,sub,up,e,b,ren]
    exact .front _
  | leaf => exact a _
  | ap _ _ ih jh => exact .ap (ih e a b) (jh e a b)
  | abs _ ih =>
    apply E.abs
    apply ih
    · rw [up,e]; rfl
    · rintro (_|i)
      · exact .leaf _ _
      · exact (a i).rename some
    · rw [up,b]; rfl

theorem E.pull (d : E x m n) (r : Par n p) : ∃ t, Par m t ∧ E x t p := by
  induction r with
  | var => exact ⟨_,.refl _,d⟩
  | lam a ih =>
    cases d with
    | front =>
      cases a with
      | app l r => cases l; cases r; exact ⟨_,.refl _,.front _⟩
    | abs e =>
      obtain ⟨_,w,z⟩ := ih e
      exact ⟨_,.lam w,.abs z⟩
  | app _ _ ih jh =>
    cases d with
    | ap e g =>
      obtain ⟨_,w,z⟩ := ih e
      obtain ⟨_,t,h⟩ := jh g
      exact ⟨_,.app w t,.ap z h⟩
  | root a _ ih jh =>
    cases d with
    | ap e g =>
      obtain ⟨_,t,h⟩ := jh g
      cases e with
      | front =>
        cases a with
        | app l r => cases l; cases r; exact ⟨_,.app (.refl _) t,.ap (.leaf _ _) h⟩
      | abs u =>
        obtain ⟨_,w,z⟩ := ih u
        refine ⟨_,.root w t,z.subst rfl ?_ rfl⟩
        rintro (_|i)
        · exact h
        · exact .leaf _ _

theorem E.pullMany (d : E x m n) (r : Red n p) : ∃ t, Red m t ∧ E x t p := by
  induction r generalizing m with
  | refl => exact ⟨_,.refl,d⟩
  | step a _ ih =>
    obtain ⟨_,u,f⟩ := d.pull a
    obtain ⟨_,w,g⟩ := ih f
    exact ⟨_,.step u w,g⟩

#print axioms E.pullMany

def Short (x : A) (n : T A) := ∀ m, E x m n → m = n

theorem leafShort (x y : A) : Short x (var y) := by
  intro _ e
  cases e
  rfl

theorem Short.app (a : Short x m) (b : Short x n) : Short x (m ·ₗ n) := by
  intro _ e
  cases e with
  | ap u v => rw [a _ u,b _ v]

theorem Short.lam {b : T (Option A)} (a : Short (some x) b) (t : T.lam b ≠ long x) :
    Short x (T.lam b) := by
  intro _ e
  cases e with
  | front => exact (t rfl).elim
  | abs u => exact congrArg _ (a _ u)

theorem halfShort (f : A) : Short f (half f) :=
  ((leafShort _ _).app ((leafShort _ _).app (leafShort _ _))).lam (by intro h; cases h)
theorem chainShort (f : A) (i : Nat) : Short f (chain f i) := by
  induction i with
  | zero => exact (halfShort _).app (halfShort _)
  | succ _ ih => exact (leafShort _ _).app ih

abbrev Body := T (Option Empty)
def useLong (Y : Closed) : Body := ren some Y ·ₗ long none
def useVar (Y : Closed) : Body := ren some Y ·ₗ var none

theorem shortRead {d : Body} (e : Beta (useLong Y) d)
    (a : ∀ q, Red d q → ∃ t, Red q t ∧ Short none t) : Beta (useVar Y) d := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨t,w,z⟩ := a _ r
  have v : E none (useVar Y) (useLong Y) := .ap (.identical _ _) (.front _)
  obtain ⟨_,j,k⟩ := v.pullMany (l.trans w)
  cases z _ k
  exact j.sound.trans (r.trans w).sound.symm

theorem curryRead (h : Beta (useLong Y) (loop none)) : Beta (useVar Y) (loop none) := by
  apply shortRead h
  intro _ r
  obtain ⟨j,rfl⟩ := shape r
  exact ⟨_,.refl,chainShort _ j⟩

#print axioms shortRead
#print axioms curryRead

def Away (d : Body) :=
  ∀ t, Red d t → ∃ t', Red t t' ∧ ∀ z, t' ≠ z ·ₗ var none

theorem readBinder {d : Body} (e : Beta (useVar Y) d) (a : Away d) : Beta Y (lam d) := by
  by_cases k : ∃ t, Red Y (lam t)
  · obtain ⟨t,h⟩ := k
    have q : Beta (useVar Y) (useVar (lam t)) := .app (weaken h.sound some) .refl
    exact h.sound.trans (.lam ((q.trans (ClosedChoices.Mark.underBinder t)).symm.trans e))
  have g : Address.Inert Y := fun t h => k ⟨t,h⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,v,w⟩ := a _ r
  obtain ⟨z,_,p,_,_,t⟩ := ClosedChoices.Orbit.separate (Address.inertRen g some) (l.trans v)
  have f : Rigid (var none : Body) := normalRigid rfl
  rw [Rigid.eq f t] at p
  exact (w z p).elim

theorem curryAway : Away (loop none) := by
  intro t h
  obtain ⟨i,rfl⟩ := shape h
  obtain ⟨_,_,p,r⟩ := DuplicationGroups.Chooser.chainApp (none : Option Empty) i
  exact ⟨_,.refl,fun _ e => r (T.app.inj (p.symm.trans e)).2⟩

theorem operator (e : Beta (useLong Y) (loop none)) : Beta Y curry :=
  readBinder (curryRead e) curryAway

#print axioms readBinder
#print axioms operator

open P28Cover (Covered later)
open FrontierResearch.Injective (it itSub itCongr)
open DuplicationGroups.Views (apply reverse)
variable {F : Closed}

theorem freeze (a : Covered H i) (b : i ≤ j) (c : Clear Y)
    (e : Beta (D ·ₗ it H j X) Y) (z : Closed) : Beta (D ·ₗ it H j z) Y :=
  (exactValue c (.trans (.beta e.symm) (P28Cover.after a b D X z))).symm

theorem once (a : Covered H i) (b : i ≤ j) (c : Clear Y)
    (e : Beta (it H j X) Y) (z : Closed) : Beta (it H j z) Y :=
  (exactValue c (.trans (.beta e.symm) (later a b X z))).symm

theorem stay {F : Closed} (h : Fixed F X) (k : Nat) : Beta (it F k X) X := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans h

theorem sole (a : Covered H i) (b : i ≤ j) (c : Clear Y)
    (e : Beta (it H j X) Y) (z : Closed) (r : Fixed H z) : Beta z Y :=
  (stay r j).symm.trans (once a b c e z)

theorem atCurry (a : Covered H i) (b : i ≤ j)
    (e : Beta (useLong (it H j X)) (loop none)) :
    (∀ z : Closed, Beta (it H j z) curry) ∧ (∀ z : Closed, Fixed H z → Beta z curry) :=
  ⟨once a b pureCurry (operator e),sole a b pureCurry (operator e)⟩

theorem observer (a : Covered H i) (b : i ≤ j)
    (e : Beta (useLong (D ·ₗ it H j X)) (loop none)) (z : Closed) :
    Beta (D ·ₗ it H j z) curry :=
  freeze a b pureCurry (operator e) z

#print axioms once
#print axioms sole
#print axioms atCurry
#print axioms observer

theorem blindOpen (a : Covered H i) (x y : T A) :
    Agree (it (closedIn H) i x) (it (closedIn H) i y) := by
  obtain ⟨m,e,d⟩ := a
  have special (z : T A) :
      Beta (it (closedIn H) i z) (sub (fun _ => z) m) := by
    have r := DuplicationGroups.Context.applySub e (fun _ => z)
    simp only [itSub,closedSub,sub] at r
    exact r
  exact .trans (.beta (special x)) (.trans
    (.pair (P28Cover.noDifference d _ _ (by rintro ⟨⟩ h; exact (h rfl).elim))) (.beta (special y).symm))

theorem laterOpen (a : Covered H i) (b : i ≤ j) (x y : T A) :
    Agree (it (closedIn H) j x) (it (closedIn H) j y) := by
  induction b with
  | refl => exact blindOpen a _ _
  | step _ ih => exact DuplicationGroups.Views.apply (.beta .refl) ih

theorem renIt (F X : Closed) (n : Nat) :
    (closedIn (it F n X) : T A) = it (closedIn F) n (closedIn X) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (app (closedIn F)) ih

theorem openFinal (a : Covered H i) (b : i ≤ j) (e : Beta (it H j X) Y)
    (c : Clear (closedIn Y : T A)) (z : T A) : Beta (it (closedIn H) j z) (closedIn Y) := by
  have w : Beta (closedIn (it H j X) : T A) (closedIn Y) := weaken e Empty.elim
  rw [renIt] at w
  exact (exactValue c (.trans (.beta w.symm) (laterOpen a b _ z))).symm

theorem curryOpen : Clear (closedIn curry : T A) := by
  change Clear (lam (loop (none : Option A)))
  intro _ e
  obtain ⟨_,rfl,u⟩ := Shorten.binder e
  obtain ⟨k,rfl⟩ := shape u
  exact ⟨_,.refl,(pureChain _ k).lam⟩

theorem fully (a : Covered H i) (b : i ≤ j)
    (e : Beta (useLong (it H j X)) (loop none)) (z : T A) :
    Beta (it (closedIn H) j z) (closedIn curry) :=
  openFinal a b (operator e) curryOpen z

#print axioms openFinal
#print axioms fully

def Seen (m : T A) := ∃ n, Red m n ∧ ((∃ b, n = lam b) ∨ ∃ h, BohmView.Head h n)
inductive Lit : {A : Type} → T A → Prop where
  | nf {A : Type} {m : T A} : normal m = true → Lit m
  | ap {A : Type} {m n : T A} : Lit m → Lit n → Seen (m ·ₗ n) → Lit (m ·ₗ n)
  | abs {A : Type} {m : T (Option A)} : Lit m → Lit (lam m)

theorem E.head {y : A} (e : E x m n) (h : BohmView.Head y n) : BohmView.Head y m := by
  induction h generalizing m with
  | var => cases e; exact .var
  | app _ ih =>
    cases e with
    | ap l _ => exact .app (ih l)

theorem E.visible (e : E x m n) (s : Seen n) : ¬ Dark m := by
  intro d
  obtain ⟨_,r,h⟩ := s
  obtain ⟨_,u,w⟩ := e.pullMany r
  have a := DuplicationGroups.Views.current (DuplicationGroups.Views.darker d u)
  rcases h with ⟨b,rfl⟩ | ⟨y,h⟩
  · cases w with
    | front => exact a.2 _ .var
    | abs _ => exact a.1 _ rfl
  · exact a.2 y (w.head h)

theorem E.noLam (e : E x m n) (h : (!absHead n) = true) : (!absHead m) = true := by
  cases e <;> first | rfl | exact h

theorem E.normBack (e : E x m n) (h : normal n = true) : normal m = true := by
  induction e with
  | front | leaf => rfl
  | abs _ ih => exact ih h
  | ap u _ ih jh =>
    simp only [normal,Bool.and_eq_true] at h ⊢
    exact ⟨⟨u.noLam h.1.1,ih h.1.2⟩,jh h.2⟩

theorem Lit.read (h : Lit n) (e : E x m n) : Spotless m := by
  induction h with
  | nf a => exact norm (e.normBack a)
  | abs _ ih =>
    cases e with
    | front => exact norm rfl
    | abs u => exact (ih u).lam
  | ap _ _ s ih jh =>
    have w := e.visible s
    cases e with
    | ap u v => exact (ih u).ap (jh v) w

def Often (n : T A) := ∀ p, Red n p → ∃ q, Red p q ∧ Lit q

theorem Often.move (h : Often n) (w : Beta n m) : Often m := by
  intro p t
  obtain ⟨_,a,b⟩ := churchRosser.mp (w.trans t.sound)
  obtain ⟨_,r,e⟩ := h _ a
  exact ⟨_,b.trans r,e⟩

theorem Often.clear (h : Often n) (x : A) : Clear n := by
  intro q w
  obtain ⟨_,u,v⟩ := h _ w
  exact ⟨_,u,v.read (E.identical x _)⟩

#print axioms Lit.read

theorem E.every {s t : A → T B} {y : B} (m : T A)
    (e : ∀ i, E y (s i) (t i)) : E y (sub s m) (sub t m) := by
  induction m generalizing B with
  | var i => exact e i
  | app _ _ ih jh => exact .ap (ih e) (jh e)
  | lam _ ih =>
    apply E.abs
    apply ih
    rintro (_|a)
    · exact .leaf _ _
    · exact (e a).rename some

theorem clearBefore {s : A → T A} (h : Often (sub s m))
    (e : ∀ i, E x (var i) (s i)) : Clear m := by
  intro u r
  have a := Probes.subRed s r
  obtain ⟨_,j,k⟩ := h _ a
  have b := E.every (s := var) (t := s) u e
  rw [subId] at b
  obtain ⟨_,g,f⟩ := b.pullMany j
  exact ⟨_,g,k.read f⟩

theorem openClear (h : Often (useLong Y)) : Clear (useVar Y) := by
  apply clearBefore (s := fun _ => long none) (x := none)
  · rw [useVar,sub,subRen]
    have w : (fun a : Empty => (long none : Body)) = fun a => var (some a) := by
      funext a
      cases a
    rw [w,←renAsSub]
    exact h
  rintro (_|a)
  · exact .front _
  cases a

theorem Spotless.left (h : Spotless (m ·ₗ n)) : Spotless m := by
  intro u r
  exact (T.app.inj (h _ (.app r (DuplicationGroups.Views.self _)))).1

theorem Spotless.peel {Z : Closed} (h : Spotless (ren some Z)) : Spotless Z := by
  intro W e
  have t := h _ (DuplicationGroups.Views.renamed e some)
  have a := congrArg (sub (plug ident)) t
  rwa [cancel,cancel] at a

theorem returnClear (h : Clear (useVar Y)) : Clear Y := by
  by_cases k : ∃ t, Red Y (lam t)
  · obtain ⟨_,p⟩ := k
    have d := h.move (Generator.openRed p).sound
    apply Clear.move _ p.sound.symm
    intro _ a
    obtain ⟨_,rfl,u⟩ := Shorten.binder a
    obtain ⟨_,w,z⟩ := d _ u
    exact ⟨_,.lam w,z.lam⟩
  have g : Address.Inert Y := fun t e => k ⟨t,e⟩
  intro v r
  obtain ⟨_,t,w⟩ := h _ (Red.app (Generator.renameRed r some) .refl)
  obtain ⟨_,_,p,_,u,_⟩ := ClosedChoices.Orbit.separate
    (Address.inertRen (fun _ q => g _ (r.trans q)) some) t
  rw [p] at w
  obtain ⟨_,l,e⟩ := Recurrence.unrename _ u
  rw [e] at w
  exact ⟨_,l,w.left.peel⟩

theorem observeClear (h : Often (useLong Y)) : Clear Y := returnClear (openClear h)

#print axioms observeClear

open FrontierResearch.FastestPoint.Development (dev)
def Round (f : A) (p q : T A) := Red (dev (p ·ₗ q)) (var f ·ₗ (p ·ₗ q))

theorem Round.often {f : A} (h : Round f p q) (l : normal p = true)
    (r : normal q = true) : Often (p ·ₗ q) := by
  let c := fun j => it (var f) j (p ·ₗ q)
  have a (k : Nat) : Red (dev (c k)) (c (k+1)) := by
    induction k with
    | zero => exact h
    | succ k ih => exact Red.app .refl ih
  intro u g
  obtain ⟨k,w⟩ := Size13Audit.Cycles.cofinal c a g
  refine ⟨_,w,?_⟩
  clear w
  induction k with
  | zero =>
    have t : Red (p ·ₗ q) (var f ·ₗ (p ·ₗ q)) :=
      .step (FastestPoint.Development.all _) h
    exact .ap (.nf l) (.nf r) ⟨_,t,.inr ⟨f,.app .var⟩⟩
  | succ k ih => exact .ap (.nf rfl) ih ⟨_,.refl,.inr ⟨f,.app .var⟩⟩

theorem onProbe (a : Covered H i) (b : i ≤ j) (c : Often (useLong (D ·ₗ it H j X)))
    (z : Closed) : Beta (D ·ₗ it H j z) (D ·ₗ it H j X) :=
  freeze a b (observeClear c) .refl z

theorem onRound {p q : Body} (a : Covered H i) (b : i ≤ j)
    (h : Round none p q) (l : normal p = true) (r : normal q = true)
    (e : Beta (useLong (D ·ₗ it H j X)) (p ·ₗ q)) (z : Closed) :
    Beta (D ·ₗ it H j z) (D ·ₗ it H j X) :=
  onProbe a b ((h.often l r).move e.symm) z

#print axioms Round.often
#print axioms onRound

open DuplicationGroups.Views (self darkSub)
open Recurrence (nodes)

theorem darkApp (d : Dark m) (n : T A) : Dark (m ·ₗ n) := by
  intro B s t h
  have a : Address.Inert (sub s m) := fun _ g => (d s g).1 _ rfl
  obtain ⟨_,_,rfl,_,u,_⟩ := ClosedChoices.Orbit.separate a h
  constructor
  · intro b e
    cases e
  · intro z e
    cases e with
    | app w => exact (d s u).2 _ w

theorem Spotless.lit (h : Spotless m) : ¬ Dark m := by
  intro d
  have e := congrArg nodes (h _ (.hide d (darkApp d m)))
  rw [nodes] at e
  omega

theorem Spotless.rename (h : Spotless m) (f : A → B) (s : B → T A)
    (e : ∀ a, s (f a) = var a) : Spotless (ren f m) := by
  induction m generalizing B with
  | var => exact norm rfl
  | app m n ih jh =>
    have w : Spotless n := fun _ r => (T.app.inj (h _ (.app (self _) r))).2
    refine (ih h.left f s e).ap (jh w f s e) ?_
    intro z
    have d : Dark (sub s (ren f (m ·ₗ n))) := darkSub z s
    rw [subRen] at d
    have k : (fun a => s (f a)) = var := funext e
    rw [k,subId] at d
    exact h.lit d
  | lam m ih =>
    have w : Spotless m := fun _ r => T.lam.inj (h _ (.lam r))
    apply Spotless.lam
    apply ih w _ (up s)
    rintro (_|a)
    · rfl
    simp only [Option.map,up,e,ren]

theorem Clear.lift (a : Clear Y) : Clear (closedIn Y : T A) := by
  intro _ r
  obtain ⟨_,v,rfl⟩ := Recurrence.unrename _ r
  obtain ⟨_,h,t⟩ := a _ v
  exact ⟨_,Generator.renameRed h _,t.rename _ (fun _ => ident) (fun u => nomatch u)⟩

theorem unbound (a : Covered H i) (b : i ≤ j) (c : Clear Y)
    (e : Beta (D ·ₗ it H j X) Y) (z : T A) :
    Beta (closedIn D ·ₗ it (closedIn H) j z) (closedIn Y) := by
  have w : Beta ((closedIn D : T A) ·ₗ closedIn (it H j X)) (closedIn Y) :=
    weaken e Empty.elim
  rw [renIt] at w
  exact (exactValue c.lift (.trans (.beta w.symm)
    (DuplicationGroups.Views.apply (.beta .refl) (laterOpen a b _ z)))).symm

theorem openOnProbe (a : Covered H i) (b : i ≤ j) (c : Often (useLong (D ·ₗ it H j X)))
    (z : T A) : Beta (closedIn D ·ₗ it (closedIn H) j z) (closedIn (D ·ₗ it H j X)) :=
  unbound a b (observeClear c) .refl z

#print axioms Clear.lift
#print axioms openOnProbe

end FrontierResearch.P28Clean
```
