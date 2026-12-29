# An observed history determines the whole program · Lean input

28 December 2026 · [Reproduction](visible-replay.md)

[Argument](visible.md). Includes the late observer lemmas and list comparison with the changed definition of Display. The new implications start at matchAt. No root-cover existence or interpreter correctness axiom is added.

SHA-256 `e778ce4a0ff60368b467b733c7bc77bf4eb76b765af06de1a94685ad96ae32d0`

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
import FrontierResearch.OpenLabels.Wait
import FrontierResearch.FiniteTemplates.Program
import FrontierResearch.FixedTraces.Shell
import FrontierResearch.FixedTraces.Select
import FrontierResearch.FiniteTemplates.Guard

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

namespace FrontierResearch.P28Slot

open FixedTraces.Stage FixedTraces.Shell
open FixedTraces.Track
open FixedTraces.Select
open T Recurrence

local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A : Type} {c : Stages.Data} {k : Nat} {x y X M N r : T A}
  {R S U V Z W : T (Option A)}

/- `Intro k u` records that an item available at level k is either the
   original payload or a literal introduced no later than k. -/
def Intro (c : Stages.Data) (y : T A) (k : Nat) (u : T A) : Prop :=
  u = y ∨ ∃ j, j ≤ k ∧ (u = entry c j ∨ u = twice c j)

def EndsB (c : Stages.Data) (y : T A) : Prop :=
  ∀ k, Intro c y k (entry c k) ∧ Intro c y k (twice c k)

inductive TailB (c : Stages.Data) (y : T A) : Nat → T (Option A) → Prop where
  | nil {k : Nat} : TailB c y k (gAt c k)
  | name {k : Nat} : TailB c y k free
  | cons {k : Nat} {M : T A} {R U : T (Option A)} :
      Intro c y k M → TailB c y (k+1) U → TailB c y k R →
      TailB c y k (stage c (k+1) M U ·ₗ R)

def Out (c : Stages.Data) (y : T A) (k : Nat)
    (Z : T (Option A)) (u : T A) : Prop :=
  u = y ∨ ∃ j, j ≤ k + nodes Z ∧ (u = entry c j ∨ u = twice c j)

def FindB (c : Stages.Data) (y : T A) (k : Nat)
    (X : T A) (Z : T (Option A)) : Prop :=
  ∃ Y P, Out c y k Z Y ∧ Red X P ∧ Red Y P ∧ nodes P ≤ nodes Z

def StagesAgreeB (c : Stages.Data) (y X : T A) (Z : T (Option A)) :=
  ∀ {k M R N S}, (M = X ∨ Has c X k R) → Intro c y k N → TailB c y k S →
    Red (stage c k M R) Z → Red (stage c k N S) Z → FindB c y k X Z

def TailsAgreeB (c : Stages.Data) (y X : T A) (Z : T (Option A)) :=
  ∀ {k R S}, Has c X k R → TailB c y k S →
    Red R Z → Red S Z → FindB c y k X Z

def SmallerB (c : Stages.Data) (y X : T A) (Z : T (Option A)) :=
  ∀ z, nodes z < nodes Z → StagesAgreeB c y X z ∧ TailsAgreeB c y X z

theorem endsB : EndsB (A := A) c y := by
  intro k
  exact ⟨Or.inr ⟨k, Nat.le_refl _, Or.inl rfl⟩,
    Or.inr ⟨k, Nat.le_refl _, Or.inr rfl⟩⟩

theorem introSucc (h : Intro c y k M) : Intro c y (k+1) M := by
  rcases h with rfl | ⟨j,hj,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by omega, h⟩

theorem introOut (h : Intro c y k M) : Out c y k Z M := by
  rcases h with rfl | ⟨j,hj,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by omega, h⟩

theorem onRightB (e : EndsB (A := A) c y)
    (t : Travel c k M R N S) (h : Intro c y k M) (d : TailB c y k R) :
    Intro c y k N ∧ TailB c y k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (e _).1 (.cons h .nil d)

theorem growB (w : FindB c y k X U) (l : nodes U < nodes Z) :
    FindB c y k X Z := by
  obtain ⟨Y,P,hY,hX,hP,hsize⟩ := w
  refine ⟨Y,P,?_,hX,hP,Nat.le_trans hsize (Nat.le_of_lt l)⟩
  rcases hY with rfl | ⟨j,hj,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by omega, h⟩

theorem lowerGrowB (w : FindB c y (k+1) X U) (l : nodes U < nodes Z) :
    FindB c y k X Z := by
  obtain ⟨Y,P,hY,hX,hP,hsize⟩ := w
  refine ⟨Y,P,?_,hX,hP,Nat.le_trans hsize (Nat.le_of_lt l)⟩
  rcases hY with rfl | ⟨j,hj,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by omega, h⟩

theorem readOpB (a : EndsB (A := A) c y)
    (ih : SmallerB c y X (V ·ₗ U)) (d : Intro c y k N)
    (l : View c k X V) (r : View c k N V) : FindB c y k X (V ·ₗ U) := by
  generalize e : V = v at r
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      have a1 := (app.inj (app.inj e).2).2
      have a2 := congrArg (sub (plug X)) a1
      unfold wA at a2
      rw [cancel,cancel] at a2
      cases a2
      exact ⟨_,_,introOut d,p,q,by simp only [nodes,wA,nodesRen]; omega⟩
    | pending => cases e
  | @pending b p =>
    cases r with
    | visible => cases e
    | pending q =>
      cases lam.inj e
      have lt : nodes (ren closeName b) < nodes (lam b ·ₗ U) := by
        simp only [nodesRen,nodes]; omega
      exact growB ((ih _ lt).1 (.inr .first) (a _).1
        (.cons d .nil .name) p q) lt

theorem stagesB (a : EndsB (A := A) c y)
    (ih : SmallerB c y X Z) : StagesAgreeB c y X Z := by
  intro k M R N S h g t r s
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,e,d,a2⟩ := stageCases s
  obtain ⟨rfl,rfl⟩ := app.inj e
  obtain ⟨n,w⟩ := onRightB a b g t
  rcases onLeft f h with rfl | z
  · exact readOpB a ih n l d
  · have lt : nodes u < nodes (v ·ₗ u) := by rw [nodes]; omega
    exact growB ((ih _ lt).2 z w a1 a2) lt

theorem rightItemB (a : EndsB (A := A) c y)
    (l : Red (stage c (k+1) M U ·ₗ R) Z) (d : TailB c y k S)
    (r : Red S Z) :
    ∃ N V W, Intro c y (k+1) N ∧ TailB c y (k+1) V ∧
      TailB c y k W ∧ Red (stage c (k+1) N V ·ₗ W) Z := by
  obtain ⟨_,_,rfl,h,_⟩ := parts l
  cases d with
  | name =>
    have e : Rigid (free : T (Option A)) := by intro _ g; cases g; rfl
    cases e.eq r
  | cons n t u => exact ⟨_,_,_,introSucc n,t,u,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,e,f⟩ | later
    · obtain ⟨rfl,rfl⟩ := app.inj e
      exact (noLam (h.trans f)).elim
    · exact ⟨_,_,_,introSucc (a k).2,.nil,.nil,later⟩

theorem itemsB (a : EndsB (A := A) c y) (ih : SmallerB c y X Z)
    (h : (M = X ∨ Has c X (k+1) U) ∨ Has c X k R)
    (d : TailB c y k S) (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (r : Red S Z) : FindB c y k X Z := by
  obtain ⟨_,_,_,g,t,u,b⟩ := rightItemB a l d r
  obtain ⟨v,w,rfl,p,q⟩ := parts l
  obtain ⟨_,_,e,f,j⟩ := parts b
  obtain ⟨rfl,rfl⟩ := app.inj e
  rcases h with i | i
  · have lt : nodes v < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact lowerGrowB ((ih _ lt).1 i g t p f) lt
  · have lt : nodes w < nodes (v ·ₗ w) := by rw [nodes]; omega
    exact growB ((ih _ lt).2 i u q j) lt

theorem tailsB (a : EndsB (A := A) c y)
    (ih : SmallerB c y X Z) : TailsAgreeB c y X Z := by
  intro k R S h d l r
  cases h with
  | first => exact itemsB a ih (.inl (.inl rfl)) d l r
  | deep t => exact itemsB a ih (.inl (.inr t)) d l r
  | later t => exact itemsB a ih (.inr t) d l r

theorem compareB (a : EndsB (A := A) c y) (X : T A) (Z : T (Option A)) :
    StagesAgreeB c y X Z ∧ TailsAgreeB c y X Z := by
  have ih : SmallerB c y X Z := by
    intro z lt
    exact compareB a X z
  exact ⟨stagesB a ih,tailsB a ih⟩
termination_by nodes Z

inductive AllB (c : Stages.Data) (y : T A) (k : Nat) : T (Option A) → Prop where
  | step {M : T A} {R : T (Option A)} : Intro c y k M → TailB c y k R →
      AllB c y k (stage c k M R)

theorem lookB (a : Mark c x k U) (b : AllB c y k V)
    (l : Red (lam U) r) (h : Red (lam V) r) :
    ∃ w z, (w = y ∨ ∃ j, j ≤ k + nodes r ∧
      (w = entry c j ∨ w = twice c j)) ∧
      Red x z ∧ Red w z ∧ nodes z < nodes r := by
  obtain ⟨w,rfl,p⟩ := Shorten.binder l
  obtain ⟨_,e,q⟩ := Shorten.binder h
  cases lam.inj e
  have rr : FindB c y k x w := by
    cases b with
    | step g t =>
      cases a with
      | atHead =>
        exact (compareB (endsB (c := c) (y := y)) x w).1
          (k := k) (.inl rfl) g t p q
      | inside m =>
        exact (compareB (endsB (c := c) (y := y)) x w).1
          (k := k) (.inr m) g t p q
  obtain ⟨_,_,o,i,j,bnd⟩ := rr
  refine ⟨_,_,?_,i,j,by rw [nodes]; omega⟩
  rcases o with rfl | ⟨n,hn,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n, by simp only [nodes] at hn ⊢; omega, h⟩

theorem pick
    {A : Type} {c : Stages.Data} {x y r : T A}
    (a : Red (L c x) r) (b : Red (L c y) r) :
    ∃ w z, (w = y ∨ ∃ j, j ≤ nodes r ∧
      (w = entry c j ∨ w = twice c j)) ∧
      Red x z ∧ Red w z ∧ nodes z < nodes r := by
  have ma : Mark c x 0 (item c 0 x) := .atHead
  have all : AllB c y 0 (item c 0 y) := .step (Or.inl rfl) .nil
  have aa : Red (lam (item c 0 x)) r := by simpa [L] using a
  have bb : Red (lam (item c 0 y)) r := by simpa [L] using b
  obtain ⟨w,z,hw,hx,hwz,hz⟩ := lookB ma all aa bb
  refine ⟨w,z,?_,hx,hwz,hz⟩
  rcases hw with rfl | ⟨j,hj,h⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, by simpa using hj, h⟩

end FrontierResearch.P28Slot

#print axioms FrontierResearch.P28Slot.pick

namespace FrontierResearch.P28Free
open T Factor BohmSeed
open FiniteTemplates.Guard (guard guardRen guardSub parts)
open FiniteTemplates.Mask (Trace)
open Bohm (closedIn closedSub closedSelf)
open Injective (it itSub itCongr OneToOne)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {i j m n : Nat} {X Y Z H A B C D : Closed} {u v : Stages.Body}
abbrev Exp := T (Option Empty)
def f : Exp := var none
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
    ∃ r : Exp, Red p r ∧ Trace i none none none r (closedIn Y) := by
  have t := FiniteTemplates.Mask.subst
    (FiniteTemplates.Mask.self i none none none p) (s := var)
    (t := fun _ => closedIn (act i u)) rfl rfl rfl (by
      rintro (_|z)
      · simp only [act,closedIn,ren,guardRen]
        exact .active
      cases z)
  have w : Trace i none none none p (closedIn (atOp p (act i u))) := by
    unfold closedIn at t
    rw [subId,← renSub] at t
    exact t
  exact FiniteTemplates.Mask.lift w (e.map (f := ren (Empty.elim : Empty → Option Empty))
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

#print axioms peel

end FrontierResearch.P28Free



namespace FrontierResearch.P28Rise
open T Factor BohmSeed
open WeakHead (Head Path Below)
open FrontierResearch.FastestPoint.Development (dev devRen)
open FrontierResearch.Injective (it itSub itCongr)
open Bohm (closedIn closedSub closedSelf)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {x y t s m n u v : T A} {f : A} {d e k l p q : Nat}

def turn (x : T A) := lam (var none ·ₗ ren some x)
def wrap : Nat → T A → T A
  | 0,x => x
  | k+1,x => turn (wrap k x)
def body (f h : T A) := lam (ren some f ·ₗ (ren some h ·ₗ ren some h ·ₗ turn (var none)))
def delta (f : T A) := lam (body (ren some f) (var none))
def go (f t : T A) := delta f ·ₗ delta f ·ₗ t
def mark (x : T A) := lam (var none ·ₗ var none ·ₗ ren some x)
def tag (k : Nat) (x : T A) := wrap k (mark x)
def showAt (f : A) (d k : Nat) (x : T A) := it (var f) d (go (var f) (tag k x))

theorem turnSub (σ : A → T B) (t : T A) : sub σ (turn t) = turn (sub σ t) := by
  simp only [turn,sub,BohmSeed.shift,up]
theorem bodySub (σ : A → T B) (f h : T A) :
    sub σ (body f h) = body (sub σ f) (sub σ h) := by
  simp only [body,sub,BohmSeed.shift,turnSub,up]
theorem deltaSub (σ : A → T B) (f : T A) : sub σ (delta f) = delta (sub σ f) := by
  simp only [delta,sub,bodySub,BohmSeed.shift,up]
theorem goSub (σ : A → T B) (f t : T A) :
    sub σ (go f t) = go (sub σ f) (sub σ t) := by
  simp only [go,sub,deltaSub]
theorem openDelta (f : T A) :
    Head (delta f ·ₗ delta f) (body f (delta f)) := by
  have r : Head (delta f ·ₗ delta f)
      (sub (plug (delta f)) (body (ren some f) (var none))) := .root
  rwa [bodySub,cancel] at r
theorem advance (f t : T A) :
    Head (body f (delta f) ·ₗ t) (f ·ₗ go f (turn t)) := by
  let m := ren some f ·ₗ (ren some (delta f) ·ₗ ren some (delta f) ·ₗ turn (var none))
  have r : Head (body f (delta f) ·ₗ t) (sub (plug t) m) := .root
  simp only [m,sub,cancel,turnSub] at r
  exact r

theorem grow (f t : T A) : Red (go f t) (f ·ₗ go f (turn t)) :=
  .step (Head.left (openDelta _)).par (.step (advance _ _).par .refl)

theorem turnDev (t : T A) : dev (turn t) = turn (dev t) := by
  simp only [turn,dev,devRen]
theorem tagDev (k : Nat) (x : T A) : dev (tag k x) = tag k (dev x) := by
  induction k with
  | zero =>
    change dev (mark x) = mark (dev x)
    simp only [mark,dev,devRen]
  | succ k ih => exact (turnDev _).trans (congrArg _ ih)
theorem goDev (f : A) (t : T A) :
    Red (dev (go (var f) t)) (var f ·ₗ go (var f) (turn (dev t))) :=
  .step (advance _ _).par .refl

#print axioms grow
#print axioms goDev

theorem showDev (f : A) (d k : Nat) (x : T A) :
    Red (dev (showAt f d k x)) (showAt f (d+1) (k+1) (dev x)) := by
  induction d with
  | zero =>
    have t := goDev f (tag k x)
    rw [tagDev] at t
    exact t
  | succ _ ih => exact Red.app .refl ih

def iter : Nat → T A → T A
  | 0,x => x
  | k+1,x => dev (iter k x)

theorem iterRed (k : Nat) (x : T A) : Red x (iter k x) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact ih.trans (.step (FastestPoint.Development.all _) .refl)

theorem cofinal (r : Red (showAt f d k x) m) :
    ∃ a y, Red m (showAt f (d+a) (k+a) y) ∧ Red x y := by
  let c := fun j => showAt f (d+j) (k+j) (iter j x)
  have w (j) : Red (dev (c j)) (c (j+1)) := showDev _ _ _ _
  obtain ⟨j,t⟩ := Size13Audit.Cycles.cofinal c w r
  exact ⟨j,_,t,iterRed _ _⟩

theorem headOnly (a : Red (var f ·ₗ t) (var f ·ₗ s)) : Red t s := by
  obtain ⟨_,_,p,_,_,e⟩ := ClosedChoices.Orbit.separate (Address.inertVar _) a
  rwa [← (T.app.inj p).2] at e

theorem peel (a : Red (go (var f) t) (var f ·ₗ u)) :
    Red (go (var f) (turn t)) u := by
  rcases Shorten.expose (.left (openDelta _)) a with h|a
  · cases h with | app e _ => cases e
  rcases Shorten.expose (advance _ _) a with h|a
  · cases h with | app e _ => cases e
  exact headOnly a

theorem tagStep (a : Red (go (var f) t) (go (var f) s)) : Red t s := by
  rcases Shorten.expose (.left (openDelta _)) a with h|a
  · cases h with | app _ e => exact e
  rcases Shorten.expose (advance _ _) a with h|a
  · cases h with | app _ e => exact e
  obtain ⟨z,_,p,_,r,_⟩ := ClosedChoices.Orbit.separate (Address.inertVar _) a
  rw [Rigid.eq (rigidSpine _ 0) r] at p
  cases p

theorem noLess (a : Red (var f ·ₗ t) (go (var f) s)) : False := by
  obtain ⟨z,_,p,_,r,_⟩ := ClosedChoices.Orbit.separate (Address.inertVar _) a
  rw [Rigid.eq (rigidSpine _ 0) r] at p
  cases p

#print axioms cofinal
#print axioms peel
#print axioms tagStep

theorem turnStep (a : Red (turn x) (turn y)) : Red x y := by
  obtain ⟨_,w,t⟩ := Shorten.binder a
  cases T.lam.inj w
  have e := Probes.subRed (plug x) (headOnly t)
  rwa [cancel,cancel] at e

theorem markStep (a : Red (mark x) (mark y)) : Red x y := by
  obtain ⟨_,w,t⟩ := Shorten.binder a
  cases T.lam.inj w
  obtain ⟨_,_,p,_,_,e⟩ := ClosedChoices.Orbit.separate
    (Address.inertApp (Address.inertVar _) _) t
  rw [←(T.app.inj p).2] at e
  have b := Probes.subRed (plug x) e
  rwa [cancel,cancel] at b

theorem markLeft (a : Red (mark x) (turn y)) : False := by
  obtain ⟨_,w,t⟩ := Shorten.binder a
  cases T.lam.inj w
  obtain ⟨_,_,p,_,v,_⟩ := ClosedChoices.Orbit.separate
    (Address.inertApp (Address.inertVar _) _) t
  rw [Rigid.eq (rigidSpine _ 1) v] at p
  cases p

theorem markRight (a : Red (turn x) (mark y)) : False := by
  obtain ⟨_,w,t⟩ := Shorten.binder a
  cases T.lam.inj w
  obtain ⟨_,_,p,_,v,_⟩ := ClosedChoices.Orbit.separate (Address.inertVar _) t
  rw [Rigid.eq (rigidSpine _ 0) v] at p
  cases p

theorem tagStepEq (a : Red (tag k x) (tag l y)) : k = l ∧ Red x y := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact ⟨rfl,markStep a⟩
    | succ _ => exact (markLeft a).elim
  | succ k ih =>
    cases l with
    | zero => exact (markRight a).elim
    | succ l =>
      obtain ⟨w,r⟩ := ih (l := l) (turnStep a)
      exact ⟨congrArg _ w,r⟩

theorem startAt (a : Red (go (var f) (tag k x)) (showAt f d l y)) :
    l = k + d ∧ Red x y := by
  induction d generalizing k with
  | zero => exact (tagStepEq (k := k) (l := l) (tagStep a)).imp Eq.symm id
  | succ d ih =>
    obtain ⟨h,r⟩ := ih (k := k+1) (peel a)
    exact ⟨by omega,r⟩

theorem toDisplay (a : Red (showAt f d k x) (showAt f e l y)) :
    d ≤ e ∧ k + e = l + d ∧ Red x y := by
  induction d generalizing e with
  | zero =>
    obtain ⟨p,r⟩ := startAt a
    exact ⟨by omega,by omega,r⟩
  | succ d ih =>
    cases e with
    | zero => exact (noLess a).elim
    | succ e =>
      obtain ⟨p,b,r⟩ := ih (e := e) (headOnly a)
      exact ⟨by omega,by omega,r⟩

theorem offset (a : Beta (showAt f d k x) (showAt f e l y)) :
    k + e = l + d ∧ Beta x y := by
  obtain ⟨_,p,r⟩ := churchRosser.mp a
  obtain ⟨j,_,t,h⟩ := cofinal p
  obtain ⟨_,b,u⟩ := toDisplay (r.trans t)
  exact ⟨by omega,h.sound.trans u.sound.symm⟩

#print axioms offset

theorem iterEq (u : T A) (p : Nat) (a : Beta m n) : Beta (it u p m) (it u p n) := by
  induction p with
  | zero => exact a
  | succ _ ih => exact .app .refl ih

theorem raise (f : A) (d k p : Nat) (x : T A) :
    it (var f) p (showAt f d k x) = showAt f (d+p) k x := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg (app (var f)) ih

theorem noPeriod (a : Beta m (showAt f d k x)) (h : Beta m (it (var f) (p+1) m)) : False := by
  have t := a.symm.trans (h.trans (iterEq (var f) (p+1) a))
  rw [raise] at t
  have w := (offset t).1
  omega

theorem finish (h : Beta m (showAt f d k x)) :
    ∃ a y, Red m (showAt f (d+a) (k+a) y) ∧ Red x y := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  obtain ⟨a,y,t,r⟩ := cofinal v
  exact ⟨a,y,u.trans t,r⟩

abbrev Body := T (Option Empty)
def fresh : Body := var none


variable {X Y : Closed}
def Display (m : Body) := ∃ (d k : Nat) (X : Closed), normal X = true ∧
  Beta m (showAt none d k (closedIn X))

theorem defaultClear {m : Body} (a : Beta m (fresh ·ₗ m)) : ¬ Display m :=
  fun ⟨_,_,_,_,d⟩ => noPeriod (p := 0) d a

open FiniteTemplates.Guard (guard guardSub guardRen)
open Relevant (Uses)

def Absent (m : Body) := ¬ Display m
def copy (f : A) (m : Body) : T A := ren (fun _ => f) m

theorem absentRed {a b : Body} (h : Absent a) (r : Red a b) : Absent b := by
  rintro ⟨d,k,x,v,w⟩
  exact h ⟨d,k,x,v,r.sound.trans w⟩
theorem copyRen (g : A → B) (a : Body) : ren g (copy f a) = copy (g f) a := by
  rw [copy,renRen]
  rfl
theorem copySub {σ : A → T B} {w : B} (h : σ f = var w) (a : Body) :
    sub σ (copy f a) = copy w a := by
  rw [copy,subRen,copy,renAsSub]
  simp only [h]
theorem copyId (a : Body) : copy none a = a := by
  simp only [copy,renAsSub]
  have e : (fun _ : Option Empty => (var none : Body)) = var := by
    funext x
    cases x with
    | none => rfl
    | some x => cases x
  rw [e,subId]

theorem avoids {g : A → B} {z : B} (h : ∀ i, g i ≠ z) (m : T A) :
    ¬ Uses z (ren g m) := by
  induction m generalizing B with
  | var x => exact fun p => h x (Eq.symm p)
  | app _ _ ih jh => exact fun a => Or.elim a (ih h) (jh h)
  | lam _ ih =>
    apply ih (g := Option.map g)
    rintro (_|i) u
    · cases u
    exact h i (Option.some.inj u)

def Never (f : A) (m : T A) := ∀ σ : A → Body, σ f = fresh → Absent (sub σ m)

theorem Never.rename (a : Never f m) (g : A → B) : Never (g f) (ren g m) := by
  intro σ e
  rw [subRen]
  exact a _ e

theorem Never.subst (a : Never f m) {σ : A → T B} {w : B} (h : σ f = var w) :
    Never w (sub σ m) := by
  intro τ e
  rw [subSub]
  apply a
  rw [h]
  exact e

theorem Never.next (a : Never f m) (h : Red m n) : Never f n :=
  fun σ e => absentRed (a σ e) (Probes.subRed _ h)

theorem Never.out {b : Body} (a : Never none b) : Absent b := by
  have t := a var rfl
  rwa [subId] at t

inductive Clash (i : Nat) : {A : Type} → A → T A → T A → Prop where
  | v {A : Type} {f x : A} : Clash i f (var x) (var x)
  | ap {A : Type} {f : A} {m n p q : T A} :
      Clash i f m p → Clash i f n q → Clash i f (m ·ₗ n) (p ·ₗ q)
  | abs {A : Type} {f : A} {m n : T (Option A)} :
      Clash i (some f) m n → Clash i f (lam m) (lam n)
  | lost {A : Type} {f : A} {m n : T A} :
      Clash i f (var f ·ₗ m) (guard i ·ₗ n)
  | made {A : Type} {f : A} {m n : T A} :
      Clash i f (guard i ·ₗ m) (var f ·ₗ n)
  | cross {A : Type} {f : A} {a n : T A} :
      Never f a → Clash i f (var f ·ₗ a) (var f ·ₗ n)

variable {i : Nat}

theorem Clash.rename (h : Clash i f m n) (g : A → B) :
    Clash i (g f) (ren g m) (ren g n) := by
  induction h generalizing B with
  | v => exact .v
  | ap _ _ l r => exact .ap (l _) (r _)
  | abs _ ih => exact .abs (ih (Option.map g))
  | lost => simp only [ren,guardRen]; exact .lost
  | made => simp only [ren,guardRen]; exact .made
  | cross t => exact .cross (t.rename g)

theorem Clash.subst (h : Clash i f m n) {σ τ : A → T B} {z : B}
    (l : σ f = var z) (r : τ f = var z) (e : ∀ x, Clash i z (σ x) (τ x)) :
    Clash i z (sub σ m) (sub τ n) := by
  induction h generalizing B with
  | v => exact e _
  | ap _ _ a b => exact .ap (a l r e) (b l r e)
  | abs _ ih =>
    apply Clash.abs
    apply ih
    · rw [up,l]; rfl
    · rw [up,r]; rfl
    rintro (_|a)
    · exact .v
    · exact (e _).rename some
  | lost => simp only [sub,l,guardSub]; exact .lost
  | made => simp only [sub,r,guardSub]; exact .made
  | cross t => simp only [sub,l,r]; exact .cross (t.subst l)

theorem sameClosed (h : Clash i f m n) (u : ¬ Uses f m) (v : ¬ Uses f n) : m = n := by
  induction h with
  | v => rfl
  | abs _ ih => exact congrArg _ (ih u v)
  | ap _ _ a b =>
    rw [a (fun e => u (.inl e)) (fun e => v (.inl e)),
        b (fun e => u (.inr e)) (fun e => v (.inr e))]
  | lost | cross => exact (u (.inl rfl)).elim
  | made => exact (v (.inl rfl)).elim

#print axioms Clash.subst
#print axioms sameClosed

theorem Clash.play (h : Clash i f m n) (r : Par m t) : ∃ q, Par n q ∧ Clash i f t q := by
  induction r with
  | var => cases h; exact ⟨_,.refl _,.v⟩
  | lam _ ih =>
    cases h with
    | abs a =>
      obtain ⟨_,s,w⟩ := ih a
      exact ⟨_,.lam s,.abs w⟩
  | app a b ih jh =>
    cases h with
    | ap l r =>
      obtain ⟨_,s,v⟩ := ih l
      obtain ⟨_,w,z⟩ := jh r
      exact ⟨_,.app s w,.ap v z⟩
    | lost => cases a; exact ⟨_,.refl _,.lost⟩
    | made =>
      rw [FiniteTemplates.Guard.rigid _ a]
      exact ⟨_,.refl _,.made⟩
    | cross t =>
      cases a
      exact ⟨_,.refl _,.cross (t.next (.step b .refl))⟩
  | root _ _ ih jh =>
    cases h with
    | ap l r =>
      cases l with
      | abs e =>
        obtain ⟨_,s,v⟩ := ih e
        obtain ⟨_,w,z⟩ := jh r
        refine ⟨_,.root s w,v.subst rfl rfl ?_⟩
        rintro (_|a)
        · exact z
        · exact .v

theorem Clash.playRed (h : Clash i f m n) (r : Red m t) : ∃ q, Red n q ∧ Clash i f t q := by
  induction r generalizing n with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,s,v⟩ := h.play a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step s w,z⟩

#print axioms Clash.playRed

theorem Clash.clean (h : Clash i f m n) (u : ¬ Uses f m) (q : normal m = true) :
    m = n := by
  induction h with
  | v => rfl
  | abs _ ih => exact congrArg _ (ih u q)
  | ap _ _ a b =>
    rw [a (fun e => u (.inl e)) (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).2,
        b (fun e => u (.inr e)) (Bool.and_eq_true_iff.mp q).2]
  | lost | cross => exact (u (.inl rfl)).elim
  | made => exact (noRedex q (.left (.left (.root _ _)))).elim

def Bad (i : Nat) (m : T A) := ∃ z, m = lam (lam (guard i ·ₗ z))

def core : T (Option (Option A)) :=
  var (some none) ·ₗ var (some none) ·ₗ turn (var none)

def plant : Option (Option A) → Body
  | none => tag 0 (closedIn ident)
  | some none => delta fresh
  | some (some _) => fresh

theorem noCore : ¬ Never (some (some f)) core := by
  intro t
  apply t plant rfl
  exact ⟨0,1,ident,rfl,.refl⟩

theorem Clash.coreEq {z : T (Option (Option A))}
   (h : Clash i (some (some f)) core z) : z = core := by
  cases h with
  | ap l u =>
    have eh : ¬ Uses (some (some f)) (turn (var (none : Option (Option A)))) := by
      simp [turn,ren,Uses]
    rw [←u.clean eh rfl]
    cases l with
    | ap l r => cases l; cases r; rfl

theorem Clash.neck {z b : T (Option (Option A))}
   (h : Clash i (some (some f)) (var (some (some f)) ·ₗ b) z) (e : core = b) :
    z = var (some (some f)) ·ₗ core ∨ ∃ w, z = guard i ·ₗ w := by
  cases h with
  | ap l u => cases l; subst b; rw [u.coreEq]; exact .inl rfl
  | lost => exact .inr ⟨_,rfl⟩
  | cross t => subst b; exact (noCore t).elim

theorem Clash.half (h : Clash i f (delta (var f)) n) :
    n = delta (var f) ∨ Bad i n := by
  cases h with
  | abs r =>
    cases r with
    | abs t =>
      rcases Clash.neck t rfl with e | ⟨w,e⟩
      · rw [e]; exact .inl rfl
      · rw [e]; exact .inr ⟨_,rfl⟩

#print axioms Clash.half

def Fuel (f : A) (m : T A) := ∀ n : Nat, ∃ t, Beta m (it (var f) n t)

theorem Fuel.move (h : Fuel f m) (e : Beta m n) : Fuel f n := by
  intro k
  obtain ⟨_,u⟩ := h k
  exact ⟨_,e.symm.trans u⟩
theorem Fuel.tail (h : Fuel f (var f ·ₗ m)) : Fuel f m := by
  intro k
  obtain ⟨x,u⟩ := h (k+1)
  exact ⟨x, ClosedChoices.Orbit.cancelArg (Address.inertVar _) u⟩
theorem Fuel.stop (h : Fuel f (guard i ·ₗ m)) : False := by
  obtain ⟨_,e⟩ := h 1
  obtain ⟨_,r,l⟩ := churchRosser.mp e
  obtain ⟨_,rfl,_⟩ := FiniteTemplates.Guard.parts r
  obtain ⟨_,_,p,_,u,_⟩ := ClosedChoices.Orbit.separate (Address.inertVar f) l
  rw [Rigid.eq (rigidSpine f 0) u] at p
  cases p
theorem Fuel.block (h : Fuel f (m ·ₗ n ·ₗ t)) (e : Bad i m) : False := by
  obtain ⟨v,rfl⟩ := e
  have a : Head (lam (lam (guard i ·ₗ v)) ·ₗ n)
      (sub (plug n) (lam (guard i ·ₗ v))) := .root
  simp only [sub,guardSub] at a
  have b : Head (lam (guard i ·ₗ sub (up (plug n)) v) ·ₗ t)
      (sub (plug t) (guard i ·ₗ sub (up (plug n)) v)) := .root
  simp only [sub,guardSub] at b
  exact (h.move (Red.step (Head.left a).par (.step b.par .refl)).sound).stop

theorem Fuel.next (h : Fuel f (delta (var f) ·ₗ n ·ₗ t)) :
    Fuel f (n ·ₗ n ·ₗ turn t) := by
  have a : Head (delta (var f) ·ₗ n)
      (sub (plug n) (body (ren some (var f)) (var none))) := .root
  rw [bodySub,cancel] at a
  have b : Head (body (var f) n ·ₗ t)
      (sub (plug t) (ren some (var f) ·ₗ (ren some n ·ₗ ren some n ·ₗ turn (var none)))) := .root
  simp only [sub,cancel,turnSub] at b
  exact (h.move (Red.step (Head.left a).par (.step b.par .refl)).sound).tail

theorem growFuel (f : A) (t : T A) : Fuel f (go (var f) t) := by
  intro n
  induction n generalizing t with
  | zero => exact ⟨_,.refl⟩
  | succ n ih =>
    obtain ⟨y,e⟩ := ih (turn t)
    exact ⟨y,(grow _ _).sound.trans (.app .refl e)⟩

theorem Fuel.add (h : Fuel f m) : Fuel f (var f ·ₗ m) := by
  rintro (_|n)
  · exact ⟨_,.refl⟩
  obtain ⟨y,e⟩ := h n
  exact ⟨y,.app .refl e⟩


theorem Display.fuel {r : Body} (h : Display r) : Fuel none r := by
  obtain ⟨d,k,x,_,e⟩ := h
  suffices w : Fuel none (showAt none d k (closedIn x)) from w.move e.symm
  clear e
  induction d with
  | zero => exact growFuel _ _
  | succ _ ih => exact ih.add

#print axioms noCore
#print axioms Clash.clean
#print axioms Display.fuel


theorem markNormal (v : normal m = true) : normal (mark m) = true := by
  simp only [mark,normal,absHead,normalRen,v]; rfl

theorem turnNormal (v : normal m = true) : normal (turn m) = true := by
  simp only [turn,normal,absHead,normalRen,v]; rfl

theorem tagNormal (v : normal m = true) (k : Nat) : normal (tag k m) = true := by
  induction k with
  | zero => exact markNormal v
  | succ _ ih => exact turnNormal ih

theorem tagRenamed (r : A → B) (k : Nat) (m : T A) :
    ren r (tag k m) = tag k (ren r m) := by
  induction k with
  | zero =>
    change ren r (mark m) = mark (ren r m)
    simp only [mark,ren,renRen]
    rfl
  | succ k ih =>
    change ren r (turn (tag k m)) = turn (tag k (ren r m))
    rw [←ih]
    simp only [turn,ren,renRen]
    rfl

theorem Clash.grows (r : Clash i f (go (var f) (tag k (closedIn X))) n)
    (h : Fuel f n) (v : normal X = true) :
    n = go (var f) (tag k (closedIn X)) := by
  cases r with
  | ap v' t =>
    cases v' with
    | ap l u =>
      rcases l.half with e | e
      · rw [e] at h ⊢
        rcases u.half with z | z
        · rw [z]
          rw [closedIn,←tagRenamed] at t ⊢
          have a := avoids (B:=A) (z:=f) (g:=Empty.elim) (fun u => nomatch u) (tag k X)
          rw [←t.clean a ((normalRen _ _).trans (tagNormal v k))]
          rfl
        · exact (h.next.block z).elim
      · exact (h.block e).elim

theorem Clash.front {r s : Body} (v : Clash i none (fresh ·ₗ r) s)
    (a : Display r) (h : Fuel none s) :
    ∃ t, s = fresh ·ₗ t ∧ Clash i none r t ∧ Fuel none t := by
  cases v with
  | ap l u => cases l; exact ⟨_,rfl,u,h.tail⟩
  | lost => exact h.stop.elim
  | cross e =>
    exact (e.out a).elim

theorem Clash.carry {q : Body} (r : Clash i none (showAt none d k (closedIn X)) q)
    (h : Fuel none q) (e : normal X = true) : q = showAt none d k (closedIn X) := by
  induction d generalizing q with
  | zero => exact r.grows h e
  | succ d ih =>
    obtain ⟨_,g,s,a⟩ := r.front ⟨d,k,X,e,.refl⟩ h
    rw [g,ih s a]
    rfl

#print axioms Clash.carry

def Near (i : Nat) (f : A) (m n : T A) :=
  ∃ x y, Beta m x ∧ Beta n y ∧ Clash i f x y

theorem Near.move (a : Near i f m n) (l : Beta m t) (r : Beta n s) : Near i f t s := by
  obtain ⟨_,_,u,v,g⟩ := a
  exact ⟨_,_,l.symm.trans u,r.symm.trans v,g⟩
theorem Near.subst {σ : A → T B} {w : B} (a : Near i f m n)
    (l : σ f = var w) : Near i w (sub σ m) (sub σ n) := by
  have fixed (u : T B) : Clash i w u u := by
    clear a l σ
    induction u with
    | var => exact .v
    | app _ _ ih jh => exact .ap ih jh
    | lam _ ih => exact .abs (ih (w := some w))
  obtain ⟨_,_,u,v,g⟩ := a
  exact ⟨_,_,DuplicationGroups.Context.applySub u σ,DuplicationGroups.Context.applySub v σ,
    g.subst l l (fun _ => fixed _)⟩
theorem Near.ap (a : Near i f m n) (b : Near i f t s) :
    Near i f (m ·ₗ t) (n ·ₗ s) := by
  obtain ⟨_,_,u,v,g⟩ := a
  obtain ⟨_,_,r,w,z⟩ := b
  exact ⟨_,_,.app u r,.app v w,.ap g z⟩
theorem Near.abs {m n : T (Option A)} (a : Near i (some f) m n) :
    Near i f (lam m) (lam n) := by
  obtain ⟨_,_,u,v,g⟩ := a
  exact ⟨_,_,.lam u,.lam v,.abs g⟩
theorem Clash.near (h : Clash i f m n) : Near i f m n := ⟨_,_,.refl,.refl,h⟩

#print axioms Near.subst

theorem Fuel.repeat (h : Fuel f m) (p : Nat) : Fuel f (it (var f) p m) := by
  induction p with
  | zero => exact h
  | succ _ ih => exact ih.add

def march (F : Closed) (d k : Nat) (X : Closed) : Closed := it F d (go F (tag k X))
def emitter (d k : Nat) (X : Closed) : Closed := lam (showAt none d k (closedIn X))

theorem stampSub (σ : A → T B) (k : Nat) (x : T A) :
    sub σ (tag k x) = tag k (sub σ x) := by
  induction k with
  | zero =>
    change sub σ (mark x) = mark (sub σ x)
    simp only [mark,sub,BohmSeed.shift,up]
  | succ k ih => exact (turnSub _ _).trans (congrArg _ ih)

theorem emits (F X : Closed) (d k : Nat) : Beta (emitter d k X ·ₗ F) (march F d k X) := by
  have t : Head (emitter d k X ·ₗ F)
      (sub (plug F) (showAt none d k (closedIn X))) := .root
  rw [showAt,itSub,goSub,stampSub,closedSub,closedSelf] at t
  exact (Red.step t.par .refl).sound

theorem tick (F X : Closed) (d k : Nat) : Beta (march F d k X) (march F (d+1) (k+1) X) := by
  induction d with
  | zero => exact (grow _ _).sound
  | succ d ih => exact .app .refl ih

theorem ticks (F X : Closed) (d k n : Nat) :
    Beta (march F d k X) (march F (d+n) (k+n) X) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.trans (tick _ _ _ _)

theorem act (F X : Closed) (d k p : Nat) :
    it F p (march F d k X) = march F (d+p) k X := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg (app F) ih

theorem backward (F X : Closed) (d k p : Nat) :
    Beta (march F d k X) (it F p (march F d (k+p) X)) := by
  rw [act]
  exact ticks F X d k p

#print axioms emits
#print axioms backward

theorem Near.visible {r s : Body} (v : Near i none r s) (h : Fuel none s)
    (e : Display r) : Beta r s := by
  obtain ⟨_,_,a,b,c⟩ := v
  obtain ⟨d,k,x,q,g⟩ := e
  obtain ⟨l,y,t,w⟩ := finish (a.symm.trans g)
  have z : normal (closedIn x : Body) = true := (normalRen _ _).trans q
  rw [Rigid.eq (normalRigid z) w] at t
  obtain ⟨_,r,u⟩ := c.playRed t
  rw [u.carry (h.move (b.trans r.sound)) q] at r
  exact (a.trans t.sound).trans (b.trans r.sound).symm

theorem Near.inherit {r s : Body} (v : Near i none r s) (h : Fuel none s)
    (e : Display r) : Display s := by
  have t := v.visible h e
  obtain ⟨d,k,x,q,g⟩ := e
  exact ⟨d,k,x,q,t.symm.trans g⟩

theorem Near.block {b : Body} (v : Near i f m (copy f b)) (h : Fuel none b)
    (e : Absent b) : Never f m := by
  intro σ u z
  have t := v.subst (σ:=σ) (w:=none) u
  rw [copySub (w:=none) u,copyId] at t
  exact e (t.inherit h z)

theorem Near.positive {b : Body} (v : Near i none b (it fresh (p+1) b)) :
    Absent b := by
  intro e
  have t := v.visible (e.fuel.repeat _) e
  obtain ⟨_,_,_,_,u⟩ := e
  exact noPeriod u t

#print axioms Near.visible
#print axioms Near.block
#print axioms Near.positive

open FixedTraces.Put (out outSub outRed put appPut lamPut putVar putF closedRen supply compat)
open FixedTraces.Shell (L outL)
open Recurrence (nodes nodesRen)
variable {c : Stages.Data} {b : Body}

def bag (x : T A) := lam (var none ·ₗ ren some x)
def guardBody (i : Nat) (c : Stages.Data) : Body :=
  guard i ·ₗ L c (bag (var none))
def target (i : Nat) (c : Stages.Data) : Closed := lam (guardBody i c)

theorem subSeal (s : A → T B) (x : T A) : sub s (bag x) = bag (sub s x) := by
  simp only [bag,sub,up,BohmSeed.shift]

theorem subList (s : A → T B) (x : T A) (c : Stages.Data) :
    sub s (L c x) = L c (sub s x) := by
  rw [← outL,outSub,outL]

theorem moveList (c : Stages.Data) (h : Red m n) : Red (L c (bag m)) (L c (bag n)) := by
  rw [← outL,← outL]
  exact outRed _ (.lam (.app .refl (h.map (fun p => p.rename some))))

theorem targetStep (m : T A) (i : Nat) (c : Stages.Data) :
    Red (closedIn (target i c) ·ₗ m) (guard i ·ₗ L c (bag m)) := by
  have a := supply (guardBody i c) m
  unfold out guardBody at a
  rw [sub,guardSub,subList,subSeal] at a
  exact a

inductive Shot (i : Nat) (c : Stages.Data) :
    {A : Type} → A → T A → T A → Prop where
  | atom {A : Type} {f x : A} : x ≠ f → Shot i c f (var x) (var x)
  | ap {A : Type} {f : A} {m n t u : T A} :
      Shot i c f m t → Shot i c f n u → Shot i c f (m ·ₗ n) (t ·ₗ u)
  | abs {A : Type} {f : A} {m n : T (Option A)} :
      Shot i c (some f) m n → Shot i c f (lam m) (lam n)
  | call {A : Type} {f : A} {m d : T A} :
      Red (L c (bag (put (guardBody i c) f m))) d →
      Shot i c f (var f ·ₗ m) (guard i ·ₗ d)

theorem Shot.red (h : Shot i c f m n) : Red (put (guardBody i c) f m) n := by
  induction h with
  | atom e => rw [putVar _ e]; exact .refl
  | ap _ _ ih jh => exact .app ih jh
  | abs _ ih => rw [lamPut]; exact .lam ih
  | call e =>
    rw [appPut,putF]
    exact (targetStep _ _ _).trans (.app .refl e)

theorem Shot.rename {g : A → B} {w : B} (h : Shot i c f m n) (a : g f = w)
    (u : ∀ x, x ≠ f → g x ≠ w) : Shot i c w (ren g m) (ren g n) := by
  induction h generalizing B with
  | atom e => exact .atom (u _ e)
  | ap _ _ ih jh => exact .ap (ih a u) (jh a u)
  | abs _ ih =>
    apply Shot.abs
    apply ih (g := Option.map g) (congrArg some a)
    rintro (_|y) d
    · simp
    · exact fun p => u y (fun b => d (congrArg some b)) (Option.some.inj p)
  | @call A f m d e =>
    rw [ren,ren,a,ren,guardRen]
    apply Shot.call
    have r := Probes.subRed (fun z => var (g z)) e
    rw [subList,subSeal,←renAsSub,←renAsSub] at r
    have t : ∀ z, z ≠ f → Red (put (guardBody i c) w (var (g z))) (var (g z)) :=
      fun z p => (Shot.atom (u z p)).red
    have q := compat (s:=fun z => var (g z)) (congrArg var a) t m
    rw [←renAsSub,←renAsSub] at q
    exact (moveList c q).trans r

theorem Shot.weaken (h : Shot i c f m n) :
    Shot i c (some f) (ren some m) (ren some n) :=
  h.rename rfl (fun _ s w => s (Option.some.inj w))

#print axioms Shot.red
#print axioms Shot.rename

theorem Shot.action {s t : A → T B} {w : B} (h : Shot i c f m n) (a : s f = var w)
    (u : ∀ x, x ≠ f → Shot i c w (s x) (t x)) :
    Shot i c w (sub s m) (sub t n) := by
  induction h generalizing B with
  | atom e => exact u _ e
  | ap _ _ ih jh => exact .ap (ih a u) (jh a u)
  | abs _ ih =>
    apply Shot.abs
    apply ih (s:=up s) (t:=up t) (w:=some w) (by rw [up,a]; rfl)
    rintro (_|y) d
    · exact .atom (by simp)
    exact (u _ (fun b => d (congrArg some b))).weaken
  | @call A f m d e =>
    rw [sub,sub,a,sub,guardSub]
    apply Shot.call
    have r := Probes.subRed t e
    rw [subList,subSeal] at r
    have q := compat a (fun z p => (u z p).red) m
    exact (moveList c q).trans r

theorem Shot.contract {r t : T (Option A)} (h : Shot i c (some f) r t) (a : Shot i c f m n) :
    Shot i c f (sub (plug m) r) (sub (plug n) t) := by
  apply h.action (s:=plug m) (t:=plug n) rfl
  rintro (_|z) ne
  · exact a
  exact .atom (fun e => ne (congrArg some e))

theorem Shot.par (h : Shot i c f m n) (a : Par n t) : ∃ v, Red m v ∧ Shot i c f v t := by
  induction h with
  | atom e => cases a; exact ⟨_,.refl,.atom e⟩
  | abs _ ih =>
    cases a with
    | lam e =>
      obtain ⟨_,k,u⟩ := ih e
      exact ⟨_,.lam k,.abs u⟩
  | ap _ _ ih jh =>
    cases a with
    | app e g =>
      obtain ⟨_,k,u⟩ := ih e
      obtain ⟨_,h,v⟩ := jh g
      exact ⟨_,.app k h,.ap u v⟩
    | root e g =>
      obtain ⟨_,k,u⟩ := ih (.lam e)
      obtain ⟨_,h,v⟩ := jh g
      cases u with
      | abs w =>
        exact ⟨_,(Red.app k h).trans (.step Head.root.par .refl),w.contract v⟩
  | call p =>
    cases a with
    | app k e =>
      rw [FiniteTemplates.Guard.rigid _ k]
      exact ⟨_,.refl,.call (p.trans (.step e .refl))⟩

theorem Shot.follow (h : Shot i c f m n) (a : Red n t) : ∃ v, Red m v ∧ Shot i c f v t := by
  induction a generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step e _ ih =>
    obtain ⟨_,k,u⟩ := h.par e
    obtain ⟨_,r,w⟩ := ih u
    exact ⟨_,k.trans r,w⟩

theorem start {s t : B → T A} (h : ∀ z, Shot i c f (s z) (t z)) (m : T B) :
    Shot i c f (sub s m) (sub t m) := by
  induction m generalizing A with
  | var z => exact h z
  | app _ _ ih jh => exact .ap (ih h) (jh h)
  | lam _ ih =>
    apply Shot.abs
    apply ih
    rintro (_|z)
    · exact .atom (by simp)
    · exact (h z).weaken

#print axioms Shot.follow
#print axioms start

open FixedTraces.Put (liftSet)
def long (f : A) := lam (var (some f) ·ₗ var none)
noncomputable def prepare (f : A) (m : T A) := sub (FixedTraces.Put.set f (long f)) m

theorem longRen (f : A) (g : A → B) : ren g (long f) = long (g f) := rfl
theorem prepVar (f : A) : prepare f (var f) = long f := by
  simp [prepare,sub,FixedTraces.Put.set]
theorem prepOther {x : A} (h : x ≠ f) : prepare f (var x) = var x := by
  simp [prepare,sub,FixedTraces.Put.set,h]
theorem prepApp (f : A) (m n : T A) :
    prepare f (m ·ₗ n) = prepare f m ·ₗ prepare f n := rfl
theorem prepLam (f : A) (m : T (Option A)) :
    prepare f (lam m) = lam (prepare (some f) m) := by
  rw [prepare,sub,liftSet,longRen]; rfl

theorem prepCall (f : A) (m : T A) :
    Red (prepare f (var f ·ₗ m)) (var f ·ₗ prepare f m) := by
  rw [prepApp,prepVar]
  exact .step Head.root.par .refl

theorem again (f : A) (m : T A) :
    Red (prepare f (prepare f m)) (prepare f m) := by
  unfold prepare
  rw [subSub]
  apply Size13Audit.Cycles.redSub
  intro x
  by_cases a : x = f
  · subst x
    change Red (prepare f (prepare f (var f))) (prepare f (var f))
    rw [prepVar,long,prepLam]
    have w := prepCall (some f) (var none)
    rw [prepOther (by simp : (none : Option A) ≠ some f)] at w
    exact .lam w
  simp only [FixedTraces.Put.set,if_neg a,sub]
  exact .refl

theorem opening (i : Nat) (c : Stages.Data) (f : A) :
    Shot i c f (long f) (closedIn (target i c)) := by
  unfold closedIn target guardBody
  rw [ren,ren,guardRen,renAsSub,subList,subSeal]
  apply Shot.abs
  apply Shot.call
  rw [putVar _ (by simp)]
  exact .refl

theorem install (i : Nat) (c : Stages.Data) (f : A) (m : T A) :
    Shot i c f (prepare f m) (put (guardBody i c) f m) := by
  apply start
  intro x
  by_cases a : x = f
  · subst x
    change Shot i c f (prepare f (var f)) (put (guardBody i c) f (var f))
    rw [prepVar,putF]
    exact opening _ _ _
  change Shot i c f (prepare f (var x)) (put (guardBody i c) f (var x))
  rw [prepOther a,putVar _ a]
  exact .atom a

#print axioms again
#print axioms install

theorem bagInj (h : bag x = bag y) : x = y := by
  have a := congrArg (sub (plug x)) (T.app.inj (T.lam.inj h)).2
  rwa [cancel,cancel] at a

theorem bagRed (h : Red (bag x) n) : ∃ t, n = bag t ∧ Red x t := by
  obtain ⟨v,rfl,t⟩ := Shorten.binder h
  obtain ⟨_,_,p,_,u,w⟩ := ClosedChoices.Orbit.separate (Address.inertVar _) t
  rw [Rigid.eq (rigidSpine _ 0) u] at p
  obtain ⟨_,r,rfl⟩ := Recurrence.unrename _ w
  exact ⟨_,congrArg lam p,r⟩

theorem bagClosed {Z : Closed} (u : Red (closedIn Z) (bag x)) :
    ∃ V : Closed, Red Z (bag V) ∧ x = closedIn V := by
  obtain ⟨w,r,e⟩ := Recurrence.unrename _ u
  have h := congrArg (sub (fun _ => ident)) e
  change sub (fun _ => ident) (bag x) = sub (fun _ => ident) (closedIn w) at h
  rw [subSeal,closedSub,closedSelf] at h
  subst w
  refine ⟨_,r,bagInj ?_⟩
  rw [e,renAsSub,subSeal,closedIn,renAsSub]

theorem Shot.spine {z : A} (h : Shot i c f m (FrontierResearch.spine z k)) :
    m = FrontierResearch.spine z k := by
  induction k generalizing m with
  | zero => cases h; rfl
  | succ k ih =>
    cases h with
    | ap l u => cases l; rw [ih u]; rfl

theorem Shot.tagEq (h : Shot i c f m (BohmSeed.tag k)) : m = BohmSeed.tag k := by
  cases h with
  | abs a => exact congrArg lam a.spine

theorem Shot.zeroEq (h : Shot i c f m Probes.loopZero) : m = Probes.loopZero := by
  cases h with
  | ap a b => rw [a.tagEq,b.tagEq]; rfl

theorem Shot.guardEq (h : Shot i c f m (guard i)) : m = guard i := by
  cases h with
  | ap a b => rw [a.zeroEq,b.tagEq]; rfl

theorem prepGuard (i : Nat) (f : A) : prepare f (guard i) = guard i := guardSub _ _

theorem laterShot (h : Red (put (guardBody i c) f m) n) :
    ∃ u, Shot i c f u n ∧ Beta (prepare f m) (prepare f u) := by
  obtain ⟨u,t,g⟩ := (install i c f m).follow h
  exact ⟨u,g,(again f m).sound.symm.trans (Probes.subRed _ t).sound⟩

#print axioms bagClosed
#print axioms laterShot

def Prior (i : Nat) (c : Stages.Data) (j : Nat) (b : Body) :=
  Fuel none (prepare none b) ∧
  (Beta (prepare none b) (fresh ·ₗ prepare none b) ∨
    ∃ (p : Nat) (u v z : Body),
      Beta (prepare none u) (prepare none b) ∧
      Beta (prepare none v) (it fresh (p+1) (prepare none b)) ∧
      Red (put (guardBody i c) none u) z ∧ Red (put (guardBody i c) none v) z ∧
      nodes z < j)

def Printer (i : Nat) (c : Stages.Data) :=
  ∀ (j : Nat) (X : Closed),
    Red (Stages.entry c j) (bag X) ∨ Red (Stages.twice c j) (bag X) →
    ∃ b : Body, Red (put (guardBody i c) none b) (closedIn X) ∧ Prior i c j b

def Earlier (i : Nat) (c : Stages.Data) (q : Nat) :=
  ∀ {A : Type} {f : A} {z m n : T A}, nodes z < q → Shot i c f m z → Shot i c f n z →
    Near i f (prepare f m) (prepare f n)

theorem Earlier.compare (h : Earlier i c q) (e : nodes t < q)
    (a : Red (put (guardBody i c) f m) t) (b : Red (put (guardBody i c) f n) t) :
    Near i f (prepare f m) (prepare f n) := by
  obtain ⟨_,u,x⟩ := laterShot a
  obtain ⟨_,v,y⟩ := laterShot b
  exact (h e u v).move x.symm y.symm

theorem Earlier.quiet (h : Earlier i c q) (e : k ≤ q) (a : Prior i c k b) :
    Absent (prepare none b) := by
  rcases a.2 with w | ⟨p,u,v,z,l,r,m,n,t⟩
  · exact defaultClear w
  exact ((h.compare (Nat.lt_of_lt_of_le t e) m n).move l r).positive

theorem prepCopy (f : A) (b : Body) : prepare f (copy f b) = copy f (prepare none b) := by
  rw [copy,prepare,subRen,copy,prepare,renSub]
  congr 1
  funext u
  cases u with
  | none => simp [FixedTraces.Put.set,longRen]
  | some a => cases a

theorem putCopy (d : Body) (f : A) (b : Body) :
    put d f (copy f b) = copy f (put d none b) := by
  rw [copy,put,subRen,copy,put,renSub]
  congr 1
  funext u
  cases u with
  | none => simp [FixedTraces.Put.set,closedRen]
  | some a => cases a

theorem Earlier.print (a : Printer i c) (h : Earlier i c q) (e : k ≤ q)
    (g : nodes (bag x) < q) (w : Red (put (guardBody i c) f m) x)
    (r : Red (closedIn (Stages.entry c k)) (bag x) ∨
      Red (closedIn (Stages.twice c k)) (bag x)) :
    Never f (prepare f m) := by
  have t : ∃ Z : Closed, (Red (Stages.entry c k) (bag Z) ∨
      Red (Stages.twice c k) (bag Z)) ∧ x = closedIn Z := by
    rcases r with r|r
    · obtain ⟨_,l,s⟩ := bagClosed r
      exact ⟨_,.inl l,s⟩
    obtain ⟨_,l,s⟩ := bagClosed r
    exact ⟨_,.inr l,s⟩
  obtain ⟨X,p,rfl⟩ := t
  obtain ⟨b,u,v⟩ := a k X p
  have d : Red (put (guardBody i c) f (copy f b)) (closedIn X) := by
    rw [putCopy,copy]
    simpa only [closedRen] using (u.map (f:=ren (fun _ => f)) (fun s => s.rename _))
  have k' : nodes (closedIn (A:=A) X) < q := by
    simp only [bag,nodes,nodesRen] at g
    omega
  have t' := h.compare k' w d
  rw [prepCopy] at t'
  exact t'.block v.1 (h.quiet e v)

#print axioms Earlier.quiet
#print axioms Earlier.print

open FixedTraces.Stage (entry twice)
def BoundedList (c : Stages.Data) :=
  ∀ {A : Type} {x y r : T A}, Red (L c x) r → Red (L c y) r →
    ∃ w z, (w = y ∨ ∃ j, j ≤ nodes r ∧ (w = entry c j ∨ w = twice c j)) ∧
      Red x z ∧ Red w z ∧ nodes z < nodes r

theorem Earlier.both (a : Printer i c) (u : BoundedList c) (h : Earlier i c q)
    (e : nodes t < q)
    (l : Red (L c (bag (put (guardBody i c) f m))) t)
    (r : Red (L c (bag (put (guardBody i c) f n))) t) :
    Near i f (var f ·ₗ prepare f m) (var f ·ₗ prepare f n) := by
  obtain ⟨_,_,p,y,z,j⟩ := u l r
  obtain ⟨w,rfl,g⟩ := bagRed y
  have b := Nat.lt_trans j e
  rcases p with rfl | ⟨k,s,v⟩
  · obtain ⟨x,p,t⟩ := bagRed z
    cases bagInj p
    have d : nodes w < q := by
      simp only [bag,nodes,nodesRen] at b
      omega
    exact (Clash.near .v).ap (h.compare d g t)
  have no := h.print a (k:=k) (Nat.le_of_lt (Nat.lt_of_le_of_lt s e)) b g (by
    rcases v with v|v
    · left
      rw [v,entry,FixedTraces.Select.indexLift] at z
      exact z
    · right
      rw [v,twice,FixedTraces.Select.indexLift] at z
      exact z)
  exact (Clash.cross no).near

theorem compareRaw (a : Printer i c) (u : BoundedList c) (h : Earlier i c (nodes t))
    (l : Shot i c f m t) (r : Shot i c f n t) : Near i f (prepare f m) (prepare f n) := by
  cases l with
  | atom b =>
    cases r
    rw [prepOther b]
    exact Clash.near .v
  | abs b =>
    cases r with
    | abs e =>
      rw [prepLam,prepLam]
      exact (h (by rw [nodes]; omega) b e).abs
  | ap v w =>
    cases r with
    | ap v' w' =>
      rw [prepApp,prepApp]
      exact (h (by rw [nodes]; omega) v v').ap (h (by rw [nodes]; omega) w w')
    | call =>
      rw [v.guardEq,prepApp,prepGuard]
      exact (Clash.near .made).move .refl (prepCall _ _).sound.symm
  | call p =>
    cases r with
    | ap w _ =>
      rw [w.guardEq,prepApp f (guard _),prepGuard]
      exact (Clash.near .lost).move (prepCall _ _).sound.symm .refl
    | call s =>
      exact (h.both a u (by rw [nodes]; omega) p s).move (prepCall _ _).sound.symm
        (prepCall _ _).sound.symm

theorem everySize (a : Printer i c) (u : BoundedList c) (q : Nat) : Earlier i c q := by
  induction q using Nat.strongRecOn with
  | ind _ ih =>
    intro A f t m n e l r
    exact compareRaw a u (ih _ e) l r

#print axioms Earlier.both
#print axioms everySize

theorem preparedDelta (f : A) : Red (delta (long f)) (delta (var f)) := by
  exact .lam (.lam (.step Head.root.par .refl))

theorem prepareShow (f : A) (d k : Nat) (X : Closed) :
    Red (prepare f (showAt f d k (closedIn X))) (showAt f d k (closedIn X)) := by
  induction d with
  | zero =>
    change Red (prepare f (go (var f) (tag k (closedIn X)))) _
    rw [prepare,goSub,stampSub,closedSub]
    change Red (go (prepare f (var f)) (tag k (closedIn X))) _
    rw [prepVar]
    exact .app (.app (preparedDelta _) (preparedDelta _)) .refl
  | succ d ih =>
    exact (prepCall _ _).trans (.app .refl ih)

theorem allLists (c : Stages.Data) : BoundedList c := fun a b => P28Slot.pick a b



open Injective (OneToOne Periodic periodicCongr itAdd cancelPeriodic)
open P28Free (atOp)

variable {j : Nat} {C D Z H : Closed} {c' : Stages.Data}
theorem tailReturn (a : OneToOne C) (h : Periodic C X) (e : Beta X (C ·ₗ Y)) :
    Periodic C Y := by
  obtain ⟨p,r⟩ := periodicCongr .refl e h
  have t := itAdd C 1 (p+1) Y
  rw [Nat.add_comm] at t
  change _ = it C (p+1) (C ·ₗ Y) at t
  rw [← t] at r
  exact ⟨p,a _ _ r⟩

theorem dual (z : i ≠ j) (l : OneToOne (target i c)) (r : OneToOne (target j c'))
    (w : Periodic (target i c) (atOp b (target i c)))
    (v : Periodic (target j c') (atOp b (target j c'))) : Fuel none b := by
  intro n
  induction n generalizing b with
  | zero => exact ⟨_,.refl⟩
  | succ n ih =>
    obtain ⟨p,x⟩ := w
    obtain ⟨q,y⟩ := v
    obtain ⟨u,t⟩ := P28Free.peel (p:=b) (u:=L c (bag (var none)))
      (v:=L c' (bag (var none))) z (X:=it (target i c) p (atOp b (target i c)))
      (Y:=it (target j c') q (atOp b (target j c'))) x.symm y.symm
    have e (F : Closed) : Beta (atOp b F) (F ·ₗ atOp u F) := (P28Free.red t).sound
    obtain ⟨_,g⟩ := ih (b:=u) (tailReturn l ⟨p,x⟩ (e _)) (tailReturn r ⟨q,y⟩ (e _))
    exact ⟨_,t.sound.trans (.app .refl g)⟩

theorem returnsFuel (h : Beta b (fresh ·ₗ b)) : Fuel none b := by
  intro n
  induction n with
  | zero => exact ⟨_,.refl⟩
  | succ n ih =>
    obtain ⟨_,w⟩ := ih
    exact ⟨_,h.trans (.app .refl w)⟩

theorem asList (c : Stages.Data) (X : Closed) :
    Beta (Stages.classifier c ·ₗ X) (L c X) := by
  have t := supply (lam (Stages.body c)) X
  rw [outL,closedSelf] at t
  exact t.sound

theorem asTarget (i : Nat) (c : Stages.Data) (X : Closed) :
    Beta (target i c ·ₗ X) (guard i ·ₗ (Stages.classifier c ·ₗ bag X)) := by
  have t := targetStep X i c
  rw [closedSelf] at t
  exact t.sound.trans (.app .refl (asList c _).symm)

theorem guardedInjection (a : ∀ k, Beta (Stages.entry c k) (Stages.twice c k)) :
    OneToOne (target i c) := by
  intro X Y t
  have w := (asTarget _ _ _).symm.trans (t.trans (asTarget _ _ _))
  have b := ClosedChoices.Orbit.cancelArg (FiniteTemplates.Guard.inert _) w
  have e := (Links.injectiveIff _).mpr a _ _ b
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,rfl,u⟩ := bagRed l
  obtain ⟨_,g,v⟩ := bagRed r
  cases bagInj g
  exact u.sound.trans v.sound.symm

#print axioms dual
#print axioms guardedInjection

abbrev Lists := Nat → Stages.Data
def point (C : Lists) (i : Nat) := target i (C i)
def input (Y : Closed) : Body := closedIn Y ·ₗ fresh

def Trial (C : Lists) (i k : Nat) (Y : Closed) :=
  Beta Y Stages.Y ∨ ∃ (j p : Nat) (z : Closed), i ≠ j ∧
    Periodic (point C j) (Y ·ₗ point C j) ∧ Red (Y ·ₗ point C i) z ∧
    Red (it (point C i) (p+1) (Y ·ₗ point C i)) z ∧ nodes z < k

def Supplies (C : Lists) :=
  ∀ (i k : Nat), ∃ (Y D G : Closed), Trial C i k Y ∧ Beta D Y ∧ Beta G Stages.Y ∧
    Path (Stages.entry (C i) k) (bag (D ·ₗ point C i)) ∧
    Path (Stages.twice (C i) k) (bag (G ·ₗ point C i))

variable {family : Lists}

theorem thetaReturns (Z : Closed) : Periodic Z (Stages.Y ·ₗ Z) :=
  ⟨0,(Stages.fixedUnroll _).red.sound.symm⟩

theorem Trial.returns (e : Trial family i k Y) :
    Periodic (point family i) (Y ·ₗ point family i) := by
  rcases e with e | ⟨_,p,_,_,_,a,b,_⟩
  · exact periodicCongr .refl (.app e.symm .refl) (thetaReturns _)
  exact ⟨p,b.sound.trans a.sound.symm⟩

theorem Supplies.links (h : Supplies family) (i k : Nat) :
    Beta (Stages.entry (family i) k) (Stages.twice (family i) k) := by
  obtain ⟨Y,D,G,u,v,w,l,r⟩ := h i k
  let F := point family i
  have a : Beta (Stages.entry (family i) k) (bag (Y ·ₗ F)) :=
    l.red.sound.trans (packCongr (.app v .refl))
  have b : Beta (Stages.twice (family i) k) (bag (Stages.Y ·ₗ F)) :=
    r.red.sound.trans (packCongr (.app w .refl))
  have e : Beta (F ·ₗ (Y ·ₗ F)) (F ·ₗ (Stages.Y ·ₗ F)) := by
    refine (asTarget _ _ _).trans (Beta.trans (.app .refl ?_) (asTarget _ _ _).symm)
    exact (Beta.app .refl a.symm).trans ((Links.realize _ _).trans (.app .refl b))
  exact a.trans ((packCongr (cancelPeriodic u.returns (thetaReturns _) e)).trans b.symm)

theorem Supplies.monic (h : Supplies family) (i : Nat) : OneToOne (point family i) :=
  guardedInjection (h.links i)

theorem asInput (Y : Closed) : prepare none (input Y) = closedIn Y ·ₗ long none := by
  rw [input,prepApp,prepare,closedSub,fresh,prepVar]

theorem inputEq (v : Beta X Y) : Beta (prepare none (input X)) (prepare none (input Y)) := by
  rw [asInput,asInput]
  exact .app (weaken v Empty.elim) .refl

theorem inputAt (Y : Closed) (r : Body) :
    Beta (atOp (prepare none (input Y)) (lam r)) (Y ·ₗ lam r) := by
  rw [asInput,atOp,sub,closedSub,closedSelf]
  apply Beta.app .refl
  change Beta (lam (ren some (lam r) ·ₗ var none)) (lam r)
  exact .lam (ClosedChoices.Mark.underBinder r)

theorem defaultFPC :
    Beta (prepare none (input Stages.Y)) (fresh ·ₗ prepare none (input Stages.Y)) := by
  rw [asInput]
  change Beta (Stages.Y ·ₗ long none) _
  exact (Stages.fixedUnroll _).red.sound.trans Beta.root

theorem inputFuel (a : Supplies family) (u : Trial family i k Y) :
    Fuel none (prepare none (input Y)) := by
  have t := u.returns
  rcases u with h | ⟨j,_,_,z,w,_⟩
  · exact (returnsFuel defaultFPC).move (inputEq h.symm)
  exact dual z (a.monic i) (a.monic j)
    (periodicCongr .refl (inputAt _ _).symm t) (periodicCongr .refl (inputAt _ _).symm w)

#print axioms Supplies.monic
#print axioms inputFuel

theorem putInput (r : Body) (Y : Closed) :
    put r none (input Y) = closedIn (Y ·ₗ lam r) := by
  rw [input,appPut,put,closedSub,fresh,putF]
  rfl

theorem putMany (r b : Body) (k : Nat) :
    put r none (it fresh k b) = it (closedIn (lam r)) k (put r none b) := by
  rw [put,itSub]
  change it (put r none (var none)) _ _ = _
  rw [putF]
  rfl

theorem prepMany (b : Body) (k : Nat) :
    Red (prepare none (it fresh k b)) (it fresh k (prepare none b)) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (prepCall _ _).trans (.app .refl ih)

theorem Trial.paid (t : Trial family i k Y) (a : Supplies family) (h : Beta D Y) :
    Prior i (family i) k (input D) := by
  have v := inputEq h
  refine ⟨(inputFuel a t).move v.symm,?_⟩
  rcases t with e | ⟨_,p,z,_,_,l,r,b⟩
  · have u := inputEq (h.trans e)
    exact .inl (u.trans (defaultFPC.trans (.app .refl u.symm)))
  right
  refine ⟨p,input Y,it fresh (p+1) (input Y),closedIn z,v.symm,
    (prepMany _ _).sound.trans (iterEq _ _ v.symm),?_,?_,?_⟩
  · rw [putInput]
    exact l.map (fun v => v.rename Empty.elim)
  · rw [putMany,putInput]
    have w : Red (closedIn (it (point family i) (p+1) (Y ·ₗ point family i)) : Body)
        (closedIn z) := r.map (fun v => v.rename Empty.elim)
    simp only [closedIn,renAsSub,itSub] at w ⊢
    exact w
  · rwa [closedIn,nodesRen]

theorem suppliesOne (h : Trial family i k Y) (a : Supplies family)
    (e : Beta D Y) (l : Path Z (bag (D ·ₗ point family i))) (r : Red Z (bag X)) :
    ∃ b : Body, Red (put (guardBody i (family i)) none b) (closedIn X) ∧
      Prior i (family i) k b := by
  have w := Canonical.through l r
  obtain ⟨_,s,v⟩ := bagRed w
  cases bagInj s
  refine ⟨input D,?_,h.paid a e⟩
  rw [putInput]
  exact v.map (fun t => t.rename Empty.elim)

theorem Supplies.printer (a : Supplies family) (i : Nat) : Printer i (family i) := by
  intro k X t
  obtain ⟨Y,D,G,u,v,w,l,r⟩ := a i k
  rcases t with t|t
  · exact suppliesOne u a v l t
  · exact suppliesOne (Y:=Stages.Y) (.inl .refl) a w r t

theorem coherent (F X : Closed) (d k p : Nat) :
    Beta (emitter d k X ·ₗ F) (it F p (emitter d (k+p) X ·ₗ F)) :=
  (emits _ _ _ _).trans ((backward _ _ _ _ _).trans (iterEq _ _ (emits _ _ _ _).symm))

#print axioms Supplies.printer
#print axioms coherent

theorem asPut (r m : Body) :
    put r none m = closedIn (atOp m (lam r)) := by
  simp only [put,atOp,closedIn,renSub]
  congr 1
  funext a
  cases a with
  | none => simp only [FixedTraces.Put.set, ↓reduceIte]
  | some a => cases a

theorem Supplies.near (a : Supplies family) (i : Nat) (m n : Body)
    (b : Beta (atOp m (point family i)) (atOp n (point family i))) :
    Near i none (prepare none m) (prepare none n) := by
  have t := weaken b (Empty.elim : Empty → Option Empty)
  change Beta (closedIn (atOp m (lam (guardBody i (family i)))) : Body)
    (closedIn (atOp n (lam (guardBody i (family i))))) at t
  rw [←asPut,←asPut] at t
  obtain ⟨z,l,r⟩ := churchRosser.mp t
  exact Earlier.compare (everySize (a.printer i) (allLists _) (nodes z + 1))
    (Nat.lt_succ_self _) l r

#print axioms Supplies.near

namespace Keyed
open Stages
open FiniteTemplates.Term (operator subOperator)
open FiniteTemplates.Program (key strip stripSub wrapped openKey)
open Canonical (box subBox)
variable {α δ : Type}

theorem literal (m : Stages.Data) (i : Nat) :
    operator i m.e m.s m.d m.t = target i m := by
  have u : (some : Empty → Option Empty) = Empty.elim := by funext a; cases a
  simp only [operator,FiniteTemplates.Term.shell,w,u]
  rfl

def record (i : Nat) (e s d t p : T α) := box (p ·ₗ operator i e s d t)

theorem recordSub (σ : α → T δ) (i : Nat) (e s d t p : T α) :
    sub σ (record i e s d t p) =
      record i (sub σ e) (sub σ s) (sub σ d) (sub σ t) (sub σ p) := by
  simp only [record,subBox,sub,subOperator]

def bodyAt (i : Nat) (e p s d t : T α) :=
  record i (w e) (w s) (w d) (w t) (w p ·ₗ strip (var none))

def bind (i : Nat) (p s d t : Closed) :=
  lam (lam (bodyAt i (var none) (w p) (w s) (w d) (w t)))

def tied (m : Stages.Data) (i : Nat) : Stages.Data :=
  let s := FiniteTemplates.Program.wrap m.s
  let d := FiniteTemplates.Program.wrap m.d
  let t := key m.t
  ⟨Stages.Y ·ₗ bind i m.e s d t,s,d,t⟩

def showAt (m : Stages.Data) (i : Nat) :=
  let c := tied m i
  bodyAt i c.e m.e c.s c.d c.t

theorem ready (m : Stages.Data) (i : Nat) : Path (tied m i).e (lam (showAt m i)) := by
  apply (fixedUnroll _).trans
  apply Path.step .root
  simp only [bodyAt,showAt,tied,sub,recordSub,w,BohmSeed.shift,up,plug,cancel,stripSub]
  exact .refl

theorem print (m : Stages.Data) (i : Nat) (X : Closed) :
    sub (plug X) (showAt m i) =
      bag (m.e ·ₗ strip X ·ₗ target i (tied m i)) := by
  simp only [showAt,bodyAt,recordSub,w,cancel,sub,plug,stripSub]
  rw [record,literal]
  rfl

theorem run (m : Stages.Data) (i : Nat) (X : Closed) :
    Path ((tied m i).e ·ₗ X) (bag (m.e ·ₗ strip X ·ₗ target i (tied m i))) := by
  rw [← print]
  exact (Stages.left (ready _ _) _).trans (.step .root .refl)

theorem idx (m : Stages.Data) (i k : Nat) :
    Beta (index (tied m i) k) (key (index m k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact wrapped _ ih

theorem dbl (m : Stages.Data) (i k : Nat) :
    Beta ((tied m i).d ·ₗ index (tied m i) k) (key (m.d ·ₗ index m k)) :=
  wrapped _ (idx _ _ _)

def compile (C : Lists) : Lists := fun i => tied (C i) i

def Decoded (C : Lists) :=
  ∀ (i k : Nat), ∃ (M : Closed), Trial (compile C) i k M ∧
    Beta (Stages.entry (C i) k) M ∧ Beta (Stages.twice (C i) k) Stages.Y

theorem decoded {C : Lists} (u : Decoded C) : Supplies (compile C) := by
  intro i k
  obtain ⟨M,q,a,b⟩ := u i k
  refine ⟨M,_,_,q,?_,?_,run (C i) i _,run (C i) i _⟩
  · exact (Beta.app .refl (openKey (idx _ _ _))).trans a
  exact (Beta.app .refl (openKey (dbl _ _ _))).trans b

def defaults (C : Lists) : Lists :=
  fun i => { C i with e := FrontierResearch.const Stages.Y }

theorem available (C : Lists) : Decoded (defaults C) := by
  intro i k
  exact ⟨Stages.Y,.inl .refl,FrontierResearch.constApply _ _,FrontierResearch.constApply _ _⟩

#print axioms literal
#print axioms run
#print axioms decoded
#print axioms available
end Keyed

namespace Keyed

def layers (i : Nat) (c : Stages.Data) : Nat → Closed → Closed
  | 0, x => x
  | p+1, x => guard i ·ₗ L c (bag (layers i c p x))

theorem place (i : Nat) (c : Stages.Data) (p : Nat) (x : Closed) :
    Red (it (target i c) p x) (layers i c p x) := by
  induction p with
  | zero => exact .refl
  | succ p ih =>
    have t := targetStep (it (target i c) p x) i c
    rw [closedSelf] at t
    exact t.trans (.app .refl (moveList _ ih))

def Accepted (C : Lists) (i k : Nat) (Y : Closed) :=
  Beta Y Stages.Y ∨ ∃ (j p : Nat) (z : Closed), i ≠ j ∧
    Periodic (point C j) (Y ·ₗ point C j) ∧ Red (Y ·ₗ point C i) z ∧
    Red (layers i (C i) (p+1) (Y ·ₗ point C i)) z ∧ nodes z < k

def Schedule (C : Lists) :=
  ∀ (i k : Nat), ∃ (M : Closed), Accepted (compile C) i k M ∧
    Beta (Stages.entry (C i) k) M ∧ Beta (Stages.twice (C i) k) Stages.Y

theorem schedule {C : Lists} (u : Schedule C) : Supplies (compile C) := by
  apply decoded
  intro i k
  obtain ⟨M,q,a,b⟩ := u i k
  refine ⟨M,?_,a,b⟩
  rcases q with q | ⟨j,p,z,d,t,w,r,e⟩
  · exact .inl q
  exact .inr ⟨j,p,z,d,t,w,(place _ _ _ _).trans r,e⟩

#print axioms place
#print axioms schedule
end Keyed

namespace Keyed
def num (k : Nat) : Closed := lam (lam (it (var (some none)) k (var none)))
def succ : Closed :=
  lam (lam (lam (var (some none) ·ₗ
    (var (some (some none)) ·ₗ var (some none) ·ₗ var none))))

def raw (D : Nat → Closed) : Lists :=
  fun i => ⟨D i,succ,FrontierResearch.const (num 0),num 0⟩

theorem renIter (r : A → B) (k : Nat) (m n : T A) :
    ren r (it m k n) = it (ren r m) k (ren r n) := by
  simp only [renAsSub,itSub]

theorem numeral (k : Nat) (m n : T A) :
    Beta (closedIn (num k) ·ₗ m ·ₗ n) (it m k n) := by
  simp only [closedIn,num,ren,renIter,Option.map]
  apply Beta.trans (Beta.app Beta.root .refl)
  simp only [sub,itSub,up,plug]
  apply Beta.trans Beta.root
  rw [itSub,cancel]; exact .refl

theorem advance (k : Nat) : Beta (succ ·ₗ num k) (num (k+1)) := by
  apply Beta.trans Beta.root
  simp only [sub,up,plug]
  apply Beta.lam
  apply Beta.lam
  refine Beta.app .refl ?_
  have h : ren some (ren some (num k)) =
      (closedIn (num k) : T (Option (Option Empty))) := by
    rw [renRen]
    unfold closedIn
    congr 1
    funext a
    cases a
  rw [h]
  exact numeral _ _ _

theorem address (D : Nat → Closed) (i k : Nat) :
    Beta (Stages.index (raw D i) k) (num k) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans (advance _)

def Checks (D : Nat → Closed) :=
  ∀ (i k : Nat), ∃ (M : Closed), Beta (D i ·ₗ num k) M ∧
    (k = 0 → Beta M Stages.Y) ∧ Accepted (compile (raw D)) i k M

theorem checked {D : Nat → Closed} (u : Checks D) : Supplies (compile (raw D)) := by
  apply schedule
  intro i k
  obtain ⟨M,a,_,q⟩ := u i k
  obtain ⟨N,b,g,_⟩ := u i 0
  exact ⟨M,q,(Beta.app .refl (address _ _ _)).trans a,
    (Beta.app .refl (constApply (num 0) _)).trans (b.trans (g rfl))⟩

#print axioms advance
#print axioms checked
end Keyed

def Deep (F X : Closed) := ∀ n : Nat, ∃ t, Beta X (it F n t)

theorem Deep.move {F : Closed} (u : Deep F X) (e : Beta X Y) : Deep F Y := by
  intro n
  obtain ⟨t,h⟩ := u n
  exact ⟨t,e.symm.trans h⟩

theorem Deep.tail {F : Closed} (u : Deep F X) (e : Beta X (F ·ₗ Y))
    (l : OneToOne F) : Deep F Y := by
  intro n
  obtain ⟨t,h⟩ := u (n+1)
  exact ⟨t,l _ _ (e.symm.trans h)⟩

theorem Deep.cycle {F : Closed} (l : OneToOne F) (e : Periodic F X) :
    Deep F X := by
  intro n
  induction n generalizing X with
  | zero => exact ⟨_,.refl⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := e
    obtain ⟨t,u⟩ := ih (X:=it F p X) (tailReturn l ⟨p,h⟩ h.symm)
    exact ⟨t,h.symm.trans (.app .refl u)⟩

theorem freeDeep (z : i ≠ j) (l : OneToOne (target i c)) (r : OneToOne (target j c'))
    (w : Deep (target i c) (atOp b (target i c)))
    (v : Deep (target j c') (atOp b (target j c'))) : Fuel none b := by
  intro n
  induction n generalizing b with
  | zero => exact ⟨_,.refl⟩
  | succ n ih =>
    obtain ⟨p,x⟩ := w 1
    obtain ⟨q,y⟩ := v 1
    obtain ⟨u,t⟩ := P28Free.peel (p:=b) (u:=L c (bag (var none)))
      (v:=L c' (bag (var none))) z (X:=p) (Y:=q) x y
    have e (F : Closed) : Beta (atOp b F) (F ·ₗ atOp u F) := (P28Free.red t).sound
    obtain ⟨_,g⟩ := ih (b:=u) (w.tail (e _) l) (v.tail (e _) r)
    exact ⟨_,t.sound.trans (.app .refl g)⟩

theorem recoverDeep (a : Supplies family) (z : i ≠ j)
    (w : Deep (point family i) (X ·ₗ point family i))
    (v : Deep (point family j) (X ·ₗ point family j)) :
    Fuel none (prepare none (input X)) :=
  freeDeep z (a.monic i) (a.monic j) (w.move (inputAt _ _).symm) (v.move (inputAt _ _).symm)

theorem atInput (X F : Closed) : atOp (input X) F = X ·ₗ F := by
  rw [atOp,input,sub,closedSub,closedSelf]; rfl

theorem noOrbit (a : Supplies family) (i : Nat)
    (w : Periodic (point family i) (X ·ₗ point family i)) :
    Absent (prepare none (input X)) := by
  obtain ⟨p,t⟩ := w
  have b : Beta (atOp (input X) (point family i))
      (atOp (it fresh (p+1) (input X)) (point family i)) := by
    rw [atInput,atOp,itSub]
    change Beta _ (it (point family i) (p+1) (atOp (input X) (point family i)))
    rw [atInput]
    exact t.symm
  exact ((a.near _ _ _ b).move .refl (prepMany _ _).sound).positive

#print axioms recoverDeep
#print axioms noOrbit

theorem atDisplay (F X : Closed) (d k : Nat) :
    atOp (showAt none d k (closedIn X)) F = march F d k X := by
  rw [atOp,showAt,itSub,goSub,stampSub,closedSub,closedSelf]; rfl

theorem matchAt (a : Supplies family) (z : i ≠ j) (q : normal Y = true)
    (h : Beta (X ·ₗ point family i) (emitter d k Y ·ₗ point family i))
    (v : Deep (point family j) (X ·ₗ point family j)) :
    Beta (prepare none (input X)) (showAt none d k (closedIn Y)) := by
  have b : Beta (atOp (showAt none d k (closedIn Y)) (point family i))
      (atOp (input X) (point family i)) := by
    rw [atDisplay,atInput]
    exact (h.trans (emits _ _ _ _)).symm
  have t := (a.near _ _ _ b).move (prepareShow _ _ _ _).sound .refl
  have r : Deep (point family i) (X ·ₗ point family i) :=
    fun p => ⟨_,h.trans (coherent _ _ _ _ p)⟩
  exact (t.visible (recoverDeep a z r v) ⟨d,k,Y,q,.refl⟩).symm

theorem emitters (a : Supplies family) (i : Nat) (q : normal X = true)
    (h : Beta (emitter d k X ·ₗ point family i) (emitter e l Y ·ₗ point family i)) :
    k+e = l+d ∧ Beta X Y := by
  have b : Beta (atOp (showAt none d k (closedIn X)) (point family i))
      (atOp (showAt none e l (closedIn Y)) (point family i)) := by
    rw [atDisplay,atDisplay]
    exact (emits _ _ _ _).symm.trans (h.trans (emits _ _ _ _))
  have g := (a.near _ _ _ b).move (prepareShow _ _ _ _).sound (prepareShow _ _ _ _).sound
  have deep : Fuel none (showAt none e l (closedIn Y)) := (growFuel (none : Option Empty) (tag l (closedIn Y))).repeat e
  obtain ⟨v,u⟩ := offset (g.visible deep ⟨d,k,X,q,.refl⟩)
  have f := DuplicationGroups.Context.applySub u (fun _ => ident)
  rw [closedSub,closedSub,closedSelf,closedSelf] at f
  exact ⟨v,f⟩

#print axioms matchAt
#print axioms emitters

open P28Clean (Lit Seen Often Clear useLong observeClear unbound onProbe sole)
open P28Cover (Covered)
theorem litBody (q : normal X = true) :
    Lit (showAt none d k (closedIn X) : Body) := by
  induction d with
  | zero =>
    have h : normal (delta (fresh)) = true := rfl
    have e : Seen (delta fresh ·ₗ delta fresh) :=
      ⟨_,.step (openDelta _).par .refl,.inl ⟨_,rfl⟩⟩
    exact .ap (.ap (.nf h) (.nf h) e) (.nf (tagNormal ((normalRen _ _).trans q) _))
      ⟨_,grow _ _,.inr ⟨none,.app .var⟩⟩
  | succ d ih =>
    exact .ap (.nf rfl) ih ⟨_,.refl,.inr ⟨none,.app .var⟩⟩

theorem litStage (q : normal X = true) :
    Often (showAt none d k (closedIn X) : Body) := by
  intro t r
  obtain ⟨_,_,u,w⟩ := cofinal r
  rw [Rigid.eq (normalRigid (show normal (closedIn X : Body) = true from
    (normalRen _ _).trans q)) w] at u
  exact ⟨_,u,litBody q⟩

theorem asLong (X : Closed) : useLong X = prepare none (input X) := by
  rw [asInput,P28Clean.useLong]
  have z : (some : Empty → Option Empty) = Empty.elim := by funext a; cases a
  rw [z]
  rfl

theorem recoverVisible (a : Supplies family) (z : i ≠ j) (q : normal Y = true)
    (h : Beta (X ·ₗ point family i) (emitter d k Y ·ₗ point family i))
    (v : Deep (point family j) (X ·ₗ point family j)) : Clear X := by
  apply observeClear
  rw [asLong]
  exact (litStage q).move (matchAt a z q h v).symm

#print axioms litBody
#print axioms litStage
#print axioms recoverVisible

variable {r n s : Nat} {U V : Closed}

def Row (C : Lists) (i j d k : Nat) (Y X : Closed) :=
  normal Y = true ∧ Beta (X ·ₗ point C i) (emitter d k Y ·ₗ point C i) ∧
    Deep (point C j) (X ·ₗ point C j)

theorem Row.clear (a : Supplies family) (z : i ≠ j) (h : Row family i j d k Y X) :
    Clear X := recoverVisible a z h.1 h.2.1 h.2.2

theorem single (a : Supplies family) (z : i ≠ j)
    (b : Covered H r) (u : r ≤ n)
    (h : Row family i j d k Y (it H n X)) : Unique H := by
  have t := h.clear a z
  have e := P28Clean.once b u t (X:=X) .refl (H ·ₗ X)
  have w := itAdd H 1 n X
  rw [Nat.add_comm] at w
  exact ⟨_,(congrArg (fun x => Beta x (it H n X)) w).mpr e,sole b u t (X:=X) .refl⟩

theorem openLate (a : Supplies family) (z : i ≠ j)
    (b : Covered H r) (u : r ≤ n)
    (h : Row family i j d k Y (D ·ₗ it H n X)) (t : T A) :
    Beta (closedIn D ·ₗ it (closedIn H) n t) (closedIn (D ·ₗ it H n X)) :=
  unbound b u (h.clear a z) (D:=D) (X:=X) .refl t

theorem laterConstant (a : Supplies family) (z : i ≠ j)
    (b : Covered H r) (u : r ≤ n)
    (h : Row family i j d k Y (D ·ₗ it H n X))
    (v : n ≤ s) (Z : Closed) : Beta (D ·ₗ it H s Z) (D ·ₗ it H n X) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [Nat.add_comm n w,itAdd]
  exact P28Clean.freeze b u (h.clear a z) (D:=D) (X:=X) .refl _

theorem lateOffset (a : Supplies family) (z : i ≠ j)
    (b : Covered H r) (u : r ≤ n)
    (h : Row family i j d k Y (D ·ₗ it H n X))
    (v : n ≤ s)
    (w : Beta (D ·ₗ it H s U ·ₗ point family i) (emitter e l V ·ₗ point family i)) :
    k+e = l+d ∧ Beta Y V :=
  emitters a i h.1 (h.2.1.symm.trans ((Beta.app (laterConstant a z b u h v U).symm
    .refl).trans w))

#print axioms single
#print axioms openLate
#print axioms laterConstant
#print axioms lateOffset

theorem Row.noCycle (a : Supplies family) (z : i ≠ j) (h : Row family i j d k Y X)
    (l : Nat) : ¬ Periodic (point family l) (X ·ₗ point family l) := by
  intro t
  exact noOrbit a l t ⟨d,k,Y,h.1,matchAt a z h.1 h.2.1 h.2.2⟩

theorem cannotAdvance (a : Supplies family) (z : i ≠ j)
    (b : Covered H r) (u : r ≤ n)
    (h : Row family i j d k Y (D ·ₗ it H n X))
    (v : n ≤ s) (U : Closed) (l p : Nat) :
    ¬ Beta (D ·ₗ it H s U ·ₗ point family l)
        (it (point family l) (p+1) (D ·ₗ it H n X ·ₗ point family l)) := by
  intro w
  exact h.noCycle a z l ⟨p,w.symm.trans (.app (laterConstant a z b u h v U) .refl)⟩

def Moves (family : Lists) (H : Closed) :=
  ∀ r : Nat, ∃ (i j d k l p n s : Nat) (D X Y U : Closed), r ≤ n ∧ n ≤ s ∧ i ≠ j ∧
    Row family i j d k Y (D ·ₗ it H n X) ∧
    Beta (D ·ₗ it H s U ·ₗ point family l)
      (it (point family l) (p+1) (D ·ₗ it H n X ·ₗ point family l))

theorem noCover (a : Supplies family) (m : Moves family H) (r : Nat) :
    ¬ Covered H r := by
  intro b
  obtain ⟨i,j,d,k,l,p,n,s,D,X,Y,U,u,v,z,h,w⟩ := m r
  exact cannotAdvance a z b u h v U l p w

#print axioms Row.noCycle
#print axioms cannotAdvance
#print axioms noCover

open P28Clean (Short E leafShort useVar shortRead Away readBinder)

theorem cleanShort (h : ¬ Uses f m) : Short f m := by
  intro n e
  induction e with
  | front => exact (h (show Uses _ _ from Or.inl rfl)).elim
  | leaf => rfl
  | ap _ _ ih jh =>
    rw [ih (fun u => h (.inl u)),jh (fun u => h (.inr u))]
  | abs _ ih => exact congrArg _ (ih h)

theorem deltaShort (f : A) : Short f (delta (var f)) := by
  apply P28Clean.Short.lam
  · apply P28Clean.Short.lam
    · apply P28Clean.Short.app (leafShort _ _)
      exact cleanShort (by simp [turn,ren,Uses])
    intro h
    cases h
  intro h
  cases h

theorem displayShort (f : A) (d k : Nat) (X : Closed) :
    Short f (showAt f d k (closedIn X)) := by
  induction d with
  | zero =>
    change Short f (go (var f) (tag k (closedIn X)))
    rw [closedIn,←tagRenamed]
    exact ((deltaShort f).app (deltaShort f)).app
      (cleanShort (avoids (fun i => nomatch i) (tag k X)))
  | succ _ ih => exact (leafShort _ _).app ih

theorem notSingle (f : A) (d k : Nat) (x : T A) : showAt f d k x ≠ var f := by
  cases d <;> intro t <;> cases t

theorem displayAway (d k : Nat) (x : Body) : Away (showAt none d k x) := by
  intro t r
  obtain ⟨l,y,h,_⟩ := cofinal r
  refine ⟨_,h,?_⟩
  generalize d + l = n
  intro w e
  cases n with
  | zero =>
    have u : tag (k+l) y = fresh := (T.app.inj e).2
    generalize k+l = p at u
    cases p <;> cases u
  | succ n => exact notSingle _ n (k+l) y (T.app.inj e).2

theorem exactInput (h : Beta (prepare none (input X)) (showAt none d k (closedIn Y))) :
    Beta X (emitter d k Y) := by
  rw [←asLong] at h
  refine readBinder (shortRead h ?_) (displayAway _ _ _)
  intro z r
  obtain ⟨l,y,t,v⟩ := cofinal r
  obtain ⟨_,_,rfl⟩ := Recurrence.unrename _ v
  exact ⟨_,t,displayShort _ _ _ _⟩

#print axioms displayShort
#print axioms displayAway
#print axioms exactInput

theorem named (a : Supplies family) (z : i ≠ j) (q : normal Y = true) :
    Row family i j d k Y X ↔ Beta X (emitter d k Y) := by
  constructor
  · intro h
    exact exactInput (matchAt a z q h.2.1 h.2.2)
  intro t
  exact ⟨q,.app t .refl,fun n => ⟨_,(Beta.app t .refl).trans (coherent _ _ _ _ n)⟩⟩

theorem oneProbeInsufficient (family : Lists) (z : i ≠ j) (d k : Nat) (Y : Closed) :
    ∃ U V : Closed, Beta (U ·ₗ point family i) (emitter d k Y ·ₗ point family i) ∧
      Beta (V ·ₗ point family i) (emitter d k Y ·ₗ point family i) ∧
      ¬ Beta U V ∧ ¬ Deep (point family j) (U ·ₗ point family j) := by
  let R := emitter d k Y ·ₗ point family i
  have t : ¬ Deep (point family j) R := by
    intro w
    obtain ⟨x,e⟩ := w 1
    have q := coherent (point family i) Y d k 1
    have b := q.symm.trans e
    exact P28Free.diff z _ _
      ((asTarget _ _ _).symm.trans (b.trans (asTarget _ _ _)))
  refine ⟨FrontierResearch.const R,emitter d k Y,constApply _ _,.refl,?_,?_⟩
  · intro b
    have g : Deep (point family j) (emitter d k Y ·ₗ point family j) :=
      fun n => ⟨_,coherent _ _ _ _ n⟩
    exact t (g.move ((Beta.app b.symm .refl).trans (constApply _ _)))
  exact fun h => t (h.move (constApply _ _))

theorem notNF (N : Closed) (v : normal N = true) :
    ¬ Beta (emitter d k Y) N := by
  intro b
  obtain ⟨_,r,w⟩ := churchRosser.mp b
  rw [Rigid.eq (normalRigid v) w] at r
  obtain ⟨m,rfl,u⟩ := Shorten.binder r
  obtain ⟨l,y,t,_⟩ := cofinal u
  have h : normal m = true := v
  have z := Rigid.eq (normalRigid h) t
  rw [←z] at h
  have g : ∀ a : Nat, HasRedex (showAt none a (k+l) y) := by
    intro a
    induction a with
    | zero => exact .left (.root _ _)
    | succ _ ih => exact .right ih
  exact noRedex h (g _)

theorem coveredPoint (a : Supplies family) (z : i ≠ j)
    (b : Covered H r) (h : Row family i j d k Y X) (p : Fixed H X) :
    ∀ Z : Closed, Fixed H Z → Beta Z (emitter d k Y) := by
  intro Z e
  exact (sole b (Nat.le_refl _) (h.clear a z) (P28Clean.stay p r) _ e).trans
    ((named a z h.1).mp h)

theorem openNamed (a : Supplies family) (z : i ≠ j)
    (b : Covered H r) (u : r ≤ n)
    (h : Row family i j d k Y (D ·ₗ it H n X)) (t : T A) :
    Beta (closedIn D ·ₗ it (closedIn H) n t) (closedIn (emitter d k Y)) :=
  (openLate a z b u h t).trans (weaken ((named a z h.1).mp h) Empty.elim)

#print axioms named
#print axioms oneProbeInsufficient
#print axioms notNF
#print axioms coveredPoint
#print axioms openNamed

theorem renSome_ne_varNone (y : T A) :
    ren some y ≠ (var none : T (Option A)) := by
  intro e
  induction y with
  | var x => simp only [ren] at e; cases e
  | app l r ihl ihr => simp only [ren] at e; cases e
  | lam b ih => simp only [ren] at e; cases e

theorem renSome_ne_appVarNone (y : T A) (a : Option A) :
    ren some y ≠ (var a ·ₗ var none : T (Option A)) := by
  induction y with
  | var x => simp only [ren]; intro e; cases e
  | app l r ihl ihr =>
    simp only [ren]
    intro e
    exact renSome_ne_varNone r (T.app.inj e).2
  | lam b ih => simp only [ren]; intro e; cases e

theorem turnCounterexample (i : Nat) (f : Unit) :
    ∃ x n, Clash i f (turn x) n ∧
      ¬ ∃ y, n = turn y ∧ Clash i f x y := by
  let x : T Unit := guard i ·ₗ closedIn ident
  let n : T Unit := lam (var none ·ₗ (var (some f) ·ₗ var none))
  have hr : Clash i (some f) (ren some x)
      (var (some f) ·ₗ var none) := by
    unfold x
    simp only [ren, guardRen]
    exact Clash.made
  have h : Clash i f (turn x) n := by
    unfold turn
    apply Clash.abs
    apply Clash.ap
    · exact Clash.v
    · exact hr
  refine ⟨x, n, h, ?_⟩
  rintro ⟨y, eq, _⟩
  have bodyEq := T.lam.inj eq
  have rightEq := (T.app.inj bodyEq).2
  exact renSome_ne_appVarNone y (some f) rightEq.symm

theorem markCounterexample (i : Nat) (f : Unit) :
    ∃ x n, Clash i f (mark x) n ∧
      ¬ ∃ y, n = mark y ∧ Clash i f x y := by
  let x : T Unit := guard i ·ₗ closedIn ident
  let n : T Unit := lam ((var none ·ₗ var none) ·ₗ (var (some f) ·ₗ var none))
  have hr : Clash i (some f) (ren some x)
      (var (some f) ·ₗ var none) := by
    unfold x
    simp only [ren, guardRen]
    exact .made
  have h : Clash i f (mark x) n := by
    unfold mark
    apply Clash.abs
    apply Clash.ap
    · apply Clash.ap <;> exact Clash.v
    · exact hr
  refine ⟨x, n, h, ?_⟩
  rintro ⟨y, eq, _⟩
  have bodyEq := T.lam.inj eq
  have appEq := T.app.inj bodyEq
  have rightEq := appEq.2
  exact renSome_ne_appVarNone y (some f) rightEq.symm

#print axioms turnCounterexample
#print axioms markCounterexample

end FrontierResearch.P28Rise
```
