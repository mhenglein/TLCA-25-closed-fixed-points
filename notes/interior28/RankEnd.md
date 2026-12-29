# Offsets of two histories in one raw term · Lean input

28 December 2026 · [Reproduction](actions-replay.md)

[Argument](offsets.md). Includes the guard, shift, erased work, comparison and first-error induction. The interface at the end keeps the list, earlier joins and productivity explicit.

SHA-256 `c5da85bb56ddb3bedbb109afff9b885f56bef8e5b4a0348657d1981241756a16`

```lean
import FrontierResearch.FiniteTemplates.Guard
import FrontierResearch.Size13Audit.Cycles
import FrontierResearch.ClosedChoices.Mark
import FrontierResearch.ZeroReturn.Sequence
import FrontierResearch.DuplicationGroups.Chooser

namespace FrontierResearch.P28Rise
open T Factor BohmSeed
open WeakHead (Head Path Below)
open FrontierResearch.FastestPoint.Development (dev devRen)
open FrontierResearch.Injective (it itSub itCongr)
open Bohm (closedIn closedSub closedSelf)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {x y t s m n u v : T A} {f : A} {d e k l p q : Nat}

def turn (x : T A) := Probes.loopZero ·ₗ Probes.loopZero ·ₗ x
def wrap : Nat → T A → T A
  | 0,x => x
  | k+1,x => turn (wrap k x)
def body (f h : T A) := lam (ren some f ·ₗ (ren some h ·ₗ ren some h ·ₗ turn (var none)))
def delta (f : T A) := lam (body (ren some f) (var none))
def go (f t : T A) := delta f ·ₗ delta f ·ₗ t
def tag (k : Nat) (x : T A) := wrap k (Probes.loopZero ·ₗ x)
def showAt (f : A) (d k : Nat) (x : T A) := it (var f) d (go (var f) (tag k x))

theorem turnSub (σ : A → T B) (t : T A) : sub σ (turn t) = turn (sub σ t) := by
  rfl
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
  rfl
theorem tagDev (k : Nat) (x : T A) : dev (tag k x) = tag k (dev x) := by
  induction k with
  | zero => rfl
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
  obtain ⟨_,_,p,_,_,e⟩ := ClosedChoices.Orbit.separate
    (Address.inertApp (ClosedChoices.Mark.zero A) Probes.loopZero) a
  rwa [← (T.app.inj p).2] at e

theorem tagStepEq (a : Red (tag k x) (tag l y)) : k = l ∧ Red x y := by
  have z : Rigid (Probes.loopZero : T A) :=
    Probes.inertRigid (s:=fun _:Unit=>Probes.loopZero) (fun _=>.inr rfl) ()
  induction k generalizing l with
  | zero =>
    have u := ClosedChoices.Mark.zero A
    cases l with
    | zero =>
      obtain ⟨_,_,p,_,_,e⟩ := ClosedChoices.Orbit.separate u a
      rw [← (T.app.inj p).2] at e
      exact ⟨rfl,e⟩
    | succ _ =>
      obtain ⟨_,_,p,_,h,_⟩ := ClosedChoices.Orbit.separate u a
      rw [Rigid.eq z h] at p
      cases p
  | succ k ih =>
    cases l with
    | zero =>
      obtain ⟨_,_,p,_,h,_⟩ := ClosedChoices.Orbit.separate
        (Address.inertApp (ClosedChoices.Mark.zero A) Probes.loopZero) a
      obtain ⟨_,_,e,_,w,_⟩ := ClosedChoices.Orbit.separate (ClosedChoices.Mark.zero A) h
      rw [e,Rigid.eq z w] at p
      cases p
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
def Display (m : Body) := ∃ d k x, Beta m (showAt none d k x)
def Matches (p q : Body) :=
  ∀ d k x, Red p (showAt none d k x) → ∃ y, Red q (showAt none d k y)

theorem noReturn {y r s : Body} (a : Beta y r) (b : Beta (it fresh (p+1) y) s)
    (w : Matches r s) : ¬ Display y := by
  rintro ⟨d,k,x,e⟩
  obtain ⟨j,u,z,_⟩ := finish (a.symm.trans e)
  obtain ⟨v,t⟩ := w _ _ _ z
  have g := (iterEq fresh (p+1) (a.trans z.sound)).symm.trans (b.trans t.sound)
  unfold fresh at g
  rw [raise] at g
  have h := (offset g).1
  omega

theorem defaultClear {m : Body} (a : Beta m (fresh ·ₗ m)) : ¬ Display m :=
  fun ⟨_,_,_,d⟩ => noPeriod (p := 0) d a

def aligned (p q : Body) :=
  ∀ d k x, Red p (showAt none d k x) → ∃ y, Red q (showAt none d k y) ∧
    ∀ X Y : Closed, x = closedIn X → y = closedIn Y → x = y

theorem closedTail {p q : Body} {X Y : Closed}
    (a : Red (showAt none d k (closedIn X)) p) (b : Red (showAt none e l (closedIn Y)) q)
    (w : aligned p q) : k + e = l + d ∧ Beta X Y := by
  obtain ⟨i,x,t,v⟩ := cofinal a
  obtain ⟨y,h,g⟩ := w _ _ _ t
  obtain ⟨_,s,r⟩ := toDisplay (b.trans h)
  obtain ⟨_,_,u⟩ := Recurrence.unrename _ v
  obtain ⟨_,_,z⟩ := Recurrence.unrename _ r
  have eq := g _ _ u z
  rw [eq] at v
  have E := DuplicationGroups.Context.applySub (v.sound.trans r.sound.symm) (fun _ => ident)
  rw [closedSub,closedSub,closedSelf,closedSelf] at E
  exact ⟨by omega,E⟩

#print axioms noReturn
#print axioms defaultClear
#print axioms closedTail

open FiniteTemplates.Guard (guard guardSub guardRen)
open Relevant (Uses)

def Absent (m : Body) := ¬ Display m
def copy (f : A) (m : Body) : T A := ren (fun _ => f) m

theorem absentRed {a b : Body} (h : Absent a) (r : Red a b) : Absent b := by
  rintro ⟨d,k,x,w⟩
  exact h ⟨d,k,x,r.sound.trans w⟩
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
  | cross {A : Type} {f : A} {a : Body} {n : T A} :
      Absent a → Clash i f (var f ·ₗ copy f a) (var f ·ₗ n)

variable {i : Nat}

theorem Clash.rename (h : Clash i f m n) (g : A → B) :
    Clash i (g f) (ren g m) (ren g n) := by
  induction h generalizing B with
  | v => exact .v
  | ap _ _ l r => exact .ap (l _) (r _)
  | abs _ ih => exact .abs (ih (Option.map g))
  | lost => simp only [ren,guardRen]; exact .lost
  | made => simp only [ren,guardRen]; exact .made
  | cross t => simp only [ren,copyRen]; exact .cross t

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
  | cross t => simp only [sub,l,r,copySub l]; exact .cross t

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
    | @cross _ _ x _ t =>
      cases a
      obtain ⟨y,e,g⟩ := Recurrence.unrename x (Red.step b .refl)
      rw [g]
      exact ⟨_,.refl _,.cross (absentRed t e)⟩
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

theorem Clash.dbl {z : T A} (h : Clash i f (lam (var none ·ₗ var none)) z) :
    z = lam (var none ·ₗ var none) := by
  cases h with
  | abs r =>
    cases r with
    | ap l u => cases l; cases u; rfl

theorem Clash.zero (h : Clash i f Probes.loopZero n) : n = Probes.loopZero := by
  cases h with
  | ap l u => rw [l.dbl,u.dbl]; rfl

theorem Clash.twice (h : Clash i f (Probes.loopZero ·ₗ Probes.loopZero) n) :
    n = Probes.loopZero ·ₗ Probes.loopZero := by
  cases h with
  | ap l u => rw [l.zero,u.zero]

theorem Clash.stamp (h : Clash i f (turn x) n) :
    ∃ y, n = turn y ∧ Clash i f x y := by
  cases h with
  | ap l u => exact ⟨_,by rw [l.twice]; rfl,u⟩

theorem Clash.stamps (h : Clash i f (tag k x) n) :
    ∃ y, n = tag k y ∧ Clash i f x y := by
  induction k generalizing n with
  | zero =>
    cases h with
    | ap l u => exact ⟨_,by rw [l.zero]; rfl,u⟩
  | succ k ih =>
    obtain ⟨_,rfl,u⟩ := h.stamp
    obtain ⟨_,e,g⟩ := ih u
    exact ⟨_,congrArg turn e,g⟩

#print axioms Clash.stamps

def Bad (i : Nat) (m : T A) := ∃ z, m = lam (lam (guard i ·ₗ z))

def core : T (Option (Option A)) :=
  var (some none) ·ₗ var (some none) ·ₗ turn (var none)

theorem noCore (a : Body) :
    core ≠ copy (some (some f)) a := by
  intro p
  have t : Uses (some none) (core : T (Option (Option A))) := .inl (.inl rfl)
  rw [p] at t
  exact avoids (z:=some none) (g:=fun _ => some (some f)) (fun _ e => nomatch e) a t

theorem Clash.coreEq {z : T (Option (Option A))}
   (h : Clash i (some (some f)) core z) : z = core := by
  cases h with
  | ap l u =>
    obtain ⟨_,rfl,e⟩ := u.stamp
    cases l with
    | ap l r => cases l; cases r; cases e; rfl

theorem Clash.neck {z b : T (Option (Option A))}
   (h : Clash i (some (some f)) (var (some (some f)) ·ₗ b) z) (e : core = b) :
    z = var (some (some f)) ·ₗ core ∨ ∃ w, z = guard i ·ₗ w := by
  cases h with
  | ap l u => cases l; subst b; rw [u.coreEq]; exact .inl rfl
  | lost => exact .inr ⟨_,rfl⟩
  | @cross _ _ a _ _ => exact (noCore a e).elim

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
  obtain ⟨d,k,x,e⟩ := h
  suffices w : Fuel none (showAt none d k x) from w.move e.symm
  clear e
  induction d with
  | zero => exact growFuel _ _
  | succ _ ih => exact ih.add

#print axioms Fuel.next
#print axioms Display.fuel

theorem Clash.grows (r : Clash i f (go (var f) (tag k x)) n) (h : Fuel f n) :
    ∃ y, n = go (var f) (tag k y) ∧ Clash i f x y := by
  cases r with
  | ap v t =>
    cases v with
    | ap l u =>
      rcases l.half with e | e
      · rw [e] at h ⊢
        rcases u.half with z | z
        · obtain ⟨_,q,s⟩ := t.stamps
          rw [z,q]
          exact ⟨_,rfl,s⟩
        · exact (h.next.block z).elim
      · exact (h.block e).elim

theorem Clash.front {r s : Body} (v : Clash i none (fresh ·ₗ r) s)
    (a : Display r) (h : Fuel none s) :
    ∃ t, s = fresh ·ₗ t ∧ Clash i none r t ∧ Fuel none t := by
  cases v with
  | ap l u => cases l; exact ⟨_,rfl,u,h.tail⟩
  | lost => exact h.stop.elim
  | cross e =>
    rw [copyId] at a
    exact (e a).elim

theorem Clash.carry {x q : Body} (r : Clash i none (showAt none d k x) q)
    (h : Fuel none q) : ∃ y, q = showAt none d k y ∧ Clash i none x y := by
  induction d generalizing q with
  | zero => exact r.grows h
  | succ d ih =>
    obtain ⟨_,g,s,a⟩ := r.front ⟨d,k,x,.refl⟩ h
    obtain ⟨_,w,z⟩ := ih s a
    rw [g,w]
    exact ⟨_,rfl,z⟩

theorem transfer {r s : Body} (v : Clash i none r s) (h : Fuel none s) : aligned r s := by
  intro d k x a
  obtain ⟨_,w,g⟩ := v.playRed a
  obtain ⟨y,e,b⟩ := g.carry (h.move w.sound)
  rw [e] at w
  refine ⟨y,w,?_⟩
  rintro X Y rfl rfl
  exact sameClosed b (avoids (fun i => nomatch i) X) (avoids (fun i => nomatch i) Y)

theorem exactCarry {r s : Body} (v : Clash i none r s) (h : Fuel none s) : Matches r s := by
  intro d k x a
  obtain ⟨y,w,_⟩ := transfer v h d k x a
  exact ⟨y,w⟩

theorem inherits {r s : Body} (v : Clash i none r s) (h : Fuel none s) (e : Display r) :
    Display s := by
  obtain ⟨d,k,x,a⟩ := e
  obtain ⟨j,_,z,_⟩ := finish a
  obtain ⟨y,t⟩ := exactCarry v h _ _ _ z
  exact ⟨d+j,k+j,y,t.sound⟩

#print axioms transfer
#print axioms inherits

abbrev Readings := Nat → Body → Prop

inductive PairTrace (i : Nat) (P : Readings) (q : Nat) :
    {A : Type} → A → T A → T A → Prop where
  | v {A : Type} {f x : A} : PairTrace i P q f (var x) (var x)
  | ap {A : Type} {f : A} {m n p r : T A} :
      PairTrace i P q f m p → PairTrace i P q f n r →
      PairTrace i P q f (m ·ₗ n) (p ·ₗ r)
  | abs {A : Type} {f : A} {m n : T (Option A)} :
      PairTrace i P q (some f) m n → PairTrace i P q f (lam m) (lam n)
  | lost {A : Type} {f : A} {m n : T A} :
      PairTrace i P q f (var f ·ₗ m) (guard i ·ₗ n)
  | made {A : Type} {f : A} {m n : T A} :
      PairTrace i P q f (guard i ·ₗ m) (var f ·ₗ n)
  | split {A : Type} {f : A} {a b : Body} {n : T A} {j : Nat} :
      j < q → P j b → PairTrace i P q none a b →
      PairTrace i P q f (var f ·ₗ copy f a) (var f ·ₗ n)

variable {P : Readings}
def Ready (P : Readings) := ∀ j b, P j b → Fuel none b
def Checked (i : Nat) (P : Readings) := ∀ j b, P j b →
  Beta b (fresh ·ₗ b) ∨ ∃ (p : Nat) (r s : Body),
    Beta b r ∧ Beta (it fresh (p+1) b) s ∧ PairTrace i P j none r s
def SafeBelow (P : Readings) (q : Nat) := ∀ j, j < q → ∀ b, P j b → Absent b

theorem PairTrace.protect (h : PairTrace i P q f m n) (a : Ready P)
    (w : SafeBelow P q) : Clash i f m n := by
  induction h with
  | v => exact .v
  | ap _ _ l r => exact .ap l r
  | abs _ ih => exact .abs ih
  | lost => exact .lost
  | made => exact .made
  | split t e _ ih =>
    exact .cross (fun g => w _ t _ e (inherits ih (a _ _ e) g))

theorem Fuel.repeat (h : Fuel f m) (p : Nat) : Fuel f (it (var f) p m) := by
  induction p with
  | zero => exact h
  | succ _ ih => exact ih.add

theorem noPrint (a : Ready P) (w : Checked i P) (j : Nat) (b : Body)
    (g : P j b) : Absent b := by
  induction j using Nat.strongRecOn generalizing b with
  | ind j ih =>
    rcases w _ _ g with h | ⟨p,r,s,l,u,h⟩
    · exact defaultClear h
    · have v := h.protect a ih
      exact noReturn l u (exactCarry v (((a _ _ g).repeat _).move u))

theorem PairTrace.sound (h : PairTrace i P q f m n) (a : Ready P)
    (w : Checked i P) : Clash i f m n :=
  h.protect a fun j _ => noPrint a w j

#print axioms PairTrace.sound

variable {F X Y : Closed}
def march (F : Closed) (d k : Nat) (X : Closed) : Closed := it F d (go F (tag k X))
def emitter (d k : Nat) (X : Closed) : Closed := lam (showAt none d k (closedIn X))

theorem stampSub (σ : A → T B) (k : Nat) (x : T A) :
    sub σ (tag k x) = tag k (sub σ x) := by
  induction k with
  | zero => rfl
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

theorem congruent (F : Closed) (d k : Nat) (g : Beta X Y) :
    Beta (march F d k X) (march F d k Y) := by
  have a : Beta (tag k X) (tag k Y) := by
    induction k with
    | zero => exact .app .refl g
    | succ k ih => exact .app .refl ih
  exact iterEq _ _ (.app .refl a)

theorem samePhase (F : Closed) (h : k + e = l + d) (v : Beta X Y) :
    Beta (march F d k X) (march F e l Y) := by
  have a := ticks F X d k e
  rw [h,Nat.add_comm d e] at a
  exact a.trans ((congruent _ _ _ v).trans (ticks F Y e l d).symm)

def Recorded (F : Closed) (i : Nat) (P : Readings) :=
  ∀ (d k e l : Nat) (X Y : Closed), Beta (march F d k X) (march F e l Y) →
    ∃ (q : Nat) (r s : Body), Red (showAt none d k (closedIn X)) r ∧
      Red (showAt none e l (closedIn Y)) s ∧ PairTrace i P q none r s

structure Record (F : Closed) (i : Nat) (P : Readings) : Prop where
  ready : Ready P
  checked : Checked i P
  recorded : Recorded F i P

theorem Record.exact (z : Record F i P) :
    Beta (march F d k X) (march F e l Y) ↔ k+e = l+d ∧ Beta X Y := by
  refine ⟨?_,fun h => samePhase F h.1 h.2⟩
  intro t
  obtain ⟨_,_,_,a,b,c⟩ := z.recorded _ _ _ _ _ _ t
  have h : Display (showAt none e l (closedIn Y)) := ⟨_,_,_,.refl⟩
  exact closedTail a b (transfer (c.sound z.ready z.checked) (h.fuel.move b.sound))

theorem act (F X : Closed) (d k p : Nat) :
    it F p (march F d k X) = march F (d+p) k X := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg (app F) ih

theorem Record.nonperiodic (z : Record F i P) (X : Closed) (d k p : Nat) :
    ¬ Beta (march F d k X) (it F (p+1) (march F d k X)) := by
  rw [act]
  intro b
  have h := (z.exact.mp b).1
  omega

theorem backward (F X : Closed) (d k p : Nat) :
    Beta (march F d k X) (it F p (march F d (k+p) X)) := by
  rw [act]
  exact ticks F X d k p

#print axioms emits
#print axioms Record.exact
#print axioms Record.nonperiodic
#print axioms backward

open Recurrence (nodes nodesRen)
inductive Part : {A : Type} → T A → T A → Prop where
  | here {A : Type} {m : T A} : Part m m
  | left {A : Type} {m n p : T A} : Part m p → Part (m ·ₗ n) p
  | right {A : Type} {m n p : T A} : Part n p → Part (m ·ₗ n) p
  | under {A : Type} {m : T (Option A)} {n : T A} :
      Part m (ren some n) → Part (lam m) n

theorem Part.support (h : Part m n) {z : A} (u : Uses z n) : Uses z m := by
  induction h with
  | here => exact u
  | left _ ih => exact .inl (ih u)
  | right _ ih => exact .inr (ih u)
  | under _ ih => exact ih (u.rename some)

theorem Part.bound (h : Part m n) : nodes n ≤ nodes m := by
  induction h with
  | here => exact Nat.le_refl _
  | left _ ih | right _ ih => rw [nodes]; omega
  | under _ ih => rw [nodesRen] at ih; rw [nodes]; omega

abbrev Picks := ∀ {A : Type}, T A → T A → Prop
inductive Read (i : Nat) (take : Picks) : {A : Type} → A → T A → T A → Prop where
  | v {A : Type} {f x : A} : Read i take f (var x) (var x)
  | ap {A : Type} {f : A} {m n v w : T A} :
      Read i take f m v → Read i take f n w → Read i take f (m ·ₗ n) (v ·ₗ w)
  | abs {A : Type} {f : A} {m n : T (Option A)} :
      Read i take (some f) m n → Read i take f (lam m) (lam n)
  | old {A : Type} {f : A} {d x v : T A} :
      take d x → Part d x → Read i take f x v →
      Read i take f (guard i ·ₗ d) (var f ·ₗ v)

variable {take : Picks}
theorem Read.support (h : Read i take f m n) {z : A} (u : Uses z n) :
    z = f ∨ Uses z m := by
  induction h with
  | v => exact .inr u
  | ap _ _ ih jh =>
    rcases u with e|e
    · exact (ih e).imp_right Or.inl
    · exact (jh e).imp_right Or.inr
  | abs _ ih =>
    exact (ih (z:=some _) u).imp_left Option.some.inj
  | old _ t _ ih =>
    rcases u with e|e
    · exact .inl e
    · exact (ih e).imp_right fun g => .inr (t.support g)

theorem sameRen {a b : A → B} (h : ∀ z, Uses z m → a z = b z) : ren a m = ren b m := by
  induction m generalizing B with
  | var z => exact congrArg var (h z rfl)
  | app _ _ ih jh =>
    rw [ren,ren,ih (a:=a) (b:=b) (fun z u => h z (.inl u)),jh (a:=a) (b:=b) (fun z u => h z (.inr u))]
  | lam _ ih =>
    apply congrArg lam
    apply ih
    rintro (_|z) w
    · rfl
    simp only [Option.map,h z w]

def alone (n : T A) : Body := ren (fun _ => none) n

theorem Read.closed (h : Read i take f m n) (t : ∀ z, ¬ Uses z m) :
    copy f (alone n) = n := by
  rw [copy,alone,renRen]
  suffices w : ren (fun _ => f) n = ren id n by
    rw [renAsSub (f := id)] at w
    change ren _ n = sub var n at w
    rwa [subId] at w
  apply sameRen
  intro z a
  exact ((h.support a).resolve_right (t z)).symm

#print axioms Read.closed

theorem PairTrace.rename (a : PairTrace i P q f m n) (g : A → B) :
    PairTrace i P q (g f) (ren g m) (ren g n) := by
  induction a generalizing B with
  | v => exact .v
  | ap _ _ ih jh => exact .ap (ih g) (jh g)
  | abs _ ih => exact .abs (ih (Option.map g))
  | lost => simp only [ren,guardRen]; exact .lost
  | made => simp only [ren,guardRen]; exact .made
  | split b e t _ => simp only [ren,copyRen]; exact .split b e t

theorem Read.spineEq {z : A} (h : Read i take f (spine z k) n) :
    n = spine z k := by
  induction k generalizing n with
  | zero => cases h; rfl
  | succ k ih =>
    cases h with
    | ap l u => cases l; rw [ih u]; rfl

theorem Read.tagEq (h : Read i take f (BohmSeed.tag k) n) : n = BohmSeed.tag k := by
  cases h with
  | abs a => exact congrArg lam a.spineEq

theorem Read.zeroEq (h : Read i take f Probes.loopZero n) : n = Probes.loopZero := by
  cases h with
  | ap a b => rw [a.tagEq,b.tagEq]; rfl

theorem Read.guardEq (h : Read i take f (guard i) n) : n = guard i := by
  cases h with
  | ap a b => rw [a.zeroEq,b.tagEq]; rfl

def Crossing (i : Nat) (take : Picks) (P : Readings) :=
  ∀ {A : Type} (f : A) (d x y : T A), take d x → Part d x → take d y → Part d y → x ≠ y →
    (∀ z, ¬ Uses z x) ∧ ∃ (j : Nat) (b : Body), j ≤ nodes (guard i ·ₗ d) ∧
      P j b ∧ Read i take f x (copy f b)

theorem Read.compare (a : Crossing i take P) (h : Read i take f m n)
    (e : Read i take f m t) (b : nodes m < q) : PairTrace i P q f n t := by
  induction h with
  | v => cases e; exact .v
  | abs _ ih =>
    cases e with
    | abs w => exact .abs (ih w (by rw [nodes] at b; omega))
  | ap l _ ih jh =>
    cases e with
    | ap u v =>
      rw [nodes] at b
      exact .ap (ih u (by omega)) (jh v (by omega))
    | old => rw [l.guardEq]; exact .made
  | @old A f d x v u r g ih =>
    cases e with
    | ap l _ => rw [l.guardEq]; exact .lost
    | @old _ _ _ y z w s _e =>
      have k := r.bound
      have k' : nodes x < q := by rw [nodes] at b; omega
      by_cases eq : x = y
      · subst y
        exact .ap .v (ih _e k')
      obtain ⟨cl,j,c,t,p,z'⟩ := a f d x y u r w s eq
      have h := (ih z' k').rename (fun _ => (none : Option Empty))
      rw [copyRen,copyId] at h
      rw [← g.closed cl]
      exact .split (Nat.lt_of_le_of_lt t b) p h

#print axioms Read.compare

def Join (i : Nat) (take : Picks) (q : Nat) (r s : Body) :=
  ∃ t, nodes t < q ∧ Read i take none t r ∧ Read i take none t s

theorem Join.trace {r s : Body} (a : Crossing i take P) (h : Join i take q r s) :
    PairTrace i P q none r s := by
  obtain ⟨_,u,x,y⟩ := h
  exact x.compare a y u

def Gates (i : Nat) (take : Picks) (P : Readings) := ∀ j b, P j b →
  Beta b (fresh ·ₗ b) ∨ ∃ (p : Nat) (r s : Body),
    Beta b r ∧ Beta (it fresh (p+1) b) s ∧ Join i take j r s

def Installs (F : Closed) (i : Nat) (take : Picks) :=
  ∀ (d k e l : Nat) (X Y : Closed), Beta (march F d k X) (march F e l Y) →
    ∃ (q : Nat) (r s : Body), Red (showAt none d k (closedIn X)) r ∧
      Red (showAt none e l (closedIn Y)) s ∧ Join i take q r s

theorem readingRecord (a : Crossing i take P) (g : Gates i take P) (h : Ready P)
    (u : Installs F i take) : Record F i P := by
  refine ⟨h,?_,?_⟩
  · intro j b e
    rcases g _ _ e with v | ⟨p,r,s,l,w,t⟩
    · exact .inl v
    exact .inr ⟨p,r,s,l,w,t.trace a⟩
  · intro d k e l X Y w
    obtain ⟨q,r,s,t,v,z⟩ := u _ _ _ _ _ _ w
    exact ⟨q,r,s,t,v,z.trace a⟩

theorem labeled (a : Crossing i take P) (g : Gates i take P) (h : Ready P)
    (u : Installs F i take) :
    Beta (emitter d k X ·ₗ F) (emitter e l Y ·ₗ F) ↔ k+e = l+d ∧ Beta X Y := by
  have t := (readingRecord a g h u).exact (d:=d) (e:=e) (k:=k) (l:=l) (X:=X) (Y:=Y)
  exact ⟨fun p => t.mp ((emits _ _ _ _).symm.trans (p.trans (emits _ _ _ _))),
    fun p => (emits _ _ _ _).trans ((t.mpr p).trans (emits _ _ _ _).symm)⟩

theorem tracks (z : Record F i P) (H X Y : Closed) (m n : Nat) :
    Beta (emitter d k (it H m X) ·ₗ F) (emitter e l (it H n Y) ·ₗ F) ↔
      k+e = l+d ∧ Beta (it H m X) (it H n Y) := by
  exact ⟨fun t => z.exact.mp ((emits _ _ _ _).symm.trans (t.trans (emits _ _ _ _))),
    fun t => (emits _ _ _ _).trans ((z.exact.mpr t).trans (emits _ _ _ _).symm)⟩

#print axioms readingRecord
#print axioms labeled
#print axioms tracks

end FrontierResearch.P28Rise
```
