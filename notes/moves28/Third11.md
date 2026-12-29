# When does changing the first signal force agreement of labels? · Lean input

29 December 2026 · [Reproduction](signal-replay.md)

[Proof](signal.md). This is the appended fragment. First reconstruct the [Relay9](Relay9.md) input. Inspect width, agree, Ink, fromOpen, reroute, normalLabel, obligation, treeRobust, allPrints, observed and openCase. Full input SHA-256 `62431d228b5a30b8a0b02ecfc3033b1eea88468cc28fa3446de5d78d7ace9ae1`.

SHA-256 `46195c60e7c3ef2f8c55011d6a0c3d88a3237277074b5806d2cbdf9684d9d01e`

```lean
namespace FrontierResearch.Third
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f fill Stream streamStep Checks beginStream beginFill beginAt noTallLam word)
open CurryRow (Chooses Tall)
open Nest (CoveredBy lid Tied)
open Arc (Before After give mark)
open Injective (box project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h g u v x y a b r z t s : Closed} {m n l p q : Body}
  {D : Closed → Prop} {j0 : Bool} {z0 : Closed}

open Cloak (run stopId isTall)
def sig : Closed := o ·ₗ o
def call (h z s : Closed) := run false h z ·ₗ box sig s
def heads (u : Closed) := ∃ a b, Beta u (sig ·ₗ a ·ₗ b)
theorem triple (h z s : Closed) : heads (call h z s) :=
  ⟨_,_,(Cloak.goPath false h z (box sig s)).red.sound.trans
    (.app (.app (Injective.fstBox _ _) .refl) .refl)⟩

theorem arity (g : Beta u sig) (l : Red (u ·ₗ a ·ₗ b) r) :
    ∃ k x y, r = k ·ₗ x ·ₗ y ∧ Beta k sig ∧ Red b y := by
  generalize he : u ·ₗ a ·ₗ b = z at l
  induction l generalizing u a b with
  | refl => exact ⟨_,_,_,he.symm,g,.refl⟩
  | step q _ ih =>
    cases he
    cases q with
    | app k j =>
      cases k with
      | app m _ =>
        obtain ⟨_,_,_,e,f,h⟩ := ih (m.sound.symm.trans g) rfl
        exact ⟨_,_,_,e,f,.step j h⟩
      | root => exact (Cascade.noOneLam g).elim

theorem apart (l : heads x) (q : Tall y) (d : Beta x y) : False := by
  obtain ⟨_,_,g⟩ := l
  obtain ⟨_,_,k⟩ := q
  obtain ⟨_,a,b⟩ := churchRosser.mp ((g.symm.trans d).trans k)
  obtain ⟨_,_,e,_,_⟩ := headOnly _ _ b
  cases e
  obtain ⟨_,_,_,f,r,_⟩ := arity (u := sig) .refl a
  cases (app.inj (app.inj f).1).1
  obtain ⟨_,v,u⟩ := churchRosser.mp r
  obtain ⟨_,e,_⟩ := Cloak.oneOnly u
  cases (Rigid.eq rigO v).symm.trans e

theorem cant (d : Checks u) (l : Beta u (sig ·ₗ a)) : False := by
  have b : heads I := ⟨_,_,(d (var none)).symm.trans (Beta.app l .refl)⟩
  obtain ⟨_,_,g⟩ := b
  obtain ⟨_,i,r⟩ := churchRosser.mp g
  obtain ⟨_,h,_⟩ := binder i
  obtain ⟨_,_,_,e,_,_⟩ := arity (u := sig) .refl r
  cases h.symm.trans e

#print axioms apart
#print axioms cant


def Start (s r : Closed) := ∃ k w, r = k ·ₗ w ∧ Checks k ∧ Red (box sig s) w

def Done (h z s r : Closed) := ∃ u a p, r = u ·ₗ a ·ₗ p ∧ Beta u sig ∧
  Red (ring z (word h z (call h z s)) (call h z s)) p

theorem parts (l : Red (call h z s) r) : Start s r ∨ Done h z s r := by
  rcases beforeRoot (.step (Cloak.goStep false h z) .refl)
      (Cloak.jobStep false h z (box sig s)) l with ⟨_,_,u,k,d⟩|u
  · exact .inl ⟨_,_,u,Cloak.switchCheck k (Cloak.checkRun _ _ _),d⟩
  exact .inr (arity (Injective.fstBox _ _) u)

theorem mixed (d : Start s r) (j : Done h z t r) : False := by
  obtain ⟨_,_,rfl,u,_⟩ := d
  obtain ⟨_,_,_,e,w,_⟩ := j
  cases (app.inj e).1
  exact cant u (.app w .refl)

theorem descend (d : Tall a) (e : Chooses g)
    (l : Red (call h z s) r) (j : Red (call g a t) r) :
    Beta s t ∨ Drop (call h z s) (call g a t) r := by
  rcases parts l with v|v
  · rcases parts j with w|w
    · obtain ⟨_,_,rfl,_,p⟩ := v
      obtain ⟨_,_,i,_,q⟩ := w
      cases (app.inj i).2
      exact .inl (project (p.sound.trans q.sound.symm)).2
    exact (mixed v w).elim
  rcases parts j with w|w
  · exact (mixed w v).elim
  obtain ⟨_,_,_,rfl,_,u⟩ := v
  obtain ⟨_,_,_,i,_,k⟩ := w
  cases (app.inj i).2
  rw [ringClosed] at u k
  obtain ⟨_,_,c,m,n,b⟩ := closedTwoListLook _ _ _ _ _ u k
  rcases c with rfl|c
  · exact .inr ⟨_,m,n,by simp only [bsize]; omega⟩
  have f : Tall (word g a (call g a t)) := by
    have q := isTall (beginStream e) a (call g a t)
    rw [beginFill] at q
    exact q
  have p := m.sound.trans n.sound.symm
  rcases listed _ _ _ c with q|q
  · exact (apart (triple _ _ _) f (p.trans q)).elim
  exact (apart (triple _ _ _) d (p.trans q)).elim

theorem compareAt {r : Closed} (d : Tall a) (e : Chooses g)
    (l : Red (call h z s) r) (j : Red (call g a t) r) : Beta s t := by
  rcases descend d e l j with p|⟨_,v,w,k⟩
  · exact p
  exact compareAt d e v w
termination_by bsize r
decreasing_by exact k

theorem inject (d : Tall a) (e : Chooses g) (k : Beta (call h z s) (call g a t)) :
    Beta s t := by
  obtain ⟨_,l,j⟩ := churchRosser.mp k
  exact compareAt d e l j

#print axioms descend
#print axioms inject


variable {w d0 : Closed}

def High (w u : Closed) := ∃ a b, Beta u (o ·ₗ w ·ₗ a ·ₗ b)
def take (h z y : Closed) := run false h z ·ₗ y

theorem height (h z : Closed) (v : Beta (Injective.fst x) (o ·ₗ w)) :
    High w (take h z x) :=
  ⟨_,_,(Cloak.goPath false h z x).red.sound.trans (.app (.app v .refl) .refl)⟩

theorem width (g : Beta u (o ·ₗ w)) (l : Red (u ·ₗ a ·ₗ b) r) :
    ∃ k x y, r = k ·ₗ x ·ₗ y ∧ Beta k (o ·ₗ w) ∧ Red b y := by
  generalize he : u ·ₗ a ·ₗ b = z at l
  induction l generalizing u a b with
  | refl => exact ⟨_,_,_,he.symm,g,.refl⟩
  | step q _ ih =>
    cases he
    cases q with
    | app k j =>
      cases k with
      | app m _ =>
        obtain ⟨_,_,_,e,f,h⟩ := ih (m.sound.symm.trans g) rfl
        exact ⟨_,_,_,e,f,.step j h⟩
      | root => exact (Cascade.noOneLam g).elim

theorem apartAny (l : High w x) (q : Tall y) (d : Beta x y) : False := by
  obtain ⟨_,_,g⟩ := l
  obtain ⟨_,_,k⟩ := q
  obtain ⟨_,a,b⟩ := churchRosser.mp ((g.symm.trans d).trans k)
  obtain ⟨_,_,e,_,_⟩ := headOnly _ _ b
  cases e
  obtain ⟨_,_,_,f,r,_⟩ := width (u := (o ·ₗ w)) .refl a
  cases (app.inj (app.inj f).1).1
  obtain ⟨_,v,u⟩ := churchRosser.mp r
  obtain ⟨_,e,_⟩ := Cloak.oneOnly u
  cases (Rigid.eq rigO v).symm.trans e

theorem cantAny (d : Checks u) (l : Beta u (o ·ₗ w ·ₗ a)) : False := by
  have b : High w I := ⟨_,_,(d (var none)).symm.trans (Beta.app l .refl)⟩
  obtain ⟨_,_,g⟩ := b
  obtain ⟨_,i,r⟩ := churchRosser.mp g
  obtain ⟨_,h,_⟩ := binder i
  obtain ⟨_,_,_,e,_,_⟩ := width (u := (o ·ₗ w)) .refl r
  cases h.symm.trans e


theorem atMostOne (p : High w x) (q : High d0 x) : Beta w d0 := by
  obtain ⟨_,_,p⟩ := p
  obtain ⟨_,_,q⟩ := q
  obtain ⟨_,l,r⟩ := churchRosser.mp (p.symm.trans q)
  obtain ⟨_,_,_,e,u,_⟩ := width (u := o ·ₗ w) .refl l
  obtain ⟨_,_,_,f,v,_⟩ := width (u := o ·ₗ d0) .refl r
  cases (app.inj (app.inj (e.symm.trans f)).1).1
  exact Cloak.singleLast (u.symm.trans v)

theorem avoid (x : Closed) : ∃ w, (w = I ∨ w = o) ∧ ¬ High w x := by
  by_cases d : High I x
  · exact ⟨o,.inr rfl,fun v => CurryRow.Iapart (atMostOne d v)⟩
  exact ⟨I,.inl rfl,d⟩

#print axioms height
#print axioms apartAny
#print axioms avoid


def Early (s r : Closed) := ∃ k w, r = k ·ₗ w ∧ Checks k ∧ Red s w

def Late (w h z s r : Closed) := ∃ u a p, r = u ·ₗ a ·ₗ p ∧ Beta u (o ·ₗ w) ∧
  Red (ring z (word h z (take h z s)) (take h z s)) p

theorem sides (v : Beta (Injective.fst s) (o ·ₗ w)) (l : Red (take h z s) r) : Early s r ∨ Late w h z s r := by
  rcases beforeRoot (.step (Cloak.goStep false h z) .refl)
      (Cloak.jobStep false h z s) l with ⟨_,_,u,k,d⟩|u
  · exact .inl ⟨_,_,u,Cloak.switchCheck k (Cloak.checkRun _ _ _),d⟩
  exact .inr (width v u)

theorem mix (d : Early s r) (j : Late w h z t r) : False := by
  obtain ⟨_,_,rfl,u,_⟩ := d
  obtain ⟨_,_,_,e,w,_⟩ := j
  cases (app.inj e).1
  exact cantAny u (.app w .refl)

theorem smaller (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (Injective.fst s) (o ·ₗ w)) (c0 : Beta (Injective.fst t) (o ·ₗ w))
    (l : Red (take h z s) r) (j : Red (take g a t) r) :
    Beta s t ∨ Drop (take h z s) (take g a t) r := by
  rcases sides b0 l with v|v
  · rcases sides c0 j with w|w
    · obtain ⟨_,_,rfl,_,p⟩ := v
      obtain ⟨_,_,i,_,q⟩ := w
      cases (app.inj i).2
      exact .inl (p.sound.trans q.sound.symm)
    exact (mix v w).elim
  rcases sides c0 j with w|w
  · exact (mix w v).elim
  obtain ⟨_,_,_,rfl,_,u⟩ := v
  obtain ⟨_,_,_,i,_,k⟩ := w
  cases (app.inj i).2
  rw [ringClosed] at u k
  obtain ⟨_,_,c,m,n,b⟩ := closedTwoListLook _ _ _ _ _ u k
  rcases c with rfl|c
  · exact .inr ⟨_,m,n,by simp only [bsize]; omega⟩
  have f : Tall (word g a (take g a t)) := by
    have q := isTall (beginStream e) a (take g a t)
    rw [beginFill] at q
    exact q
  have p := m.sound.trans n.sound.symm
  rcases listed _ _ _ c with q|q
  · exact (apartAny (height _ _ b0) f (p.trans q)).elim
  obtain ⟨_,_,u⟩ := height h z b0
  exact (d ⟨_,_,(p.trans q).symm.trans u⟩).elim

theorem tighter {r : Closed} (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (Injective.fst s) (o ·ₗ w)) (c0 : Beta (Injective.fst t) (o ·ₗ w))
    (l : Red (take h z s) r) (j : Red (take g a t) r) : Beta s t := by
  rcases smaller d e b0 c0 l j with p|⟨_,v,w,k⟩
  · exact p
  exact tighter d e b0 c0 v w
termination_by bsize r
decreasing_by exact k

theorem agree (d : ¬ High w a) (e : Chooses g)
    (b0 : Beta (Injective.fst s) (o ·ₗ w)) (c0 : Beta (Injective.fst t) (o ·ₗ w)) (k : Beta (take h z s) (take g a t)) :
    Beta s t := by
  obtain ⟨_,l,j⟩ := churchRosser.mp k
  exact tighter d e b0 c0 l j


#print axioms smaller
#print axioms agree


inductive Ink (c : Closed) : {A : Type} → T A → T A → Prop where
  | spot {A : Type} {N : T A} : Red (closedIn c) N → Ink c o (o ·ₗ N)
  | var {A : Type} {x : A} : Ink c (var x) (var x)
  | app {A : Type} {f x g y : T A} : Ink c f g → Ink c x y → Ink c (f ·ₗ x) (g ·ₗ y)
  | lam {A : Type} {f g : T (Option A)} : Ink c f g → Ink c (lam f) (lam g)

variable {c : Closed} {M N P Q : T A}

theorem Ink.rename (a : Ink c M N) (r : A → B) : Ink c (ren r M) (ren r N) := by
  induction a generalizing B with
  | spot h =>
    have k := Generator.renameRed h r
    rw [Twin.closedRen] at k
    exact .spot k
  | var => exact .var
  | app _ _ l k => exact .app (l _) (k _)
  | lam _ g => exact .lam (g (Option.map r))

theorem Ink.subst (a : Ink c M N) {s t : A → T B} (h : ∀ i, Ink c (s i) (t i)) :
    Ink c (sub s M) (sub t N) := by
  induction a generalizing B with
  | @spot A N u =>
    have k := Probes.subRed t u
    rw [closedSub] at k
    exact .spot k
  | var => exact h _
  | app _ _ l k => exact .app (l h) (k h)
  | lam _ g =>
    apply Ink.lam
    apply g
    rintro (_|i)
    · exact .var
    · exact (h i).rename some

theorem Ink.id (M : T A) : Ink c M M := by
  induction M with
  | var => exact .var
  | app _ _ l k => exact .app l k
  | lam _ g => exact .lam g

theorem Ink.pull (h : Ink c M N) (r : Par N P) :
    ∃ q, Par M q ∧ Ink c q P := by
  induction r with
  | var => exact ⟨_,.refl _,h⟩
  | lam b ih =>
    cases h with
    | lam a =>
      obtain ⟨_,v,w⟩ := ih a
      exact ⟨_,.lam v,.lam w⟩
  | app f g l k =>
    cases h with
    | spot e =>
      cases rigO f
      exact ⟨_,.refl _,.spot (e.trans (.step g .refl))⟩
    | app a b =>
      obtain ⟨_,v,w⟩ := l a
      obtain ⟨_,t,u⟩ := k b
      exact ⟨_,.app v t,.app w u⟩
  | root f g l k =>
    cases h with
    | app a b =>
      cases a with
      | lam a =>
        obtain ⟨_,u,v⟩ := l a
        obtain ⟨_,w,z⟩ := k b
        refine ⟨_,.root u w,v.subst ?_⟩
        intro i
        cases i with
        | none => exact z
        | some => exact .var

theorem Ink.liftRed (h : Ink c M N) (r : Red N P) : ∃ q, Red M q ∧ Ink c q P := by
  induction r generalizing M with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.pull a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step u w,z⟩

theorem Ink.push (h : Ink c N M) (r : Par N P) :
    ∃ q, Par M q ∧ Ink c P q := by
  induction r with
  | var => exact ⟨_,.refl _,h⟩
  | lam b ih =>
    cases h with
    | lam a =>
      obtain ⟨_,v,w⟩ := ih a
      exact ⟨_,.lam v,.lam w⟩
  | app f g l k =>
    cases h with
    | spot e =>
      have q := rigO (.app f g)
      rw [q]
      exact ⟨_,.refl _,.spot e⟩
    | app a b =>
      obtain ⟨_,v,w⟩ := l a
      obtain ⟨_,t,u⟩ := k b
      exact ⟨_,.app v t,.app w u⟩
  | root f g l k =>
    cases h with
    | spot e =>
      have q := rigO (.root f g)
      rw [q]
      exact ⟨_,.refl _,.spot e⟩
    | app a b =>
      cases a with
      | lam a =>
        obtain ⟨_,u,v⟩ := l a
        obtain ⟨_,w,z⟩ := k b
        refine ⟨_,.root u w,v.subst ?_⟩
        intro i
        cases i with
        | none => exact z
        | some => exact .var

theorem Ink.move (h : Ink c N M) (r : Red N P) : ∃ q, Red M q ∧ Ink c P q := by
  induction r generalizing M with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.push a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step u w,z⟩


#print axioms Ink.move
#print axioms Ink.liftRed


theorem Ink.leftNormal (h : Ink c M N) (e : normal M = true) : M = N := by
  induction h with
  | spot => cases e
  | var => rfl
  | app _ _ l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp e
    rw [l (Bool.and_eq_true_iff.mp hl).2, r hr]
  | lam _ g => rw [g e]

theorem Ink.rightNormal (h : Ink c M N) (e : normal N = true) : M = N := by
  induction h with
  | spot => cases e
  | var => rfl
  | app _ _ l r =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp e
    rw [l (Bool.and_eq_true_iff.mp hl).2, r hr]
  | lam _ g => rw [g e]

theorem Ink.seeO (h : Ink c o x) : Beta x o ∨ Beta x (o ·ₗ c) := by
  cases h with
  | spot u =>
    rw [closedSelf] at u
    exact .inr (.app .refl u.sound.symm)
  | app l r =>
    rw [←l.leftNormal rfl,←r.leftNormal rfl]
    exact .inl .refl

theorem Ink.copyO (h : Ink c x y) (e : Beta x o) : Beta y o ∨ Beta y (o ·ₗ c) := by
  obtain ⟨_,r,h⟩ := h.move (Cloak.toO e)
  exact h.seeO.imp (r.sound.trans ·) (r.sound.trans ·)

theorem Ink.restore (h : Ink c x y) (e : Beta y s) (k : normal s = true) : Beta x s := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  rw [Rigid.eq (normalRigid k) r] at l
  obtain ⟨_,v,q⟩ := h.liftRed l
  rw [←q.rightNormal k]
  exact v.sound

theorem Ink.observe (h : Ink c x y) (m : Body) : Ink c (fill x m) (fill y m) := by
  apply (Ink.id m).subst
  rintro (_|i)
  · exact h
  cases i

theorem Ink.packet (c s : Closed) : Ink c (box o s) (box (o ·ₗ c) s) := by
  have v : Ink c o (o ·ₗ c) := .spot (by rw [closedSelf]; exact .refl)
  exact .lam (.app (.app .var (v.rename some)) (Ink.id _))

open Injective (fst snd)

theorem Ink.first (h : Ink c x y) : Ink c (fst x) (fst y) :=
  .app h (Ink.id _)
theorem Ink.second (h : Ink c x y) : Ink c (snd x) (snd y) :=
  .app h (Ink.id _)

#print axioms Ink.copyO
#print axioms Ink.restore
#print axioms Ink.packet


def Factors (h z g a : Closed) (q : Body) :=
  ∀ x, Beta (take h z x) (take g a (fill x q))

theorem fromOpen (d : Beta (p ·ₗ q) (Relay.gate false z h))
    (e : Beta p (ren some (run false g a))) : Factors h z g a q := by
  intro x
  have t := Twin.betaSub (plug x) (d.symm.trans (.app e .refl))
  change Beta (fill x (Relay.gate false z h)) _ at t
  rw [Relay.gateAt,sub,cancel] at t
  exact t

theorem reroute (d : Factors h z g a q) (e : Chooses g) (f : ¬ High w a)
    (l : Beta (fst (fill (box o s) q)) o) :
    Beta (fill (box (o ·ₗ w) s) q) (box (o ·ₗ w) s) := by
  have v := d (box (o ·ₗ w) s)
  have f0 := Injective.fstBox (o ·ₗ w) s
  have u := ((Ink.packet w s).observe q).first.copyO l
  rcases u with b|b
  · have j : Tall (take g a (fill (box (o ·ₗ w) s) q)) :=
      ⟨_,_,(Cloak.goPath false g a _).red.sound.trans (.app (.app b .refl) .refl)⟩
    exact (apartAny (height _ _ f0) j v).elim
  exact (agree f e f0 b v).symm

theorem firstRead (l : Beta (fill (box o s) q) (box o t)) :
    Beta (fst (fill (box o s) q)) o :=
  (Beta.app l .refl).trans (Injective.fstBox _ _)

theorem secondRead (l : Beta (fill (box o s) q) (box o t)) :
    Beta (snd (fill (box o s) q)) t :=
  (Beta.app l .refl).trans (Injective.sndBox _ _)

theorem normalLabel (d : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) (u : Beta s x) (n : normal x = true) :
    Beta s t := by
  obtain ⟨w,_,v⟩ := avoid a
  have b := reroute d e v (firstRead l)
  have c := (Beta.app b (Beta.refl (m := const I))).trans (Injective.sndBox _ _)
  have m := ((Ink.packet w s).observe q).second
  have r := m.restore (c.trans u) n
  exact u.trans (r.symm.trans (secondRead l))

#print axioms fromOpen
#print axioms reroute
#print axioms normalLabel


open Generator (Part Generates Universal generatesUnder generatesBack generatesLeft generatesRight generatesRen)

def Robust (w t : Closed) := ∀ {y : Closed}, Red w y → Generates y t

theorem Ink.witness (e : Robust c t) (h : Ink c M N) :
    M = N ∨ Generates N t := by
  induction h with
  | @spot A n u =>
    obtain ⟨_,l,rfl⟩ := unrename c u
    exact .inr (generatesRight (generatesRen (e l) Empty.elim))
  | var => exact .inl rfl
  | app _ _ l r =>
    rcases l with rfl|a
    · rcases r with rfl|b
      · exact .inl rfl
      exact .inr (generatesRight b)
    exact .inr (generatesLeft a)
  | lam _ g =>
    rcases g with rfl|v
    · exact .inl rfl
    exact .inr (generatesUnder v)

theorem Ink.cost (h : Ink c x y) (e : Robust c t) (k : Beta y z) :
    Beta x z ∨ Generates z t := by
  obtain ⟨_,l,r⟩ := churchRosser.mp k
  obtain ⟨_,i,j⟩ := h.liftRed l
  rcases j.witness e with a|a
  · cases a
    exact .inl (i.sound.trans r.sound.symm)
  exact .inr (generatesBack r a)

theorem obligation (d : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) (u : Beta s x) (v : ¬ High w a)
    (b : Robust w y) : Beta s t ∨ Generates x y := by
  have j := reroute d e v (firstRead l)
  have c := (Beta.app j (Beta.refl (m := const I))).trans (Injective.sndBox _ _)
  have m := ((Ink.packet w s).observe q).second
  exact (m.cost b (c.trans u)).imp_left fun k => u.trans (k.symm.trans (secondRead l))

theorem normalRen (M : T A) (f : A → B) : normal (ren f M) = normal M := by
  induction M generalizing B with
  | var => rfl
  | lam _ ih => exact ih _
  | app m n l r =>
    have u : absHead (ren f m) = absHead m := by cases m <;> rfl
    rw [ren,normal,normal,u,l,r]

def lastI : Closed := const (const I)

def emitAt (t : Closed) (v : T A) :=
  v ·ₗ v ·ₗ closedIn lastI ·ₗ closedIn (dataTerm (compile t)) ·ₗ
    closedIn J ·ₗ closedIn S ·ₗ closedIn K ·ₗ closedIn I

def base (t : Closed) : Closed := lam (box (emitAt t f) (f ·ₗ f))
def tree (t : Closed) : Closed := base t ·ₗ base t

theorem baseNormal (t : Closed) : normal (base t) = true := by
  have d : normal (dataTerm (compile t) : Closed) = true := foldNormal _ _ _ _ _
  simp only [base,Injective.box,normal,ren,absHead,normalRen,emitAt,f,closedIn,d]
  rfl

theorem unwind (t : Closed) : Head (tree t) (box (emitAt t (base t)) (tree t)) := by
  have v : Head (tree t)
      (sub (plug (base t)) (box (emitAt t f) (f ·ₗ f))) := .root
  simp only [Injective.subBox,emitAt,sub,closedSub] at v
  exact v

#print axioms obligation
#print axioms baseNormal
#print axioms unwind


theorem unwrapI (t : Closed) : Red (tree t ·ₗ lastI) I := by
  apply Red.step (.app (unwind t).par (.refl _))
  apply Red.step (.root (.refl _) (.refl _))
  rw [sub,sub,cancel,cancel]
  change Red (lastI ·ₗ _ ·ₗ _) _
  apply Red.step (.app (.root (.refl _) (.refl _)) (.refl _))
  rw [cancel]
  apply Red.step (.root (.refl _) (.refl _))
  rw [cancel]
  exact .refl

theorem emitRed (t : Closed) : Red (emitAt t (base t)) t := by
  simp only [emitAt,closedSelf]
  apply Red.trans (Red.app (Red.app (Red.app (Red.app (Red.app (unwrapI t)
    .refl) .refl) .refl) .refl) .refl)
  apply Red.step (.app (.app (.app (.app (.root (.refl _) (.refl _)) (.refl _))
    (.refl _)) (.refl _)) (.refl _))
  exact (Generator.decodeRed _).trans (Generator.compileRed t)

theorem present (t : Closed) : Generates (tree t) t := by
  refine generatesBack (WeakHead.Path.red (.step (unwind t) .refl)) ?_
  apply generatesUnder
  apply generatesLeft
  apply generatesRight
  apply generatesRen
  exact ⟨_,emitRed t,Generator.partSelf _⟩

theorem treeRobust (t : Closed) : Robust (tree t) t := by
  intro r j
  rcases Shorten.expose (unwind t) j with v|v
  · cases v with
    | app k l =>
      have d : Rigid (base t) := normalRigid (baseNormal t)
      cases Rigid.eq d k.red
      cases Rigid.eq d l
      exact present t
  obtain ⟨_,rfl,u⟩ := binder v
  obtain ⟨_,_,rfl,d⟩ := Arc.varDrop u
  obtain ⟨y,f,rfl⟩ := unrename (tree t) d
  exact generatesUnder (generatesRight (generatesRen (treeRobust t f) _))
termination_by r => bsize r
decreasing_by simp_all only [bsize,bsizeRen]; omega

theorem paired (e : Robust x t) (u : Closed) : Robust (box u x) t := by
  intro r j
  obtain ⟨_,rfl,a⟩ := binder j
  obtain ⟨_,_,rfl,d⟩ := Arc.varDrop a
  obtain ⟨y,f,rfl⟩ := unrename x d
  exact generatesUnder (generatesRight (generatesRen (e f) _))

theorem allPrints (a t : Closed) : ∃ w, ¬ High w a ∧ Robust w t := by
  by_cases e : High (box I (tree t)) a
  · exact ⟨box o (tree t),fun d => CurryRow.Iapart (project (atMostOne e d)).1,
      paired (treeRobust t) _⟩
  exact ⟨_,e,paired (treeRobust t) _⟩

theorem universal (d : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) (k : ¬ Beta s t)
    (u : Beta s x) : Universal x := by
  intro y
  obtain ⟨_,v,b⟩ := allPrints a y
  exact (obligation d e l u v b).resolve_left k

#print axioms emitRed
#print axioms treeRobust
#print axioms allPrints
#print axioms universal


theorem observed (d : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) (p : Body)
    (u : Beta (fill s p) x) (k : ¬ Beta (fill s p) (fill t p)) : Universal x := by
  intro y
  obtain ⟨w,v,b⟩ := allPrints a y
  have j := reroute d e v (firstRead l)
  have c := (Beta.app j (Beta.refl (m := const I))).trans (Injective.sndBox _ _)
  have m := (((Ink.packet w s).observe q).second).observe p
  have i := Relay.fillMove p (secondRead l)
  rcases m.cost b ((Relay.fillMove p c).trans u) with f|f
  · exact (k (u.trans (f.symm.trans i))).elim
  exact f

theorem contexts (d : Factors h z g a q) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) (p : Body)
    (u : Beta (fill s p) x) (k : ¬ Universal x) :
    Beta (fill s p) (fill t p) :=
  Classical.byContradiction fun b => k (observed d e l p u b)

theorem openCase (v : Beta (p ·ₗ q) (Relay.gate false z h))
    (b : Beta p (ren some (run false g a))) (e : Chooses g)
    (l : Beta (fill (box o s) q) (box o t)) (u : Beta s x) (k : ¬ Universal x) :
    Beta s t :=
  Classical.byContradiction fun c => k (universal (fromOpen v b) e l c u)

#print axioms observed
#print axioms contexts
#print axioms openCase

end FrontierResearch.Third
```
