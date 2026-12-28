# Isolating a recursive term with no state parameter · Lean input

28 December 2026 · [Reproduction](isolation-replay.md)

[Proof](isolation.md). This is the complete combined input. See hit, isolation, callTest, omitted, hidden and abstractFixedOpen. The observer premise is essential.

SHA-256 `ce6293d3430dfc4a4b50a9de1f1f5d81643464199ee3030578e991d3c5c93434`

```lean
import FrontierResearch.FiniteSections.Results
import FrontierResearch.AffineIterates
import FrontierResearch.Bohm

namespace FrontierResearch.W29
open T Factor BohmView
open Injective (it Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {x : A} {m n p q r : T A}

def d : T A := lam (var none ·ₗ var none)
def o : T A := d ·ₗ d
def D : T A := lam (o ·ₗ (var none ·ₗ var none))
def Z : T A := D ·ₗ D

theorem rigO : Rigid (o : T A) := by
  intro t p
  have a : Rigid (d : T A) := normalRigid rfl
  cases p with
  | app l r => rw [a l,a r]; rfl
  | root l r =>
    cases a r
    have b : Rigid (var none ·ₗ var none : T (Option A)) := normalRigid rfl
    cases b l
    rfl

theorem dStep (a : T A) : Beta (d ·ₗ a) (a ·ₗ a) := .root

theorem DStep (a : T A) : Beta (D ·ₗ a) (o ·ₗ (a ·ₗ a)) := .root

def Ended (x : A) (m : T A) := ∃ u, Beta m u ∧ Head x u

theorem front (a : Head x m) : Ended x m := ⟨_,.refl,a⟩

theorem before (a : Beta m n) (b : Ended x n) : Ended x m := by
  obtain ⟨_,s,h⟩ := b
  exact ⟨_,a.trans s,h⟩

theorem endsApp (a : Ended x m) (t : T A) : Ended x (m ·ₗ t) := by
  obtain ⟨_,s,h⟩ := a
  exact ⟨_,.app s .refl,.app h⟩

theorem plugHead {v : T (Option A)} (l : Head (some x) v) (t : T A) :
    Head x (sub (plug t) v) := l.subst _ rfl

theorem doubleMask {v : T (Option A)}
    (l : Mask (some x) v (var none ·ₗ var none)) :
    v = var none ·ₗ var none ∨ Head (some x) v ∨
    ∃ b, v = var none ·ₗ b ∧ Head (some x) b := by
  cases l with
  | hide a => exact .inr (.inl a)
  | app a b =>
    cases a with
    | hide u => exact .inr (.inl (.app u))
    | var =>
      cases b with
      | hide u => exact .inr (.inr ⟨_,rfl,u⟩)
      | var => exact .inl rfl

theorem useDbl (l : Mask x m d) (t : T A) :
    m = d ∨ Ended x (m ·ₗ t) ∨ ∃ u, Head x u ∧ Beta (m ·ₗ t) (t ·ₗ u) := by
  unfold d at l
  cases l with
  | hide a => exact .inr (.inl (front (.app a)))
  | lam k =>
    rcases doubleMask k with rfl|a|⟨b,rfl,h⟩
    · exact .inl rfl
    · exact .inr (.inl (before .root (front (plugHead a t))))
    · exact .inr (.inr ⟨_,plugHead h t,.root⟩)

theorem dHead (l : Mask x m d) (h : Head x n) : Ended x (m ·ₗ n) := by
  rcases useDbl l n with rfl|a|⟨_,_,p⟩
  · exact before (dStep _) (front (.app h))
  · exact a
  · exact before p (front (.app h))

theorem selfD (l : Mask x m d) : m = d ∨ Ended x (m ·ₗ m) := by
  rcases useDbl l m with e|a|⟨_,h,p⟩
  · exact .inl e
  · exact .inr a
  · exact .inr (before p (dHead l h))

theorem maskO (l : Mask x m o) : m = o ∨ Ended x m := by
  unfold o at l
  cases l with
  | hide a => exact .inr (front a)
  | @app _ _ b g _ _ u v =>
    rcases useDbl u g with rfl|a|⟨_,h,p⟩
    · rcases selfD v with rfl|e
      · exact .inl rfl
      · exact .inr (before (dStep _) e)
    · exact .inr a
    · exact .inr (before p (dHead v h))

#print axioms maskO

theorem replace (h : Beta m n) (s : A → T B) : Beta (sub s m) (sub s n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp h
  exact churchRosser.mpr ⟨_,u.map (fun k => k.subst (fun _ => .refl _)),
    v.map (fun k => k.subst (fun _ => .refl _))⟩

theorem plugEnd {v : T (Option A)} (l : Ended (some x) v) (t : T A) :
    Ended x (sub (plug t) v) := by
  obtain ⟨h,g,j⟩ := l
  exact ⟨_,replace g (plug t),plugHead j _⟩

theorem shapeD (l : Mask x m D) (t : T A) :
    m = D ∨ Ended x (m ·ₗ t) ∨
    (∃ h, Head x h ∧ Beta (m ·ₗ t) (o ·ₗ h)) ∨
    ∃ h, Head x h ∧ Beta (m ·ₗ t) (o ·ₗ (t ·ₗ h)) := by
  unfold D at l
  cases l with
  | hide a => exact .inr (.inl (front (.app a)))
  | lam k =>
    cases k with
    | hide u => exact .inr (.inl (before .root (front (plugHead u t))))
    | app a b =>
      rcases maskO a with rfl|e
      · rcases doubleMask b with rfl|u|⟨v,rfl,g⟩
        · exact .inl rfl
        · exact .inr (.inr (.inl ⟨_,plugHead u t,.root⟩))
        · exact .inr (.inr (.inr ⟨_,plugHead g t,.root⟩))
      exact .inr (.inl (before .root (endsApp (plugEnd e t) _)))

def Short (x : A) (m : T A) := ∃ k : Nat, ∃ h, Head x h ∧ Beta m (it o k h)

theorem initial (u : Ended x m) : Short x m := by
  obtain ⟨_,b,t⟩ := u
  exact ⟨0,_,t,b⟩

theorem convertShort (u : Beta m n) (v : Short x n) : Short x m := by
  obtain ⟨k,_,b,t⟩ := v
  exact ⟨k,_,b,u.trans t⟩

theorem bump (u : Beta m (o ·ₗ n)) (v : Short x n) : Short x m := by
  obtain ⟨k,_,b,t⟩ := v
  exact ⟨k+1,_,b,u.trans (.app .refl t)⟩

theorem DHead (l : Mask x m D) (h : Head x n) : Short x (m ·ₗ n) := by
  rcases shapeD l n with rfl|e|⟨_,a,g⟩|⟨_,_,p⟩
  · exact bump (DStep _) (initial (front (.app h)))
  · exact initial e
  · exact bump g (initial (front a))
  · exact bump p (initial (front (.app h)))

theorem selfBig (l : Mask x m D) : m = D ∨ Short x (m ·ₗ m) := by
  rcases shapeD l m with e|a|⟨_,h,g⟩|⟨_,h,p⟩
  · exact .inl e
  · exact .inr (initial a)
  · exact .inr (bump g (initial (front h)))
  · exact .inr (bump p (DHead l h))

theorem bare (l : Mask x m Z) : m = Z ∨ Short x m := by
  unfold Z at l
  cases l with
  | hide a => exact .inr (initial (front a))
  | @app _ _ b g _ _ u v =>
    rcases shapeD u g with rfl|e|⟨_,a,p⟩|⟨_,a,p⟩
    · rcases selfBig v with rfl|e
      · exact .inl rfl
      · exact .inr (bump (DStep _) e)
    · exact .inr (initial e)
    · exact .inr (bump p (initial (front a)))
    · exact .inr (bump p (DHead v a))

theorem masks (k : Nat) (l : Mask x m (it o k Z)) : m = it o k Z ∨ Short x m := by
  induction k generalizing m with
  | zero => exact bare l
  | succ k ih =>
    rw [it] at l ⊢
    cases l with
    | hide a => exact .inr (initial (front a))
    | app a b =>
      rcases maskO a with rfl|e
      · rcases ih b with rfl|e
        · exact .inl rfl
        · exact .inr (bump .refl e)
      exact .inr (initial (endsApp e _))

#print axioms bare
#print axioms masks

theorem DoRigid : Rigid (D : T A) := by
  intro t h
  have b : Rigid (o ·ₗ (var none ·ₗ var none) : T (Option A)) :=
    AffineIterates.rigidPair rigO rfl (normalRigid rfl)
  cases h with
  | lam e => cases b e; rfl

theorem once (e : Par Z m) : m = Z ∨ m = o ·ₗ Z := by
  unfold Z D at e
  cases e with
  | app a b =>
    cases DoRigid a
    cases DoRigid b
    exact .inl rfl
  | root a b =>
    cases DoRigid (Par.lam a)
    cases DoRigid b
    exact .inr rfl

theorem layer (e : Red (o ·ₗ m) n) : ∃ t, n = o ·ₗ t ∧ Red m t := by
  generalize he : o ·ₗ m = v at e
  induction e generalizing m with
  | refl => exact ⟨_,he.symm,.refl⟩
  | step a _ ih =>
    cases he
    cases a with
    | app u v =>
      cases rigO u
      obtain ⟨_,b,r⟩ := ih rfl
      exact ⟨_,b,.step v r⟩

theorem stepStack (k : Nat) (e : Par (it o k Z) m) : ∃ j, m = it o j Z := by
  induction k generalizing m with
  | zero =>
    rcases once e with b|b
    · exact ⟨0,b⟩
    exact ⟨1,b⟩
  | succ k ih =>
    rw [it] at e
    unfold o at e
    cases e with
    | app l g =>
      cases rigO l
      obtain ⟨j,rfl⟩ := ih g
      exact ⟨j+1,rfl⟩

theorem orbitAux (e : Red n m) (h : ∃ k, n = it o k Z) : ∃ j, m = it o j Z := by
  induction e with
  | refl => exact h
  | step a _ ih =>
    obtain ⟨k,rfl⟩ := h
    exact ih (stepStack k a)

theorem orbit (e : Red Z m) : ∃ j, m = it o j Z :=
  orbitAux e ⟨0,rfl⟩

theorem home (j : Nat) : Beta (it (o : T A) j Z) Z := by
  induction j with
  | zero => exact .refl
  | succ k ih => exact (Beta.app .refl ih).trans (DStep D).symm

theorem dichMask (l : Mask x m n) (e : Beta n Z) : Beta m Z ∨ Short x m := by
  obtain ⟨_,b,u⟩ := churchRosser.mp e
  obtain ⟨k,rfl⟩ := orbit u
  obtain ⟨_,j,h⟩ := l.pullRed b
  rcases masks k h with rfl|s
  · exact .inl (j.sound.trans (home _))
  exact .inr (convertShort j.sound s)

theorem fromHit [DecidableEq A] (s : A → T A) (v : ∀ i, i ≠ x → s i = T.var i)
    (e : Beta (sub s m) Z) : Beta m Z ∨ Short x m :=
  dichMask (.inst _ _ _ v) e

#print axioms orbit
#print axioms fromHit

open Bohm (closedIn closedSub closedSelf)

inductive Tall : Closed → Prop where
  | start (a b : Closed) : Tall (o ·ₗ a ·ₗ b)
  | again {t : Closed} (u : Closed) : Tall t → Tall (t ·ₗ u)

variable {u v w : Closed}

theorem tallNotO (h : Tall u) : u ≠ o := by
  intro e
  cases h with
  | start => cases e
  | again _ b =>
    cases b <;> cases e

theorem tallNotLayer (h : Tall u) : u ≠ o ·ₗ v := by
  intro e
  cases h with
  | start => cases e
  | again _ b => exact tallNotO b (T.app.inj e).1

theorem tallStep (h : Tall u) (l : Par u v) : Tall v := by
  induction h generalizing v with
  | start a b =>
    cases l with
    | app j _ =>
      cases j with
      | app a _ =>
        cases rigO a
        exact .start _ _
  | again z b ih =>
    cases l with
    | app j _ => exact .again _ (ih j)
    | root => cases b

theorem tallRed (h : Tall u) (l : Red u v) : Tall v := by
  induction l with
  | refl => exact h
  | step a _ ih => exact ih (tallStep h a)

theorem splitO (b : Beta (o ·ₗ m) (o ·ₗ n)) : Beta m n := by
  obtain ⟨_,u,v⟩ := churchRosser.mp b
  obtain ⟨_,rfl,i⟩ := layer u
  obtain ⟨_,e,j⟩ := layer v
  cases (T.app.inj e).2
  exact i.sound.trans j.sound.symm

theorem splitMany (k : Nat) (b : Beta (it o k m) (it o k n)) : Beta m n := by
  induction k with
  | zero => exact b
  | succ k ih => exact ih (splitO b)

theorem deny (a : Tall u) (k : Nat) : ¬ Periodic o (it o k u) := by
  rintro ⟨n,h⟩
  rw [← Injective.itAdd, Nat.add_comm, Injective.itAdd] at h
  have b := splitMany k h
  rw [it] at b
  obtain ⟨_,l,g⟩ := churchRosser.mp b
  obtain ⟨_,r,_⟩ := layer l
  exact tallNotLayer (tallRed a g) r

theorem obstruction (s : A → Closed) (a : Tall (s x)) (h : Head x m) :
    Tall (sub s m) := by
  induction h with
  | var => exact a
  | app _ ih => exact .again _ ih

theorem repIt (s : A → T B) (k : Nat) (a : T A) :
    sub s (it o k a) = it o k (sub s a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [it,sub,ih]
    rfl

theorem forbid (s : A → Closed) (a : Tall (s x)) (b : Periodic o (sub s m)) :
    ¬ Short x m := by
  rintro ⟨k,_,e,v⟩
  have r := replace v s
  rw [repIt] at r
  exact deny (obstruction s a e) k (Injective.periodicCongr .refl r b)

abbrev Open := T (Option Empty)
def useAt (f : Closed) : Open := closedIn f ·ₗ var none
theorem fillAt (f z : Closed) : sub (plug z) (useAt f) = f ·ₗ z := by
  rw [useAt,sub,closedSub,closedSelf]
  rfl

theorem liftAt (f z : Closed) :
    sub (fun _ => (closedIn z : Open)) (useAt f) = closedIn (f ·ₗ z) := by
  rw [useAt,sub,closedSub]
  rfl

theorem hit (e : Beta (u ·ₗ v) Z) :
    Beta (useAt u) Z ∨ Short none (useAt u) := by
  apply fromHit (fun _ => closedIn v)
  · intro j h
    cases j with
    | none => exact (h rfl).elim
    | some a => cases a
  rw [liftAt]
  exact weaken e Empty.elim

theorem isolated (e : Beta (u ·ₗ v) Z) (g : Tall w) (b : Periodic o (u ·ₗ w)) :
    Beta (useAt u) Z := by
  rcases hit e with i|i
  · exact i
  exact (forbid (x := none) (m := useAt u) (plug w) g (by rw [fillAt]; exact b) i).elim

theorem every (j : Beta (useAt u) Z) (y : Closed) : Beta (u ·ₗ y) Z := by
  rw [← fillAt]
  exact replace j (plug y)

theorem isolation (e : Beta (u ·ₗ v) Z) (a b : Closed)
    (p : Periodic o (u ·ₗ (o ·ₗ a ·ₗ b))) : ∀ t : Closed, Beta (u ·ₗ t) Z :=
  every (isolated e (.start a b) p)

#print axioms hit
#print axioms isolated
#print axioms isolation

open FiniteSections.Results (Immune)
open FiniteIterates (varies)
open Tail (twiceDeep deep periodDeep)

theorem oneDemand {m : T Unit} {s : Unit → Closed} (g : Tall (s ()))
    (e : Beta (sub s m) Z) : Beta m Z := by
  have t := weaken e (Empty.elim : Empty → Unit)
  rw [renSub] at t
  rcases fromHit (m := m) (x := ()) (fun i => closedIn (s i))
      (by intro j b; cases j; contradiction) t with b|b
  · exact b
  have p : Periodic o Z := ⟨0,(DStep _).symm⟩
  exact (forbid s g (Injective.periodicCongr .refl e.symm p) b).elim

theorem vulnerable : ¬ Immune Z := by
  rintro ⟨m,r,d⟩
  have a : ren (fun _ : Unit => ()) m = m := by
    rw [BohmSeed.renAsSub]
    exact subId _
  have x := d m .refl m a (fun _ => o ·ₗ I ·ₗ I)
  have w := oneDemand (.start I I) x
  exact r Z w

variable {F H X Y : Closed}

def opened (F H : Closed) (n : Nat) : T Unit :=
  closedIn H ·ₗ it (closedIn F) n (var ())

theorem opens (F H u : Closed) (n : Nat) :
    sub (fun _ => u) (opened F H n) = H ·ₗ it F n u := by
  rw [opened,sub,Injective.itSub,closedSub,closedSelf,closedSub,closedSelf]
  rfl

theorem fromDepth {k : Nat} (a : Beta (opened F H k) Z) (p : deep F Y) :
    Beta (H ·ₗ Y) Z := by
  obtain ⟨y,e⟩ := p k
  have t := replace a (fun _ => y)
  rw [opens] at t
  exact (Beta.app .refl e.symm).trans t

theorem atDepth (f : ¬ Infinite F) (p : twiceDeep F X) (v : Beta (H ·ₗ X) Z) :
    ∃ k, Beta (opened F H k) Z := by
  apply Classical.byContradiction
  intro b
  have h : varies F H := by
    intro k
    obtain ⟨a,l,_⟩ := p k
    refine ⟨o ·ₗ I ·ₗ I,a,fun e => ?_⟩
    have d := e.trans ((Beta.app .refl l).trans v)
    rw [←opens] at d
    exact b ⟨k,oneDemand (.start I I) d⟩
  exact vulnerable (FiniteSections.Results.immune f h p v)

theorem allDeep (p : twiceDeep F X) (v : Beta (H ·ₗ X) Z)
    (b : deep F Y) (d : ¬ Beta (H ·ₗ Y) Z) : Infinite F := by
  apply Classical.byContradiction
  intro f
  obtain ⟨_,u⟩ := atDepth f p v
  exact d (fromDepth u b)

theorem contrast (p : Periodic F X) (v : Beta (H ·ₗ X) Z)
    (b : Periodic F Y) (d : ¬ Beta (H ·ₗ Y) Z) : Infinite F :=
  allDeep (periodDeep p) v (Tail.once (periodDeep b)) d

#print axioms vulnerable
#print axioms atDepth
#print axioms contrast

open FiniteSections
open FiniteSections.Guard (Safe)
open Probes (sol solFixed)
open BohmSeed (tag)
variable {e : Program}

theorem headStays (h : Head x m) (r : Red m n) : Head x n := by
  induction r with
  | refl => exact h
  | step a _ ih => exact ih (h.par a)

theorem noActive (s : Safe e x m) (h : Head x m) : False := by
  induction h with
  | var =>
    cases s with
    | raw ne => exact ne rfl
  | app a ih =>
    cases s with
    | ap b _ => exact ih b
    | dead => cases a
    | sealedTag =>
      cases a with
      | app d => cases d

theorem noStack (k : Nat) (h : Head x m) (s : Safe e x (it o k m)) : False := by
  induction k with
  | zero => exact noActive s h
  | succ k ih =>
    rw [it] at s
    unfold o d at s
    cases s with
    | ap _ b => exact ih b

theorem stackRed (k : Nat) (h : Head x m) (b : Red (it o k m) n) :
    ∃ t, Head x t ∧ n = it o k t := by
  induction k generalizing n with
  | zero => exact ⟨_,headStays h b,rfl⟩
  | succ k ih =>
    rw [it] at b
    obtain ⟨_,rfl,u⟩ := layer b
    obtain ⟨_,a,rfl⟩ := ih u
    exact ⟨_,a,rfl⟩

theorem noShort (s : Safe e x m) : ¬ Short x m := by
  rintro ⟨k,_,h,b⟩
  obtain ⟨_,l,u⟩ := churchRosser.mp b
  obtain ⟨_,v,rfl⟩ := stackRed k h u
  exact noStack k v (Guard.along s l)

theorem sealedHit {m : T Unit} {s : Unit → Closed} (g : Safe e () m)
    (b : Beta (sub s m) Z) : Beta m Z := by
  have t := weaken b (Empty.elim : Empty → Unit)
  rw [renSub] at t
  exact (fromHit (m := m) (x := ()) (fun i => closedIn (s i))
      (by intro j b; cases j; contradiction) t).resolve_right (noShort g)

theorem stop {c : T Unit} (p : Live.Live F c)
    (a : Beta (Live.useAt c (Tag.call F u)) Z) : False := by
  have j := Guard.secure F c
  apply Tag.needs p Z
  apply sealedHit (s := fun _ => u) j
  rw [Tag.changed,Tag.callSub,sub]
  exact a

theorem separated {i j : Nat} (s : varies F H) (p : twiceDeep F X) (v : Beta (H ·ₗ X) Z)
    (t : Beta (sol F i) (sol F j)) : i = j := by
  by_cases ne : i = j
  · exact ne
  obtain ⟨c,g,b⟩ := Live.atSolution t ne s p v
  rw [←Tag.literal] at b
  exact (stop g b).elim

#print axioms sealedHit
#print axioms stop
#print axioms separated

theorem callSignals (b : Beta (H ·ₗ Tag.call F u) Z) :
    ∃ k, Beta (opened F H k) Z := by
  let c : T Unit := closedIn H ·ₗ var ()
  have arg (x : T Unit) : Live.useAt c x = closedIn H ·ₗ x := by
    unfold c
    rw [Live.useAt,sub,closedSub]; rfl
  have v : Beta (Live.useAt c (Tag.call F u)) Z := by
    unfold c
    rw [Live.useAt,sub,closedSub,closedSelf]; exact b
  have a : ¬ Live.Live F c := fun p => stop p v
  unfold Live.Live at a
  obtain ⟨k,g⟩ := Classical.not_forall.mp a
  obtain ⟨W,t⟩ := Classical.not_forall.mp g
  have j := Classical.byContradiction t
  rw [arg] at j
  change Beta (opened F H k) (closedIn W) at j
  have y := replace j (fun _ => Tag.call F u)
  rw [opens,closedSub,closedSelf] at y
  have e := y.symm.trans ((Beta.app .refl (Tail.fixedIter (Tag.fixed F u) k)).trans b)
  exact ⟨k,j.trans (weaken e Empty.elim)⟩

theorem callTest (F H u : Closed) :
    Beta (H ·ₗ Tag.call F u) Z ↔ ∃ k, Beta (opened F H k) Z := by
  refine ⟨callSignals,?_⟩
  rintro ⟨k,b⟩
  exact fromDepth b (Tail.once (periodDeep ⟨0,Tag.fixed F u⟩))

theorem openVariation (h : ¬ ∃ k, Beta (opened F H k) Z) (p : deep F X)
    (b : Beta (H ·ₗ X) Z) : varies F H := by
  intro k
  obtain ⟨a,l⟩ := p k
  refine ⟨o ·ₗ I ·ₗ I,a,fun e => ?_⟩
  have d := e.trans ((Beta.app .refl l).trans b)
  rw [←opens] at d
  exact h ⟨k,oneDemand (.start I I) d⟩

theorem omitted (p : twiceDeep F X) (v : Beta (H ·ₗ X) Z)
    (e : ¬ ∃ k, Beta (opened F H k) Z) :
    (∀ t, ¬ Beta (H ·ₗ Tag.call F t) Z) ∧
    (∀ i, Fixed F (sol F i) ∧ ¬ Beta (H ·ₗ sol F i) Z) ∧
    ∀ i j, Beta (sol F i) (sol F j) → i = j := by
  have a (t : Closed) : ¬ Beta (H ·ₗ Tag.call F t) Z := fun h => e (callSignals h)
  refine ⟨a,fun i => ⟨solFixed F i,?_⟩,fun _ _ => separated
    (openVariation e (Tail.once p) v) p v⟩
  rw [← Tag.literal]
  exact a _

theorem control : ¬ ∃ k, Beta (opened o I k) Z := by
  rintro ⟨k,h⟩
  have y := replace h (fun _ => (o ·ₗ I ·ₗ I : Closed))
  rw [opens] at y
  have g : Beta (it o k (o ·ₗ I ·ₗ I : Closed)) Z := (Beta.symm Beta.root).trans y
  exact deny (.start I I) k (Injective.periodicCongr .refl g.symm ⟨0,(DStep _).symm⟩)

theorem hidden :
    Fixed o Z ∧
    (∀ t : Closed, ¬ Beta (Tag.call o t) Z) ∧
    (∀ i j, Beta (sol o i) (sol o j) → i = j) := by
  have f : Fixed o Z := (DStep _).symm
  have x := omitted (Tail.periodDeep ⟨0,f⟩) (show Beta (I ·ₗ Z) Z from .root) control
  exact ⟨f,fun t e => x.1 t (Beta.root.trans e),x.2.2⟩

#print axioms callTest
#print axioms omitted
#print axioms hidden

end FrontierResearch.W29
/- Appended after lead/Bare11.src.  This fragment intentionally reopens the
   Bare6/Bare11 namespace and uses only its already-checked isolation theorem. -/
namespace FrontierResearch.W29
open T Factor BohmView Bohm
open Injective (it Periodic)
local infixl:70 " ·ₗ " => T.app

/- Eta/root conversion for an arbitrary open body. -/
theorem etaOpen (M : Open) : Beta M (useAt (lam M)) := by
  unfold useAt
  have s :
      (fun x : Option Empty =>
        plug (var none) ((Option.map Empty.elim) x)) = var := by
    funext x
    cases x with
    | none => rfl
    | some x => cases x
  apply Beta.symm
  unfold closedIn
  change Beta (lam (ren (Option.map Empty.elim) M) ·ₗ var none) M
  apply Beta.trans Beta.root
  rw [subRen, s, subId]
  exact .refl

/- The direct lambda-abstraction corollary of Bare6.isolated. -/
theorem abstractHit {M : Open} {v K : Closed}
    (hv : Beta (sub (plug v) M) Z)
    (hK : Tall K)
    (hp : Periodic o (sub (plug K) M)) :
    Beta M Z := by
  let U : Closed := lam M
  have ev : Beta (U ·ₗ v) Z := by
    unfold U
    exact Beta.trans Beta.root hv
  have ek : Beta (U ·ₗ K) (sub (plug K) M) := by
    unfold U
    exact Beta.root
  have pu : Periodic o (U ·ₗ K) :=
    Injective.periodicCongr .refl ek.symm hp
  exact (etaOpen M).trans (isolated ev hK pu)

/- Fully open literal-Omega equation.  The substitution of the equation at K
   supplies the period required by abstractHit. -/
theorem abstractFixed {M : Open} {v K : Closed}
    (hv : Beta (sub (plug v) M) Z)
    (hK : Tall K)
    (hfix : Beta (closedIn o ·ₗ M) M) :
    Beta M Z := by
  apply abstractHit hv hK
  have h := replace hfix (plug K)
  rw [sub, closedSub, closedSelf] at h
  exact ⟨0, by simpa [it] using h⟩

/- A version that exposes the quantified closed-specialization hypothesis. -/
theorem abstractFixedAll {M : Open} {v : Closed}
    (hv : Beta (sub (plug v) M) Z)
    (hfix : Beta (closedIn o ·ₗ M) M)
    (hperiod : ∃ K : Closed, Tall K) :
    Beta M Z := by
  obtain ⟨K, hK⟩ := hperiod
  exact abstractFixed hv hK hfix

/- No witness is needed in the final statement: the literal tall term
   `o I I` supplies one. -/
theorem abstractFixedOpen {M : Open} {v : Closed}
    (hv : Beta (sub (plug v) M) Z)
    (hfix : Beta (closedIn o ·ₗ M) M) :
    Beta M Z :=
  abstractFixed hv (.start I I) hfix

#print axioms etaOpen
#print axioms abstractHit
#print axioms abstractFixed
#print axioms abstractFixedAll
#print axioms abstractFixedOpen

end FrontierResearch.W29
```
