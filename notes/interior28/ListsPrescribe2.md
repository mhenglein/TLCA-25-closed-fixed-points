# Three lists for agreement and periodic points · Lean input

28 December 2026 · [Reproduction](letters-replay.md)

[Carrier theorem](letters.md) · [Root-active example](loop.md). Includes the earlier identity criteria. Both base lists are provided. The policy requires a finite-data positive test.

SHA-256 `920a2b5cd79aa1280208108cf081f9b4082603051c54d3c8af37aa8e2a959aca`

```lean
import FrontierResearch.Histories
import FrontierResearch.JointImages.Block
import FrontierResearch.Links

import FrontierResearch.Size13Audit.Cycles
import FrontierResearch.Links
import FrontierResearch.TwoClasses.Return
import FrontierResearch.Injective
import FrontierResearch.OpenLabels.Wait
import FrontierResearch.Recurrence
import FrontierResearch.Probes
import FrontierResearch.WeakHead

import FrontierResearch.JoinCost.Zero
import FrontierResearch.OpenLabels.Fill
import FrontierResearch.OpenLabels.Parts
import FrontierResearch.ClosedChoices.Peel

namespace FrontierResearch.P28Names
open T Factor BohmView BohmSeed Bohm Probes
open OpenLabels.Wait (Zero finalArg slotZero)
open ClosedChoices.Peel (normalPart)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {a b F G Z C w : Closed}

theorem uniqueZero (p : Fixed F a) (q : Fixed G a) (l : Zero F) (r : Zero G) :
    Beta F G :=
  (ZeroReturn.Sequence.cancelBoth l r (p.trans q.symm)).1

theorem reached (p : Fixed F omegaTerm) : ∃ t, Red F (lam t) := by
  apply Classical.byContradiction
  intro h
  have z : Zero F := fun _ q => h ⟨_,q⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp p
  rw [omegaRigid.eq r] at l
  obtain ⟨x,y,e,_,t⟩ := finalArg z l
  have s := (T.app.inj e).2
  rw [omegaRigid.eq t] at s
  cases s

theorem omegaPair (p : Fixed F omegaTerm) (q : Fixed F b)
    (diff : ¬ Beta b omegaTerm) : Beta F ident := by
  obtain ⟨t,d⟩ := reached p
  have apply (x : Closed) (u : Fixed F x) : Beta (sub (plug x) t) x :=
    (Beta.root.symm.trans ((Beta.app d.sound.symm .refl).trans u))
  obtain ⟨_,l,r⟩ := churchRosser.mp (apply _ p)
  rw [omegaRigid.eq r] at l
  have g : inert (plug omegaTerm) := by
    rintro (_|x)
    · exact .inr rfl
    · cases x
  obtain ⟨u,h,e⟩ := pullRed g l
  cases u with
  | var z =>
    cases z with
    | none => exact d.sound.trans h.lam.sound
    | some z => cases z
  | lam => cases e
  | app x y =>
    obtain ⟨s,u⟩ := T.app.inj e
    have m := subRed (plug b) h
    rw [sub,normalPart s,normalPart u] at m
    exact (diff ((apply _ q).symm.trans m.sound)).elim

theorem anyAtHead {p : T Bool} (k : Head false p) (x y : Closed) :
    ∃ r : Closed, Beta (sub (fill r x) p) y := by
  induction k generalizing y with
  | var => exact ⟨y,.refl⟩
  | app _ ih =>
    obtain ⟨r,l⟩ := ih (const y)
    exact ⟨r,(Beta.app l .refl).trans (constApply _ _)⟩

theorem rigidParam {p : T Bool} (fixed : ∀ r : Closed, Beta (sub (fill r a) p) a)
    (id0 : Beta (sub (fill w omegaTerm) p) omegaTerm)
    (id1 : Beta (sub (fill w ident) p) ident) :
    Red p (var true) := by
  have d : Red (sub (fill (closedIn w) (var ())) p) (var ()) := by
    apply openProbe
    · rw [subFill,closedSub,closedSelf,sub]
      exact id0
    · rw [subFill,closedSub,closedSelf,sub]
      exact id1
  have next := subRed (fun _ => var true) d
  simp only [subFill,sub,closedSub] at next
  have k : Mask false p (sub (fill (closedIn w) (var true)) p) :=
    Mask.inst _ _ _ (by intro i h; cases i <;> first | contradiction | rfl)
  obtain ⟨q,left,right⟩ := k.pullRed next
  rcases forcedHead right (.refl) with rfl | m
  · exact left
  have all (y : Closed) : Beta a y := by
    obtain ⟨r,t⟩ := anyAtHead m a y
    exact (fixed r).symm.trans ((subRed _ left).sound.trans t)
  exact (omegaNotI ((all _).symm.trans (all _))).elim

theorem family (fixed : ∀ r : Closed, Fixed (C ·ₗ r) a)
    (id0 : Fixed (C ·ₗ w) omegaTerm) (id1 : Fixed (C ·ₗ w) ident) :
    ∀ r : Closed, Beta (C ·ₗ r) ident := by
  let p : T Bool := closedIn C ·ₗ var false ·ₗ var true
  have nice (r x : Closed) : sub (fill r x) p = C ·ₗ r ·ₗ x := by
    simp only [p,sub,closedSub,closedSelf,fill]
  have h : Red p (var true) :=
    rigidParam (a := a) (w := w) (fun r => by rw [nice]; exact fixed r)
      (by rw [nice]; exact id0) (by rw [nice]; exact id1)
  have every (r x : Closed) : Fixed (C ·ₗ r) x := by
    have t := subRed (fill r x) h
    rw [nice] at t
    exact t.sound
  exact fun r => omegaPair (every _ _) (every r ident) (fun g => omegaNotI g.symm)

#print axioms uniqueZero
#print axioms omegaPair
#print axioms rigidParam
#print axioms family
end FrontierResearch.P28Names

namespace FrontierResearch.P28Names
open T Factor BohmView BohmSeed Bohm Probes
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {a F : Closed}

def behavior (F : Closed) : T Unit := closedIn F ·ₗ var ()

def other (F : Closed) : Prop :=
  (∃ t, Red (behavior F) (lam t)) ∨
  (∃ s t, Red (behavior F) (s ·ₗ t) ∧ Head () s)

theorem either (h : Fixed F a) (input : ∃ t, Red a (lam t)) :
    Beta F ident ∨ other F := by
  obtain ⟨t,a0⟩ := input
  obtain ⟨_,l,r⟩ := churchRosser.mp (h.trans a0.sound)
  obtain ⟨u,rfl,_⟩ := Shorten.binder r
  have q : Red (sub (fun _ => (closedIn a : T Unit)) (behavior F)) (closedIn (lam u)) := by
    rw [behavior,sub,closedSub,sub]
    exact l.map (f := closedIn) (fun d => d.rename _)
  have k : Mask () (behavior F) (sub (fun _ => closedIn a) (behavior F)) :=
    Mask.inst _ _ _ (by intro i h; cases i; contradiction)
  obtain ⟨v,x,m⟩ := k.pullRed q
  change Mask () v (lam _) at m
  cases m with
  | lam => exact .inr (.inl ⟨_,x⟩)
  | hide head =>
    cases head with
    | app g => exact .inr (.inr ⟨_,_,x,g⟩)
    | var =>
      have acts (b : Closed) : Fixed F b := by
        have d := subRed (fun _ => b) x
        simp only [behavior,sub,closedSub,closedSelf] at d
        exact d.sound
      exact .inl (omegaPair (acts _) (acts ident) (fun e => omegaNotI e.symm))

theorem excludes (h : other F) : ¬ Beta F ident := by
  intro idF
  have e : Beta (behavior F) (var ()) :=
    (Beta.app (weaken idF (Empty.elim : Empty → Unit)) .refl).trans .root
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  have z : Rigid (var ()) := rigidSpine () 0
  rw [z.eq q] at p
  rcases h with ⟨_,g⟩ | ⟨s,t,g,l⟩
  · obtain ⟨_,m,n⟩ := p.confluent g
    obtain ⟨_,k,_⟩ := Shorten.binder n
    cases (z.eq m).symm.trans k
  · have u := otherHead l t
    obtain ⟨_,m,n⟩ := p.confluent g
    rw [z.eq m] at n
    exact u n
where
  otherHead {s : T Unit} (l : Head () s) (t : T Unit) : ¬ Red (s ·ₗ t) (var ()) := by
    intro w
    obtain ⟨_,p,q⟩ := WeakHead.factor w
    cases p with
    | refl => cases q
    | step b =>
      have stop {u v : T Unit} (h : Head () u) (b : WeakHead.Head u v) : False := by
        induction h generalizing v with
        | var => cases b
        | app k ih =>
          cases b with
          | root => cases k
          | left a => exact ih a
      exact stop (.app l) b

#print axioms either
#print axioms excludes
end FrontierResearch.P28Names

namespace FrontierResearch.P28Bare
open T Factor BohmSeed Bohm Generator Probes
open OpenLabels.Wait (Zero finalArg slotZero)
open OpenLabels.Fill (Fills pull)
open P28Names (behavior omegaPair)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {a b F G Z U V W X Y H : Closed} {i j : Nat}
    {s : A → Option Closed} {m n : T A}

def Clean (a : Closed) := ∀ U V : Closed, Zero U → ¬ Part (U ·ₗ V) a

def Often (a : Closed) := ∀ b, Red a b → ∃ z, Red b z ∧ Clean z

/-- A fixed tuple of applications without any assumption about the operands. -/
inductive Spine (u : T A) : Nat → T A → Prop where
  | start : Spine u 0 u
  | push {i : Nat} {m n : T A} : Spine u i m → Spine u (i+1) (m ·ₗ n)

def Depth (i : Nat) (m : Closed) := ∃ T, Zero T ∧ Spine T i m

theorem Spine.inert (z : Zero U) (t : Spine U i X) : Zero X := by
  induction t with
  | start => exact z
  | push _ ih => exact slotZero ih _

theorem Depth.inert (p : Depth i X) : Zero X := by
  obtain ⟨_,z,t⟩ := p
  exact t.inert z

theorem Depth.strip (p : Depth (i+1) (U ·ₗ V)) : Depth i U := by
  obtain ⟨k,z,t⟩ := p
  cases t with | push h => exact ⟨k,z,h⟩

theorem Spine.project (t : Spine U i X) (z : Zero U) (q : Red X Y) :
    ∃ V, Red U V ∧ Spine V i Y := by
  induction t generalizing Y with
  | start => exact ⟨_,q,.start⟩
  | push h ih =>
    obtain ⟨_,_,rfl,u,_⟩ := finalArg (h.inert z) q
    obtain ⟨_,r,f⟩ := ih u
    exact ⟨_,r,.push f⟩

theorem Spine.advance (t : Spine U i X) (q : Red U V) :
    ∃ Y, Red X Y ∧ Spine V i Y := by
  induction t with
  | start => exact ⟨_,q,.start⟩
  | push _ ih =>
    obtain ⟨_,p,a⟩ := ih
    exact ⟨_,p.app .refl,.push a⟩

theorem Depth.advance (d : Depth i X) (q : Red X Y) : Depth i Y := by
  obtain ⟨_,z,t⟩ := d
  obtain ⟨_,r,s⟩ := t.project z q
  exact ⟨_,fun _ a => z _ (r.trans a),s⟩

theorem Spine.clean (t : Spine U i X) (c : Clean U) (s : Depth j X) :
    j ≤ i := by
  induction t generalizing j with
  | start =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨k,z,a⟩ := s
      cases a with | push h => exact (c _ _ (h.inert z) (partSelf _)).elim
  | push h ih =>
    cases j with
    | zero => omega
    | succ j => exact Nat.succ_le_succ (ih s.strip)

theorem Depth.applied (d : Depth i X) (p : 0 < i) :
    ∃ u v, Zero u ∧ X = u ·ₗ v := by
  obtain ⟨_,z,t⟩ := d
  cases t with
  | start => omega
  | push h => exact ⟨_,_,h.inert z,rfl⟩

def entry (X : Closed) : Unit → Option Closed := fun _ => some X

theorem locate (z : Fills s m n) :
    m = n ∨ ∃ i X Y, s i = some X ∧ Red X Y ∧ Part Y n := by
  induction z with
  | v => exact .inl rfl
  | atZero h _ a => exact .inr ⟨_,_,_,h,a,.here⟩
  | ap _ _ ih jh =>
    rcases ih with rfl|⟨_,_,_,h,d,p⟩
    · rcases jh with rfl|⟨_,_,_,h,d,p⟩
      · exact .inl rfl
      exact .inr ⟨_,_,_,h,d,.right p⟩
    exact .inr ⟨_,_,_,h,d,.left p⟩
  | abs _ ih =>
    rcases ih with rfl|⟨i,_,_,h,d,p⟩
    · exact .inl rfl
    cases i with
    | none => cases h
    | some i => exact .inr ⟨i,_,_,h,d,.under p⟩

theorem cleanFill {m : T Unit} (d : Depth i X) (p : 0 < i)
    (a : Fills (entry X) m (closedIn U)) (b : Clean U) : m = closedIn U := by
  rcases locate a with h|⟨v,x,y,s,r,e⟩
  · exact h
  have t : X = x := Option.some.inj s
  cases t
  obtain ⟨u,w,z,rfl⟩ := (d.advance r).applied p
  have g := FiniteIterates.partSub e (fun _ => ident)
  rw [closedSub,closedSelf] at g
  exact (b _ _ z g).elim

theorem plainEntry (H X : Closed) (z : Zero X) :
    Fills (entry X) (behavior H) (closedIn (H ·ₗ X)) :=
  .ap (OpenLabels.Fill.plain H Empty.elim (fun x => nomatch x))
    (.atZero rfl z .refl)

theorem closedUnique (h : (closedIn X : T Unit) = closedIn Y) : X = Y := by
  have e := congrArg (sub (fun _ => ident)) h
  rwa [closedSub,closedSelf,closedSub,closedSelf] at e

theorem readSpine {m : T Unit} (p : 0 < i) (d : Depth i X) (le : j ≤ i)
    (c : Clean U) (t : Spine U j Y) (a : Fills (entry X) m (closedIn Y)) :
    Spine (closedIn U) j m ∨ (i = j ∧ m = var ()) := by
  induction t generalizing m with
  | start =>
    rw [cleanFill d p a c]
    exact .inl .start
  | @push j y z h ih =>
    generalize eq : (closedIn (y ·ₗ z) : T Unit) = n at a
    cases a with
    | v g => cases g
    | atZero g _ r =>
      have u := Option.some.inj g
      cases u
      cases closedUnique eq
      have g := (Spine.push h).clean c (d.advance r)
      exact .inr ⟨by omega,rfl⟩
    | ap l _ =>
      have pair : ((closedIn y : T Unit) ·ₗ closedIn z) = _ := eq
      rw [← (T.app.inj pair).1] at l
      exact .inl (.push ((ih (by omega) l).resolve_right (by intro a; omega)))
    | abs => cases eq

def Front (H U : Closed) (j : Nat) :=
  ∃ V m, Red U V ∧ Red (behavior H) m ∧ Spine (closedIn V) j m

theorem idRead (h : Red (behavior H) (var ())) : Beta H ident := by
  have act (x : Closed) : Fixed H x := by
    have d := subRed (fun _ => x) h
    simp only [behavior,sub,closedSub,closedSelf] at d
    exact d.sound
  exact omegaPair (act _) (act ident) (fun d => omegaNotI d.symm)

theorem oneRead (p : 0 < i) (d : Depth i X) (le : j ≤ i)
    (w : Zero U) (s : Often U) (t : Spine U j Y) (r : Beta (H ·ₗ X) Y) :
    Front H U j ∨ (i = j ∧ Beta H ident) := by
  obtain ⟨_,l,q⟩ := churchRosser.mp r
  obtain ⟨V,h,hv⟩ := t.project w q
  obtain ⟨W,f,z⟩ := s V h
  obtain ⟨n,g,o⟩ := hv.advance f
  have k := (l.trans g).map (fun d => d.rename (Empty.elim : Empty → Unit))
  obtain ⟨m,e,a⟩ := pull (plainEntry H X d.inert) k
  rcases readSpine p d le z o a with a | ⟨c,rfl⟩
  · exact .inl ⟨W,m,h.trans f,e,a⟩
  exact .inr ⟨c,idRead e⟩

theorem Spine.close {m : T Unit} (h : Spine (closedIn U) j m) (x : Closed) :
    Spine U j (sub (fun _ => x) m) := by
  generalize eq : (closedIn U : T Unit) = y at h
  induction h with
  | start =>
    cases eq
    rw [closedSub,closedSelf]
    exact .start
  | push _ ih => exact .push ih

theorem Front.all (h : Front H U j) (x : Closed) :
    ∃ y z, Red (H ·ₗ x) y ∧ Red U z ∧ Spine z j y := by
  obtain ⟨v,m,e,d,h⟩ := h
  have r := subRed (fun _ => x) d
  simp only [behavior,sub,closedSub,closedSelf] at r
  exact ⟨_,_,r,e,h.close x⟩

theorem Front.point (h : Front H U 1) (f : Fixed H a) :
    ∃ v, Beta a (U ·ₗ v) := by
  obtain ⟨y,z,r,d,t⟩ := h.all a
  have q := f.symm.trans r.sound
  cases t with
  | push b =>
    cases b with
    | start => exact ⟨_,q.trans (.app d.sound.symm .refl)⟩

theorem checkId (w : Zero U) (s : Often U)
    (f : Fixed H a) (k : ∀ v, ¬ Beta a (U ·ₗ v))
    (q : Beta (H ·ₗ (U ·ₗ X)) (U ·ₗ Y)) : Beta H ident ∧ Beta X Y := by
  have p := oneRead (i := 1) (j := 1) (by decide)
    ⟨_,w,.push .start⟩ (Nat.le_refl _) w s (.push .start) q
  have d : Beta H ident := by
    rcases p with h|v
    · obtain ⟨_,u⟩ := h.point f
      exact (k _ u).elim
    exact v.2
  exact ⟨d,(ZeroReturn.Sequence.cancelBoth w w
    (Beta.root.symm.trans ((Beta.app d.symm .refl).trans q))).2⟩

#print axioms oneRead
#print axioms checkId

open OpenLabels.Wait (state driver Continues cofinal)
open OpenLabels.Parts (nonnormal appPart controllerPart)
open Factor (normal)

theorem stage (F t : Closed) (r : normal t = true) : Clean (state F t) := by
  intro u v z h
  have q : normal (u ·ₗ v) ≠ true := nonnormal (slotZero z v)
  rcases appPart h with r | k | b
  · have d : u = driver ·ₗ driver := (T.app.inj r).1
    rw [d] at z
    exact z _ fire
  · rcases appPart k with e | a | b
    · have d : u = driver := (T.app.inj e).1
      rw [d] at z
      exact z _ .refl
    · exact q (OpenLabels.Parts.normalPart a rfl)
    exact q (OpenLabels.Parts.normalPart b rfl)
  exact q (OpenLabels.Parts.normalPart b (OpenLabels.Wait.fresh F t r))

theorem atWait {n : Nat → Closed} (g : Continues F n) (i : Nat) :
    Often (state F (n i)) := by
  intro x r
  obtain ⟨j,s⟩ := cofinal g r
  exact ⟨_,s,stage _ _ (g.normalStep j)⟩

#print axioms atWait

theorem zerosMap (u : Zero (G ·ₗ X)) (z : Zero Y) : Zero (G ·ₗ Y) := by
  intro t r
  have k := r.map (fun d => d.rename (Empty.elim : Empty → Unit))
  obtain ⟨m,e,a⟩ := pull (plainEntry G Y z) k
  change Fills _ _ (lam _) at a
  obtain ⟨v,rfl,_⟩ := OpenLabels.Fill.binder a
  have h := subRed (fun _ => X) e
  simp only [behavior,sub,closedSub,closedSelf] at h
  exact u _ h

theorem lock (u : Zero (G ·ₗ X))
    (p : Beta (H ·ₗ (G ·ₗ omegaTerm)) omegaTerm)
    (q : Beta (H ·ₗ (G ·ₗ ident)) ident) : Beta H ident ∧ Beta G ident := by
  have z : Zero omegaTerm := by
    intro t h
    cases omegaRigid.eq h
  have a : Beta H ident := by
    obtain ⟨_,l,r⟩ := churchRosser.mp p
    rw [omegaRigid.eq r] at l
    have d := l.map (fun k => k.rename (Empty.elim : Empty → Unit))
    obtain ⟨m,e,g⟩ := pull (plainEntry H _ (zerosMap u z)) d
    rcases JoinCost.Zero.rootOrSame g (JoinCost.Zero.clean rfl)
        (JoinCost.Zero.clean rfl) with rfl|rfl
    · exact idRead e
    · have h := subRed (fun _ => (G ·ₗ ident)) e
      simp only [behavior,sub,closedSub,closedSelf] at h
      exact (omegaNotI (h.sound.symm.trans q)).elim
  have go (y : Closed) : Beta (G ·ₗ y) (H ·ₗ (G ·ₗ y)) :=
    Beta.root.symm.trans (.app a.symm .refl)
  exact ⟨a,omegaPair ((go _).trans p) ((go _).trans q) (fun d => omegaNotI d.symm)⟩

#print axioms zerosMap
#print axioms lock

def after (H G : Closed) := lam (ren some H ·ₗ (ren some G ·ₗ var none))

theorem afterApply (H G x : Closed) : Beta (after H G ·ₗ x) (H ·ₗ (G ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact .refl

theorem moved (z : Zero a) (q : Beta b a) : Zero b := by
  intro t r
  obtain ⟨_,l,d⟩ := churchRosser.mp (q.symm.trans r.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder d
  exact z _ l

theorem twoRead (w : Zero U) (s : Often U)
    (f : Beta (H ·ₗ (G ·ₗ a)) a) (k : ∀ v, ¬ Beta a (U ·ₗ v))
    (p : Zero (G ·ₗ b)) (q : Beta (H ·ₗ (G ·ₗ (U ·ₗ X))) (U ·ₗ Y)) :
    Beta H ident ∧ Beta G ident ∧ Beta X Y := by
  obtain ⟨h,e⟩ := checkId w s ((afterApply _ _ _).trans f) k ((afterApply _ _ _).trans q)
  have both (t : Closed) : Beta (H ·ₗ (G ·ₗ t)) t :=
    (afterApply _ _ _).symm.trans ((Beta.app h .refl).trans Beta.root)
  obtain ⟨l,r⟩ := lock p (both _) (both _)
  exact ⟨l,r,e⟩

theorem zeroPair (w : Zero U) (s : Often U) (z : Zero b)
    (f : Fixed H a) (g : Fixed G a) (gb : Fixed G b)
    (k : ∀ v, ¬ Beta a (U ·ₗ v)) (q : Beta (H ·ₗ (G ·ₗ (U ·ₗ X))) (U ·ₗ Y)) :
    Beta H ident ∧ Beta G ident ∧ Beta X Y :=
  twoRead w s ((Beta.app .refl g).trans f) k (moved z gb) q

#print axioms twoRead
#print axioms zeroPair

theorem reading {B : Type} (a : Fills s m n) {σ : A → T B}
    (d : ∀ i X, s i = some X → σ i = closedIn X) : Red (sub σ m) (sub σ n) := by
  induction a generalizing B with
  | v => exact .refl
  | atZero e _ r =>
    rw [sub,d _ _ e,closedSub]
    exact r.map (fun k => k.rename _)
  | ap _ _ ih jh => exact (ih d).app (jh d)
  | abs _ ih =>
    apply Red.lam
    apply ih
    rintro (_|i) X p
    · cases p
    rw [up,d i X p,OpenLabels.Fill.renClosed]

theorem readAt {m : T Unit} (d : Fills (entry X) m (closedIn Z)) :
    Red (sub (fun _ => X) m) Z := by
  have t := reading d (σ := fun _ => X) (fun _ Y p => by
    rw [closedSelf]; exact Option.some.inj p)
  rwa [closedSub,closedSelf] at t

/-- Only positive beta data, once the operator Z of a known display is fixed. -/
def Split (H a Z : Closed) :=
  ∃ l r, Red (behavior H) (l ·ₗ r) ∧ Beta (sub (fun _ => a) l) Z

theorem display (f : Fixed H a) (g : Beta a (Z ·ₗ V)) (z : Zero Z) :
    Beta H ident ∨ Split H a Z := by
  obtain ⟨_,l,r⟩ := churchRosser.mp (f.trans g)
  obtain ⟨u,v,rfl,s,_⟩ := finalArg z r
  have y := l.map (fun k => k.rename (Empty.elim : Empty → Unit))
  obtain ⟨m,e,d⟩ := pull (plainEntry H a (moved (slotZero z V) g)) y
  change Fills _ _ (closedIn u ·ₗ closedIn v) at d
  generalize eq : (closedIn u : T Unit) ·ₗ closedIn v = w at d
  cases d with
  | atZero => exact .inl (idRead e)
  | ap p _ =>
    cases eq
    exact .inr ⟨_,_,e,(readAt p).sound.trans s.sound.symm⟩
  | _ => cases eq

theorem noTail {x : A} (d : Red (m ·ₗ n) (var x)) : ∃ t, Red m (lam t) := by
  generalize e : m ·ₗ n = v at d
  generalize f : var x = w at d
  induction d generalizing m n with
  | refl => cases e.trans f.symm
  | step h _ ih =>
    cases e
    cases h with
    | root => exact ⟨_,.refl⟩
    | app k _ =>
      obtain ⟨_,l⟩ := ih rfl f
      exact ⟨_,.step k l⟩

theorem excludeSplit (z : Zero Z) (h : Split H a Z) : ¬ Beta H ident := by
  rintro q
  obtain ⟨l,r,h,d⟩ := h
  have e : Beta (behavior H) (var ()) :=
    (Beta.app (weaken q (Empty.elim : Empty → Unit)) .refl).trans .root
  obtain ⟨_,u,v⟩ := churchRosser.mp (h.sound.symm.trans e)
  have w : Rigid (var ()) := rigidSpine () 0
  rw [w.eq v] at u
  obtain ⟨_,j⟩ := noTail u
  exact moved z d _ (subRed (fun _ => a) j)

#print axioms display
#print axioms excludeSplit

end FrontierResearch.P28Bare

namespace FrontierResearch.P28Loop
open T Factor BohmSeed Probes Recurrence
open FrontierResearch.Injective (box boxCongr project subBox)
open OpenLabels.Wait (Zero finalArg slotZero)
open WeakHead (Head Path Below)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {G H F D x y z u v w i j l a b p q k t r : Closed}

def spin : Closed := lam (lam ((var (some none) ·ₗ var (some none)) ·ₗ var none))
def wheel := spin ·ₗ spin
def ready : Closed := lam (ren some wheel ·ₗ var none)
def loop (x : Closed) := wheel ·ₗ x

theorem tick : Head wheel ready := .root
theorem turn (x : Closed) : Head (ready ·ₗ x) (loop x) := .root

theorem stops (d : Path y z) (p : y = loop x ∨ y = ready ·ₗ x) :
    z = loop x ∨ z = ready ·ₗ x := by
  induction d with
  | refl => exact p
  | step h _ ih =>
    apply ih
    rcases p with rfl|rfl
    · exact .inr (h.det (.left tick))
    exact .inl (h.det (turn _))

theorem openLoop (a : Red (loop x) z) :
    ∃ l r, z = l ·ₗ r ∧ Red wheel l ∧ Red x r := by
  obtain ⟨_,h,b⟩ := WeakHead.factor a
  rcases stops h (.inl rfl) with rfl|rfl
  · cases b with | app f g => exact ⟨_,_,rfl,f.red,g⟩
  cases b with | app f g => exact ⟨_,_,rfl,.step tick.par f.red,g⟩

theorem zero (x : Closed) : Zero (loop x) := by
  intro b h
  obtain ⟨_,_,e,_⟩ := openLoop h
  cases e

theorem active (h : Zero l) (d : Red (loop x) (l ·ₗ r)) : False := by
  obtain ⟨_,_,e,g,_⟩ := openLoop d
  cases e
  obtain ⟨_,k,f⟩ := g.confluent (.step tick.par .refl)
  obtain ⟨_,rfl,_⟩ := Shorten.binder f
  exact h _ k

theorem read (q : Beta (loop x) (loop y)) : Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp q
  obtain ⟨_,_,rfl,_,a⟩ := openLoop l
  obtain ⟨_,_,e,_,b⟩ := openLoop r
  cases e
  exact a.sound.trans b.sound.symm

theorem avoids (q : Zero l) : ¬ Beta (l ·ₗ r) (loop x) := by
  intro d
  obtain ⟨_,l,r⟩ := churchRosser.mp d
  obtain ⟨_,_,rfl,g,_⟩ := finalArg q l
  exact active (fun _ z => q _ (g.trans z)) r

#print axioms avoids
#print axioms read

def frame (k d : T A) :=
  lam (ren Empty.elim wheel ·ₗ box (ren some d ·ₗ ren some d ·ₗ var none) (ren some k))
def wing (k : Closed) := lam (frame (ren some k) (var none))
def nest (k t : Closed) := wing k ·ₗ wing k ·ₗ t
def later (k t : Closed) := loop (box (nest k t) k)

theorem frameSub {B : Type} (s : A → T B) (k d : T A) :
    sub s (frame k d) = frame (sub s k) (sub s d) := by
  simp only [frame,sub,subBox,shift]
  rw [← Bohm.closedIn, Bohm.closedSub]
  rfl

theorem first (k : Closed) : Head (wing k ·ₗ wing k) (frame k (wing k)) := by
  have t : Head (wing k ·ₗ wing k)
      (sub (plug (wing k)) (frame (ren some k) (var none))) := .root
  rwa [frameSub,cancel] at t

theorem second (k t : Closed) : Head (frame k (wing k) ·ₗ t) (later k t) := by
  let m := ren Empty.elim wheel ·ₗ
    box (ren some (wing k) ·ₗ ren some (wing k) ·ₗ var none) (ren some k)
  have h : Head (frame k (wing k) ·ₗ t) (sub (plug t) m) := .root
  simp only [m,sub,subBox,cancel] at h
  exact h

theorem fire (k t : Closed) : Red (nest k t) (later k t) :=
  .step (Head.left (first k)).par (.step (second k t).par .refl)

theorem before (d : Path y z) (p : y = nest k t ∨ y = frame k (wing k) ·ₗ t ∨
    y = later k t ∨ y = ready ·ₗ box (nest k t) k) :
    z = nest k t ∨ z = frame k (wing k) ·ₗ t ∨
    z = later k t ∨ z = ready ·ₗ box (nest k t) k := by
  induction d with
  | refl => exact p
  | step h _ ih =>
    apply ih
    rcases p with rfl|rfl|rfl|rfl
    · exact .inr (.inl (h.det (.left (first k))))
    · exact .inr (.inr (.inl (h.det (second k t))))
    · exact .inr (.inr (.inr (h.det (.left tick))))
    exact .inr (.inr (.inl (h.det (turn _))))

theorem trace (d : Red (nest k t) z) :
    ∃ l r, z = l ·ₗ r ∧ (Red t r ∨ Red (box (nest k t) k) r) := by
  obtain ⟨_,h,b⟩ := WeakHead.factor d
  rcases before h (k := k) (t := t) (.inl rfl) with rfl|rfl|rfl|rfl
  · cases b with | app _ a => exact ⟨_,_,rfl,.inl a⟩
  · cases b with | app _ a => exact ⟨_,_,rfl,.inl a⟩
  · cases b with | app _ a => exact ⟨_,_,rfl,.inr a⟩
  cases b with | app _ a => exact ⟨_,_,rfl,.inr a⟩

theorem neverBox (q : Zero x) (l : Red x z) (r : Red (box a b) z) : False := by
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact q _ l

theorem descend {z : Closed} (a : Zero t) (b : Zero u) (l : Red (nest k t) z) (r : Red (nest k u) z) :
    Beta t u := by
  obtain ⟨_,_,rfl,p⟩ := trace l
  obtain ⟨_,_,e,q⟩ := trace r
  cases e
  rcases p with p|p <;> rcases q with q|q
  · exact p.sound.trans q.sound.symm
  · exact (neverBox a p q).elim
  · exact (neverBox b q p).elim
  obtain ⟨_,g,f,h⟩ := TwoClasses.Return.boxSmaller p q
  exact descend a b g f
termination_by nodes z
decreasing_by subst_vars; rw [nodes]; omega

#print axioms descend

def Core (x : Closed) := ∃ y, Beta x (loop y)

theorem Core.move (h : Core x) (q : Beta x y) : Core y := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,q.symm.trans e⟩

theorem Core.zero (h : Core x) : Zero x := by
  obtain ⟨_,d⟩ := h
  intro b r
  obtain ⟨_,l,t⟩ := churchRosser.mp (d.symm.trans r.sound)
  obtain ⟨_,rfl,_⟩ := Shorten.binder t
  exact P28Loop.zero _ _ l

theorem Core.hidden (h : Core x) (a : Zero p) : ¬ Beta x (p ·ₗ q) := by
  obtain ⟨_,e⟩ := h
  exact fun g => avoids a (g.symm.trans e)

theorem coreNest (k t : Closed) : Core (nest k t) := ⟨_,(fire k t).sound⟩

def paint (k x : Closed) := loop (box x k)

theorem paintInj (h : Beta (paint k x) (paint t y)) : Beta x y ∧ Beta k t :=
  project (read h)

theorem paintFixed (k t : Closed) : Beta (paint k (nest k t)) (nest k t) := (fire k t).sound.symm

theorem distinct (a : Zero t) (b : Zero u) (h : Beta (nest k t) (nest k u)) : Beta t u := by
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact descend a b l r

theorem omegaIsZero : Zero omegaTerm := by
  intro b h
  cases Bohm.omegaRigid.eq h

def badge (n : Nat) := omegaTerm ·ₗ witness n

theorem tags (k : Closed) (n m : Nat) (h : Beta (nest k (badge n)) (nest k (badge m))) : n = m := by
  have z := omegaIsZero
  have q := distinct (slotZero z _) (slotZero z _) h
  obtain ⟨_,l,r⟩ := churchRosser.mp q
  obtain ⟨_,_,rfl,_,a⟩ := finalArg z l
  obtain ⟨_,_,e,_,b⟩ := finalArg z r
  cases e
  exact witnessDistinct n m (a.sound.trans b.sound.symm)

def runOne (C J : Closed) : Closed :=
  lam (ren some wheel ·ₗ box (var none)
    (ren some C ·ₗ box (var none) (ren some J ·ₗ var none)))

theorem runOneApply (C J x : Closed) : Beta (runOne C J ·ₗ x)
    (paint (C ·ₗ box x (J ·ₗ x)) x) := by
  apply Beta.trans Beta.root
  simp only [sub,subBox,cancel]
  exact .refl

variable {C J K : Closed}

structure Classify (C k : Closed) : Prop where
  good : ∀ {x}, Core x → ∀ u, Beta (C ·ₗ box x u) k
  test : ∀ {x u v}, ¬ Core x → Beta (C ·ₗ box x u) (C ·ₗ box x v) → Beta u v

theorem inside (h : Classify C k) (p : Core x) : Beta (runOne C J ·ₗ x) (paint k x) :=
  (runOneApply _ _ _).trans (.app .refl (boxCongr .refl (h.good p _)))

theorem lands (C J x : Closed) : Core (runOne C J ·ₗ x) := ⟨_,runOneApply _ _ _⟩

theorem inject (e : Beta (runOne C J ·ₗ x) (runOne G K ·ₗ y)) : Beta x y :=
  (paintInj ((runOneApply _ _ _).symm.trans (e.trans (runOneApply _ _ _)))).1

theorem agreement (h : Classify C k) :
    Beta (runOne C J ·ₗ x) (runOne C K ·ₗ x) ↔ Core x ∨ Beta (J ·ₗ x) (K ·ₗ x) := by
  constructor
  · intro e
    by_cases q : Core x
    · exact .inl q
    exact .inr (h.test q
      (paintInj ((runOneApply _ _ _).symm.trans (e.trans (runOneApply _ _ _)))).2)
  rintro (p|b)
  · exact (inside h p).trans (inside h p).symm
  exact (runOneApply _ _ _).trans ((Beta.app .refl (boxCongr .refl
    (.app .refl (boxCongr .refl b)))).trans (runOneApply _ _ _).symm)

theorem waits (h : Classify C k) (z : Zero x) :
    Beta (runOne C J ·ₗ (x ·ₗ u)) (runOne C K ·ₗ (x ·ₗ u)) ↔
      Beta (J ·ₗ (x ·ₗ u)) (K ·ₗ (x ·ₗ u)) :=
  (agreement h).trans (or_iff_right (fun p => p.hidden z .refl))

theorem common (h : Classify C k) (J : Closed) : Infinite (runOne C J) :=
  ⟨fun n => nest k (badge n), fun _ =>
    (inside h (coreNest _ _)).trans (paintFixed _ _), tags k⟩

#print axioms common
#print axioms inject
#print axioms waits

def mix (C : Closed) : List Closed → Closed → Closed
  | [], x => x
  | J :: y, x => runOne C J ·ₗ mix C y x

def power (k : Closed) : Nat → Closed → Closed
  | 0, x => x
  | n+1, x => paint k (power k n x)

theorem carries (h : Classify C k) (p : Core x) (js : List Closed) :
    Core (mix C js x) ∧ Beta (mix C js x) (power k js.length x) := by
  induction js with
  | nil => exact ⟨p,.refl⟩
  | cons j js ih =>
    exact ⟨lands _ _ _, (inside h ih.1).trans (.app .refl (boxCongr ih.2 .refl))⟩

theorem same (h : Classify C k) (j : Closed) (js : List Closed) :
    Beta (mix C (j :: js) x) x ↔ Beta (power k (js.length+1) x) x := by
  constructor
  · intro l
    have d := (lands _ _ _).move l
    exact (carries h d (j::js)).2.symm.trans l
  intro l
  have d : Core x := ⟨_,l.symm⟩
  exact (carries h d (j::js)).2.trans l

theorem shared (h : Classify C k) (js : List Closed) (t : Closed) :
    Beta (mix C js (nest k t)) (nest k t) := by
  induction js with
  | nil => exact .refl
  | cons j js ih =>
    exact (Beta.app .refl ih).trans ((inside h (coreNest _ _)).trans (paintFixed _ _))

def InBlock (m : Closed) := ∃ x u, Core x ∧ Beta m (box x u)
def Rel (m n : Closed) := Beta m n ∨ (InBlock m ∧ InBlock n)
def start := box (loop ident) ident
def ListOK (c : Stages.Data) :=
  (∀ i, Rel (Stages.entry c i) (Stages.twice c i)) ∧
  ∀ x u, Core x → ∃ i,
    Beta (Stages.entry c i) (box x u) ∧ Beta (Stages.twice c i) start

theorem InBlock.move (h : InBlock x) (q : Beta x y) : InBlock y := by
  obtain ⟨_,_,p,t⟩ := h
  exact ⟨_,_,p,q.symm.trans t⟩

theorem InBlock.specialize (h : InBlock (box x u)) : Core x := by
  obtain ⟨_,_,p,t⟩ := h
  exact p.move (project t).1.symm

theorem Rel.rev (h : Rel x y) : Rel y x := h.imp Beta.symm And.symm

theorem Rel.join (h : Rel x y) (q : Rel y z) : Rel x z := by
  rcases h with d|⟨a,b⟩ <;> rcases q with e|⟨p,t⟩
  · exact .inl (d.trans e)
  · exact .inr ⟨p.move d.symm,t⟩
  · exact .inr ⟨a,b.move e⟩
  exact .inr ⟨a,t⟩

theorem printed {c : Stages.Data} (d : ListOK c) :
    Classify (Stages.classifier c) (Stages.classifier c ·ₗ start) := by
  constructor
  · intro x e u
    obtain ⟨i,p,q⟩ := d.2 x u e
    exact (Beta.app .refl p.symm).trans ((Links.realize c i).trans (.app .refl q))
  intro x u v h q
  rcases Links.least (D := Rel) (fun d => .inl d) Rel.rev Rel.join d.1 q with r|r
  · exact (project r).2
  exact (h r.1.specialize).elim

#print axioms same
#print axioms shared
#print axioms printed

open Bohm (closedIn)
open P28Bare (entry plainEntry idRead)
open P28Names (behavior)
open OpenLabels.Fill (Fills pull)
open FastestPoint.Development (dev)
open JoinCost.Zero (Clear noChange combine clean)

theorem wheelClear : Clear wheel :=
  combine (clean rfl) (clean rfl) (fun d => d _ (.step tick.par .refl))

theorem cycle : Red (dev ready) ready := by
  apply Red.lam
  exact Red.step (Par.root (.refl _) (.refl _)) .refl

theorem reachReady (r : Red wheel x) : Red x ready := by
  obtain ⟨_,l,h⟩ := r.confluent (.step tick.par .refl)
  obtain ⟨_,p⟩ := Size13Audit.Cycles.cofinal (fun _ => ready) (fun _ => cycle) h
  exact l.trans p

theorem plainReady {m : T Unit} (r : Fills (entry x) m (closedIn ready)) :
    m = closedIn ready := by
  change Fills _ _ (lam ((closedIn wheel) ·ₗ var none)) at r
  obtain ⟨_,rfl,u⟩ := OpenLabels.Fill.binder r
  generalize e : ((closedIn wheel : T (Option Unit)) ·ₗ var none) = n at u
  cases u with
  | @atZero _ _ _ _ Y _ _ _ =>
    cases Y with
    | app a b =>
      have h := (T.app.inj e).2
      cases b with
      | var i => cases i
      | _ => cases h
    | _ => cases e
  | ap v t =>
    cases e
    rw [noChange v wheelClear]
    generalize f : (var none : T (Option Unit)) = y at t
    cases t with
    | v => cases f; rfl
    | @atZero _ _ _ _ Y _ _ _ =>
      cases Y with
      | var i => cases i
      | _ => cases f
    | _ => cases f
  | _ => cases e

def Front (H : Closed) := ∃ t, Red (behavior H) (closedIn ready ·ₗ t)

theorem test (h : Core x) (q : Fixed H x) : Beta H ident ∨ Front H := by
  obtain ⟨t,a⟩ := h
  obtain ⟨_,l,r⟩ := churchRosser.mp (q.trans a)
  obtain ⟨_,v,rfl,g,_⟩ := openLoop r
  have y := (l.trans ((reachReady g).app .refl)).map (fun d => d.rename (Empty.elim : Empty → Unit))
  obtain ⟨m,e,d⟩ := pull (plainEntry H x (Core.zero ⟨_,a⟩)) y
  change Fills _ _ (closedIn ready ·ₗ closedIn v) at d
  generalize eq : (closedIn ready : T Unit) ·ₗ closedIn v = w at d
  cases d with
  | atZero => exact .inl (idRead e)
  | ap p _ =>
    cases eq
    rw [plainReady p] at e
    exact .inr ⟨_,e⟩
  | _ => cases eq

theorem notIdentity (h : Front H) : ¬ Beta H ident := by
  rintro d
  obtain ⟨t,e⟩ := h
  have p := subRed (fun _ => ident) e
  simp only [behavior,sub,Bohm.closedSub,Bohm.closedSelf] at p
  have q : Beta (ready ·ₗ sub (fun _ => ident) t) ident :=
    p.sound.symm.trans ((Beta.app d .refl).trans .root)
  have f := (turn _).par.sound.symm.trans q
  exact (Core.zero (x := ident) ⟨_,f.symm⟩) _ .refl

#print axioms test
#print axioms notIdentity

end FrontierResearch.P28Loop

namespace FrontierResearch.P28Carrier
open T Factor BohmSeed Probes
open FrontierResearch.Injective (box boxCongr project fst snd fstBox sndBox it itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {G H F D x y z u v w i j l : Closed}

def blank : Closed := box omegaTerm ident
def packet (x u : T A) := box I (box x u)
def mark (G : Closed) := G ·ₗ blank
def code (G x u : T A) := G ·ₗ packet x u
def put (G z : Closed) := box z (mark G)
def At (G x : Closed) : Prop := ∃ z, Beta x (put G z)

def Hop (G x y : Closed) : Prop := ∃ w u, Beta y (box w (code G x u))

inductive Walk (G : Closed) : Closed → Closed → Prop where
  | one {x y : Closed} : Hop G x y → Walk G x y
  | last {x y z : Closed} : Walk G x y → Hop G y z → Walk G x z

def Accept (G x : Closed) := At G x ∨ Walk G x x

theorem codeEq (h : Beta G H) (p : Beta x y) (q : Beta u v) :
    Beta (code G x u) (code H y v) :=
  .app h (boxCongr .refl (boxCongr p q))

theorem atEq (a : At G x) (h : Beta G H) (p : Beta x y) : At H y := by
  obtain ⟨_,e⟩ := a
  exact ⟨_,p.symm.trans (e.trans (boxCongr .refl (.app h .refl)))⟩

theorem Hop.move (a : Hop G x y) (h : Beta G H) (p : Beta x u) (q : Beta y v) : Hop H u v := by
  obtain ⟨w,j,e⟩ := a
  exact ⟨w,j,q.symm.trans (e.trans (boxCongr .refl (codeEq h p .refl)))⟩

theorem Walk.move (a : Walk G x y) (h : Beta G H) (p : Beta x u) (q : Beta y v) : Walk H u v := by
  induction a generalizing u v with
  | one k => exact .one (k.move h p q)
  | last _ k ih => exact .last (ih p .refl) (k.move h .refl q)

theorem Walk.chain (a : Walk G x y) (b : Walk G y z) : Walk G x z := by
  induction b with
  | one h => exact .last a h
  | last _ h ih => exact .last ih h

theorem acceptMove (a : Accept G x) (h : Beta G H) (p : Beta x y) : Accept H y :=
  a.imp (fun t => atEq t h p) (fun t => t.move h p p)

def Fires (G : Closed) := ∀ x u, Accept G x → Beta (code G x u) (mark G)

theorem hopAt (f : Fires G) (a : Accept G x) (b : Hop G x y) : At G y := by
  obtain ⟨w,u,q⟩ := b
  exact ⟨w,q.trans (boxCongr .refl (f x u a))⟩

theorem exactAt (f : Fires G) (a : Accept G x) : At G x := by
  rcases a with t|d
  · exact t
  cases d with
  | one h => exact hopAt f (.inr (.one h)) h
  | last w h => exact hopAt f (.inr ((Walk.one h).chain w)) h

theorem noOutsideCycle (f : Fires G) (a : ¬ At G x) (p : Walk G x y) :
    ¬ Beta y x := fun h => a (exactAt f (.inr (p.move .refl .refl h)))

#print axioms exactAt
#print axioms noOutsideCycle

def Block (G z : Closed) :=
  Beta z (box G blank) ∨ ∃ x u, Accept G x ∧ Beta z (box G (packet x u))

def Rel (z w : Closed) := Beta z w ∨ ∃ G, Block G z ∧ Block G w

theorem Block.move (a : Block G z) (h : Beta G H) (p : Beta z w) : Block H w := by
  rcases a with t|⟨x,u,t,e⟩
  · exact .inl (p.symm.trans (t.trans (boxCongr h .refl)))
  exact .inr ⟨x,u,acceptMove t h .refl,p.symm.trans (e.trans (boxCongr h .refl))⟩

theorem Block.key (a : Block G z) : Beta (fst z) G := by
  rcases a with e|⟨_,_,_,e⟩ <;> exact (Beta.app e .refl).trans (fstBox _ _)

theorem Rel.rev (a : Rel z w) : Rel w z := by
  rcases a with e|⟨g,b,c⟩
  · exact .inl e.symm
  exact .inr ⟨g,c,b⟩

theorem Rel.join (a : Rel x y) (b : Rel y z) : Rel x z := by
  rcases a with e|⟨g,p,q⟩ <;> rcases b with d|⟨h,r,s⟩
  · exact .inl (e.trans d)
  · exact .inr ⟨h,r.move .refl e.symm,s⟩
  · exact .inr ⟨g,p,q.move .refl d⟩
  exact .inr ⟨g,p,s.move (r.key.symm.trans q.key) .refl⟩

theorem Block.unbox (b : Block H (box G (packet x u))) : Accept G x := by
  rcases b with t|⟨y,v,k,e⟩
  · exact (omegaNotI (project (project t).2).1.symm).elim
  have p := project e
  have q := project (project p.2).2
  exact acceptMove k p.1.symm q.1.symm

def Dots (c : Stages.Data) :=
  (∀ i, Rel (Stages.entry c i) (Stages.twice c i)) ∧
  ∀ G x u, Accept G x → ∃ i,
    Beta (Stages.entry c i) (box G (packet x u)) ∧ Beta (Stages.twice c i) (box G blank)

def Exact (C : Closed) := ∀ z w, Beta (C ·ₗ z) (C ·ₗ w) ↔ Rel z w

theorem blockLink {c : Stages.Data} (d : Dots c) (a : Block G z) :
    Beta (Stages.classifier c ·ₗ z) (Stages.classifier c ·ₗ box G blank) := by
  rcases a with t|⟨x,u,t,e⟩
  · exact .app .refl t
  obtain ⟨i,p,q⟩ := d.2 G x u t
  exact (Beta.app .refl (e.trans p.symm)).trans ((Links.realize c i).trans (.app .refl q))

theorem printed {c : Stages.Data} (d : Dots c) : Exact (Stages.classifier c) := by
  intro z w
  refine ⟨Links.least (D := Rel) (fun h => .inl h) Rel.rev Rel.join d.1,?_⟩
  rintro (e|⟨_,b,a⟩)
  · exact .app .refl e
  exact (blockLink d b).trans (blockLink d a).symm

#print axioms printed

open FrontierResearch.Injective (subBox)
variable {C : Closed} {c : Stages.Data}

def inner (C G : T A) := lam (ren some C ·ₗ box (ren some G) (var none))
def build (C : T A) := lam (inner (ren some C) (var none))
def tied (C : T A) := point (build C)

theorem subInner {B : Type} (s : A → T B) (C G : T A) :
    sub s (inner C G) = inner (sub s C) (sub s G) := by
  rw [inner,sub,sub,subBox,shift,shift]
  rfl

theorem unfold (C z : Closed) : Beta (tied C ·ₗ z) (C ·ₗ box (tied C) z) := by
  apply Beta.trans (.app (pointFixed (build C)).symm .refl)
  apply Beta.trans (.app Beta.root .refl)
  rw [subInner,cancel]
  apply Beta.trans Beta.root
  simp only [sub,subBox,cancel]
  exact .refl

theorem keyTest (e : Exact C) (x u : Closed) :
    Beta (code (tied C) x u) (mark (tied C)) ↔ Accept (tied C) x := by
  constructor
  · intro h
    have d := (e _ _).mp ((unfold C (packet x u)).symm.trans (h.trans (unfold C blank)))
    rcases d with d|⟨_,p,_⟩
    · exact (omegaNotI (project (project d).2).1.symm).elim
    exact p.unbox
  intro t
  exact (unfold C _).trans (((e _ _).mpr (.inr ⟨_,.inr ⟨_,u,t,.refl⟩,.inl .refl⟩)).trans
    (unfold C blank).symm)

theorem fires (e : Exact C) : Fires (tied C) :=
  fun x u => (keyTest e x u).mpr

structure Good (G : Closed) : Prop where
  trigger : Fires G
  key : ∀ {x u}, Beta (code G x u) (mark G) → At G x
  off : ∀ {x u y v}, ¬ At G x → Beta (code G x u) (code G y v) → Beta x y ∧ Beta u v

theorem install (e : Exact C) : Good (tied C) := by
  refine ⟨fires e,fun h => exactAt (fires e) ((keyTest e _ _).mp h),?_⟩
  intro x u y v o h
  have t := (e _ _).mp ((unfold C (packet x u)).symm.trans (h.trans (unfold C (packet y v))))
  rcases t with p|⟨_,p,_⟩
  · exact project (project (project p).2).2
  exact (o (exactAt (fires e) p.unbox)).elim

theorem Good.shape (d : Good G) :
    Beta (code G x u) (code G y v) ↔
      (At G x ∧ At G y) ∨ (Beta x y ∧ Beta u v) := by
  constructor
  · intro t
    by_cases h : At G x
    · exact .inl ⟨h,d.key (t.symm.trans (d.trigger _ u (.inl h)))⟩
    exact .inr (d.off h t)
  rintro (⟨h,k⟩|⟨h,k⟩)
  · exact (d.trigger _ _ (.inl h)).trans (d.trigger _ _ (.inl k)).symm
  exact codeEq .refl h k

theorem fromPrinter (p : Dots c) : Good (tied (Stages.classifier c)) := install (printed p)

#print axioms fromPrinter
#print axioms Good.shape

def step (G F Q u x : T A) := box (F ·ₗ fst x) (code G x (Q ·ₗ box x u))
def op (G F Q u : T A) := lam (step (ren some G) (ren some F) (ren some Q)
  (ren some u) (var none))

theorem works (G F Q u x : Closed) : Beta (op G F Q u ·ₗ x) (step G F Q u x) := by
  apply Beta.trans Beta.root
  simp only [step,subBox,code,packet,sub,cancel,fst,K,I,up]
  exact .refl

variable {Q R : Closed}

theorem opHop (G F Q u x : Closed) : Hop G x (op G F Q u ·ₗ x) :=
  ⟨_,_,works _ _ _ _ _⟩

theorem onCarrier (d : Good G) (p : Beta x (put G z)) :
    Beta (op G F Q u ·ₗ x) (put G (F ·ₗ z)) :=
  (works _ _ _ _ _).trans (boxCongr (.app .refl ((Beta.app p .refl).trans (fstBox _ _)))
    (d.trigger _ _ (.inl ⟨_,p⟩)))

theorem noEntry (d : Good G) (s : Hop G x y) (a : At G y) : At G x := by
  obtain ⟨_,_,p⟩ := s
  obtain ⟨_,q⟩ := a
  exact d.key (project (p.symm.trans q)).2

theorem keeps (d : Good G) (s : Hop G x y) : At G x ↔ At G y :=
  ⟨fun h => hopAt d.trigger (.inl h) s,noEntry d s⟩

theorem cancelOff (d : Good G) (a : ¬ At G x)
    (p : Beta (op G F Q u ·ₗ x) (op G H R v ·ₗ y)) :
    Beta x y ∧ Beta (Q ·ₗ box x u) (R ·ₗ box y v) :=
  d.off a (project ((works _ _ _ _ _).symm.trans (p.trans (works _ _ _ _ _)))).2

theorem agree (d : Good G) :
    Beta (op G F Q u ·ₗ x) (op G F R v ·ₗ x) ↔
      At G x ∨ Beta (Q ·ₗ box x u) (R ·ₗ box x v) := by
  constructor
  · intro p
    by_cases h : At G x
    · exact .inl h
    exact .inr (cancelOff d h p).2
  rintro (⟨_,h⟩|t)
  · exact (onCarrier d h).trans (onCarrier d h).symm
  exact (works _ _ _ _ _).trans ((boxCongr .refl (codeEq .refl .refl t)).trans
    (works _ _ _ _ _).symm)

theorem injIff (d : Good G) (F Q u : Closed) :
    FrontierResearch.Injective.OneToOne (op G F Q u) ↔ FrontierResearch.Injective.OneToOne F := by
  constructor
  · intro i x y h
    have e := i (put G x) (put G y)
      ((onCarrier d .refl).trans ((boxCongr h .refl).trans (onCarrier d .refl).symm))
    exact (project e).1
  intro i x y h
  by_cases a : At G x
  · have b := atEq ((keeps d (opHop _ _ _ _ _)).mp a) .refl h
    obtain ⟨_,l⟩ := a
    obtain ⟨_,r⟩ := noEntry d (opHop _ _ _ _ _) b
    have e := ((onCarrier d l).symm.trans (h.trans (onCarrier d r)))
    exact l.trans ((boxCongr (i _ _ (project e).1) .refl).trans r.symm)
  exact (cancelOff d a h).1

#print axioms agree
#print axioms injIff

structure Letter where
  act : Closed
  compare : Closed
  tag : Closed

def run (G : Closed) : List Letter → Closed → Closed
  | [], x => x
  | l :: ls, x => op G l.act l.compare l.tag ·ₗ run G ls x

def plain : List Letter → Closed → Closed
  | [], x => x
  | l :: ls, x => l.act ·ₗ plain ls x

theorem travel (G x : Closed) (r : List Letter) (p : r ≠ []) : Walk G x (run G r x) := by
  induction r with
  | nil => exact (p rfl).elim
  | cons l ls ih =>
    cases ls with
    | nil => exact .one (opHop _ _ _ _ _)
    | cons l ls => exact .last (ih (by simp)) (opHop _ _ _ _ _)

theorem carries (d : Good G) (r : List Letter) (h : Beta x (put G z)) :
    Beta (run G r x) (put G (plain r z)) := by
  induction r with
  | nil => exact h
  | cons _ _ ih => exact onCarrier d ih

theorem fixedWord (d : Good G) {r : List Letter} (p : r ≠ []) :
    Beta (run G r x) x ↔ ∃ z, Beta x (put G z) ∧ Beta (plain r z) z := by
  constructor
  · intro h
    obtain ⟨z,e⟩ := exactAt d.trigger (.inr ((travel G x r p).move .refl .refl h))
    exact ⟨z,e,(project ((carries d r e).symm.trans (h.trans e))).1⟩
  rintro ⟨z,e,h⟩
  exact (carries d r e).trans ((boxCongr h .refl).trans e.symm)

theorem noOutsideRepeat (d : Good G) (o : ¬ At G x) {r t : List Letter}
    (h : Beta (run G r x) (run G t x)) : r.length = t.length := by
  have leaves (l : List Letter) : ¬ At G (run G l x) := by
    induction l with
    | nil => exact o
    | cons _ _ ih => exact fun p => ih (noEntry d (opHop _ _ _ _ _) p)
  induction r generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons l ls =>
      exact (noOutsideCycle d.trigger o (travel G x (l::ls) (by simp)) h.symm).elim
  | cons l ls ih =>
    cases t with
    | nil => exact (noOutsideCycle d.trigger o (travel G x (l::ls) (by simp)) h).elim
    | cons m ms =>
      exact congrArg Nat.succ (ih (cancelOff d (leaves ls) h).1)

theorem plainZero {Z : Closed} (e : OpenLabels.Wait.Zero Z) : ¬ At G Z := by
  rintro ⟨_,p⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp p
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact e _ l

theorem testOnZeros {Z : Closed} (d : Good G) (e : OpenLabels.Wait.Zero Z) :
    Beta (op G F Q u ·ₗ Z) (op G F R v ·ₗ Z) ↔
      Beta (Q ·ₗ box Z u) (R ·ₗ box Z v) :=
  (agree d).trans (or_iff_right (plainZero e))

#print axioms fixedWord
#print axioms noOutsideRepeat
#print axioms testOnZeros

end FrontierResearch.P28Carrier

namespace FrontierResearch.P28Agreement
open T Factor BohmSeed Probes
open FrontierResearch.Injective (box boxCongr project fst snd fstBox sndBox subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {G H F D x y z u v w i j l : Closed}

structure Policy where
  use : Closed → Closed → Closed → Prop
  base : ∀ {x u v}, Beta u v → use x u v
  flip : ∀ {x u v}, use x u v → use x v u
  join : ∀ {x u v w}, use x u v → use x v w → use x u w
  same : ∀ {x y u v}, Beta x y → use x u v → use y u v

variable {E : Policy} {a b c : Stages.Data}

theorem transport (d : E.use x u v) (p : Beta x y) (q : Beta u i) (r : Beta v j) :
    E.use y i j :=
  E.same p (E.join (E.base q.symm) (E.join d (E.base r)))

def Link (E : Policy) (x y : Closed) :=
  Beta (fst x) (fst y) ∧ E.use (fst x) (snd x) (snd y)

theorem Link.beta (d : Beta x y) : Link E x y :=
  ⟨.app d .refl,E.base (.app d .refl)⟩

theorem Link.rev (h : Link E x y) : Link E y x := ⟨h.1.symm,E.same h.1 (E.flip h.2)⟩

theorem Link.join (h : Link E x y) (g : Link E y z) : Link E x z :=
  ⟨h.1.trans g.1,E.join h.2 (E.same h.1.symm g.2)⟩

theorem pairLink : Link E (box x u) (box y v) ↔ Beta x y ∧ E.use x u v := by
  constructor
  · intro p
    exact ⟨(fstBox _ _).symm.trans (p.1.trans (fstBox _ _)),
      transport p.2 (fstBox _ _) (sndBox _ _) (sndBox _ _)⟩
  rintro ⟨p,q⟩
  exact ⟨(fstBox _ _).trans (p.trans (fstBox _ _).symm),
    transport q (fstBox _ _).symm (sndBox _ _).symm (sndBox _ _).symm⟩

def Prints (E : Policy) (c : Stages.Data) :=
  (∀ i, Link E (Stages.entry c i) (Stages.twice c i)) ∧
  ∀ x u v, E.use x u v → ∃ i,
    Beta (Stages.entry c i) (box x u) ∧ Beta (Stages.twice c i) (box x v)

theorem compare (d : Prints E c) :
    Beta (Stages.classifier c ·ₗ box x u) (Stages.classifier c ·ₗ box x v) ↔ E.use x u v := by
  constructor
  · intro p
    have e := Links.least (D := Link E) Link.beta Link.rev Link.join d.1 p
    exact (pairLink.mp e).2
  intro p
  obtain ⟨i,l,r⟩ := d.2 _ _ _ p
  exact (Beta.app .refl l.symm).trans ((Links.realize c i).trans (.app .refl r))

def observer (Q u : Closed) := lam (ren some Q ·ₗ box (var none) (ren some u))
theorem observe (Q x u : Closed) :
    Beta (observer Q u ·ₗ x) (Q ·ₗ box x u) := by
  apply Beta.trans Beta.root
  simp only [sub,subBox,cancel]
  exact .refl

#print axioms compare
end FrontierResearch.P28Agreement

namespace FrontierResearch.P28Agreement
open T Factor BohmSeed Probes
open FrontierResearch.Injective (box boxCongr project fst snd fstBox sndBox subBox)
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {G H F D x y z u v w i j l : Closed}
variable {E : Policy} {a b c : Stages.Data}

def lifted (a c : Stages.Data) (F u : Closed) :=
  P28Carrier.op (P28Carrier.tied (Stages.classifier a)) F (Stages.classifier c) u
def rooted (b c : Stages.Data) (u : Closed) :=
  P28Loop.runOne (Stages.classifier b) (observer (Stages.classifier c) u)

theorem liftAt (da : P28Carrier.Dots a) (dc : Prints E c) (h : Zero x) :
    Beta (lifted a c F u ·ₗ x) (lifted a c F v ·ₗ x) ↔ E.use x u v :=
  (P28Carrier.testOnZeros (P28Carrier.fromPrinter da) h).trans (compare dc)

theorem rootAt (db : P28Loop.ListOK b) (dc : Prints E c) (h : Zero x) :
    Beta (rooted b c u ·ₗ (x ·ₗ y)) (rooted b c v ·ₗ (x ·ₗ y)) ↔ E.use (x ·ₗ y) u v := by
  refine (P28Loop.waits (P28Loop.printed db) h).trans ?_
  have p := observe (Stages.classifier c) (x ·ₗ y) u
  have q := observe (Stages.classifier c) (x ·ₗ y) v
  exact ⟨fun d => (compare dc).mp (p.symm.trans (d.trans q)),
    fun d => p.trans (((compare dc).mpr d).trans q.symm)⟩

theorem allTogether (da : P28Carrier.Dots a) (db : P28Loop.ListOK b) (dc : Prints E c)
    (F : Closed) : ∃ seq : Nat → Closed,
    (∀ i j, Beta (seq i) (seq j) → i = j) ∧
    (∀ i, P28Loop.Core (seq i) ∧ ∀ u, Fixed (rooted b c u) (seq i)) ∧
    (∀ x y u v : Closed, OpenLabels.Wait.Zero x →
      (Beta (rooted b c u ·ₗ (x ·ₗ y)) (rooted b c v ·ₗ (x ·ₗ y)) ↔ E.use (x ·ₗ y) u v) ∧
      (Beta (lifted a c F u ·ₗ (x ·ₗ y)) (lifted a c F v ·ₗ (x ·ₗ y)) ↔ E.use (x ·ₗ y) u v)) := by
  refine ⟨fun i => P28Loop.nest (Stages.classifier b ·ₗ P28Loop.start) (P28Loop.badge i),
    P28Loop.tags _,?_,?_⟩
  · intro i
    exact ⟨P28Loop.coreNest _ _,fun _ =>
      (P28Loop.inside (P28Loop.printed db) (P28Loop.coreNest _ _)).trans (P28Loop.paintFixed _ _)⟩
  · intro x y u v z
    exact ⟨rootAt db dc z,liftAt da dc (OpenLabels.Wait.slotZero z y)⟩

#print axioms allTogether
end FrontierResearch.P28Agreement

namespace FrontierResearch.P28Print
open T Data D E Interpret
open FrontierResearch.Injective (box boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false
variable {A : Type} {P : D → Prop} {L R U V : D → D} {a b d : D}

def out (u : Closed) := fn (c Interpret.read ⬝ (c u ⬝ E.v 0))

theorem valueAt {C : Closed} (e : Realizes C L) (x : D) :
    Beta (out C ·ₗ lit x) (term (L x)) :=
  (use1 _ _).trans ((Beta.app .refl (e x)).trans (readSound _))

def Row (q : Stages.Data) (n : Nat) (L R : D → D) (d : D) :=
  Beta (Stages.entry q n) (term (L d)) ∧ Beta (Stages.twice q n) (term (R d))

theorem print (bl : Build L) (br : Build R) :
    ∃ q : Stages.Data, (∀ i, ∃ d, Row q i L R d) ∧ (∀ d, ∃ i, Row q i L R d) := by
  let next := fun x => p z (EnumData.nextWord (r x))
  let flip := fun x => p (p z z) (r x)
  let choose := fun x =>
    pick (l x) (L (EnumData.decode (r x))) (R (EnumData.decode (r x)))
  have bs : Build next := .pair (.fixed _) (EnumData.nextBuild.after (.right .input))
  have bt : Build flip := .pair (.fixed _) (.right .input)
  have bd := EnumData.decodeBuild.after (Build.right .input)
  have bc : Build choose := .casesD (.left .input) (bl.after bd) (br.after bd)
  obtain ⟨S,hs⟩ := buildSound bs
  obtain ⟨T,ht⟩ := buildSound bt
  obtain ⟨Q,hq⟩ := buildSound bc
  let q : Stages.Data := ⟨out Q,S,T,lit (p z z)⟩
  have word (i : Nat) : Beta (Stages.index q i) (lit (p z (EnumData.word i))) := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact (Beta.app .refl ih).trans (hs _)
  have every (i : Nat) : Row q i L R (EnumData.decode (EnumData.word i)) :=
    ⟨(Beta.app .refl (word i)).trans (valueAt hq _),
      (Beta.app .refl ((Beta.app .refl (word i)).trans (ht _))).trans (valueAt hq _)⟩
  refine ⟨q,fun i => ⟨_,every i⟩,?_⟩
  intro d
  obtain ⟨i,w⟩ := EnumData.covers d
  exact ⟨i,w ▸ every i⟩

def Test (P : D → Prop) := ∃ f : D → D → D, Build (pack2 f) ∧ ∀ x, P x ↔ ∃ w, f x w = z
def Covers (q : Stages.Data) (P : D → Prop) (L R : D → D) :=
  (∀ i, Beta (Stages.entry q i) (Stages.twice q i) ∨ ∃ d, P d ∧ Row q i L R d) ∧
  ∀ d, P d → ∃ i, Row q i L R d

theorem printed (bl : Build L) (br : Build R) (h : Test P) :
    ∃ q, Covers q P L R := by
  obtain ⟨f,b,k⟩ := h
  let V := fun x => pick (pack2 f x) (R (l x)) (L (l x))
  obtain ⟨q,s,t⟩ := print (bl.after (Build.left .input))
    (show Build V from .casesD b (br.after (.left .input)) (bl.after (.left .input)))
  refine ⟨q,?_,?_⟩
  · intro i
    obtain ⟨d,a,u⟩ := s i
    dsimp only [V] at u
    cases e : pack2 f d with
    | z =>
      rw [e] at u
      exact .inr ⟨l d,(k _).mpr ⟨_,e⟩,a,u⟩
    | p j w =>
      rw [e] at u
      exact .inl (a.trans u.symm)
  intro d g
  obtain ⟨w,e⟩ := (k d).mp g
  obtain ⟨i,a,u⟩ := t (p d w)
  dsimp only [V,pack2,l,r] at u
  rw [e] at u
  exact ⟨i,a,u⟩

#print axioms printed

def raw (x : Closed) := encode (Factor.compile x)
theorem rawEq (x : Closed) : Beta (term (raw x)) x :=
  (encodeSound _).trans (Factor.compileSound _)

def pair : Closed := lam (lam (box (var (some none)) (var none)))
theorem pairEq (x y : Closed) : Beta (pair ·ₗ x ·ₗ y) (box x y) := by
  apply Beta.trans (Beta.app Beta.root .refl)
  apply Beta.trans Beta.root
  rw [subBox,subBox]
  change Beta (box (sub (plug y) (ren some x)) y) _
  rw [cancel]
  exact .refl

def two (x y : D) : D := p (p (raw pair) x) y
theorem twoEq (a b : D) : Beta (term (two a b)) (box (term a) (term b)) :=
  (Beta.app (Beta.app (rawEq _) .refl) .refl).trans (pairEq _ _)
theorem twoBuild (bl : Build L) (br : Build R) : Build (fun d => two (L d) (R d)) :=
  .pair (.pair (.fixed _) bl) br

theorem check {f : D → D → D} (h : Build (pack2 f)) (u : Build L)
    (spec : ∀ d, P d ↔ ∃ w, Beta (term (L d)) (term (f d w))) : Test P := by
  let c := Histories.comparison
  let g := fun d w => c.verify (p (p (syntaxOf (term (L d)))
    (syntaxOf (term (f d (l w))))) (r w))
  have b : Build (pack2 g) := c.build.after (.pair (.pair
    (codeBuild.after (u.after (.left .input)))
    (codeBuild.after (h.two (.left .input) (.left (.right .input))))) (.right (.right .input)))
  refine ⟨g,b,?_⟩
  intro d
  rw [spec d]
  constructor
  · rintro ⟨w,a⟩
    obtain ⟨s,t⟩ := (c.correct _ _).mp a
    exact ⟨p w s,t⟩
  rintro ⟨w,a⟩
  exact ⟨l w,(c.correct _ _).mpr ⟨r w,a⟩⟩

#print axioms check

open P28Carrier
variable {g x y t m w : D} {G X Y Z : Closed}

def pack (x u : D) := two (raw ident) (two x u)
def hop (g x a : D) := two (l a) (p g (pack x (r a)))
def path : D → D → D
  | z,e => r e
  | p a b,e => hop (l e) (path b e) a

theorem packBuild (u : Build L) (v : Build R) : Build (fun d => pack (L d) (R d)) :=
  twoBuild (.fixed _) (twoBuild u v)

theorem hopBuild (u : Build U) (v : Build L) (w : Build R) :
    Build (fun d => hop (U d) (L d) (R d)) :=
  twoBuild (.left w) (.pair u (packBuild v (.right w)))

theorem pathBuild : Build (pack2 path) :=
  .tree path (fun _ => z) r (fun d => hop (l (r (l d))) (r (r d)) (l (l (l d))))
    (Build.right .input) (.fixed _) (.right .input)
    (hopBuild (.left (.right (.left .input))) (.right (.right .input))
      (.left (.left (.left .input)))) (by intros; rfl)

theorem packEq (x u : D) : Beta (term (pack x u)) (packet (term x) (term u)) :=
  (twoEq _ _).trans (boxCongr (rawEq ident) (twoEq _ _))

theorem hopEq (g x a : D) :
    Beta (term (hop g x a)) (box (term (l a)) (P28Carrier.code (term g) (term x) (term (r a)))) :=
  (twoEq _ _).trans (boxCongr .refl (.app .refl (packEq _ _)))

theorem pathSound (g x a b : D) :
    Walk (term g) (term x) (term (path (p a b) (p g x))) := by
  induction b generalizing a with
  | z => exact .one ⟨_,_,hopEq g x a⟩
  | p i j _ ih => exact .last (ih i) ⟨_,_,hopEq g _ a⟩

theorem hopComplete (h : Hop G X Y) (u : Beta (term g) G) (v : Beta (term x) X) :
    ∃ a, Beta (term (hop g x a)) Y := by
  obtain ⟨w,t,e⟩ := h
  exact ⟨p (raw w) (raw t),(hopEq _ _ _).trans
    ((boxCongr (rawEq _) (codeEq u v (rawEq _))).trans e.symm)⟩

theorem pathComplete (h : Walk G X Y) (u : Beta (term g) G) (v : Beta (term x) X) :
    ∃ a b, Beta (term (path (p a b) (p g x))) Y := by
  induction h with
  | one j =>
    obtain ⟨a,e⟩ := hopComplete j u v
    exact ⟨a,z,e⟩
  | last _ j ih =>
    obtain ⟨a,b,e⟩ := ih
    obtain ⟨c,q⟩ := hopComplete j u e
    exact ⟨c,p a b,q⟩

#print axioms pathSound
#print axioms pathComplete

def cand (d w : D) : D := pick (l w)
  (two (r w) (p (l d) (raw blank))) (path (p (l (l w)) (r w)) (p (l d) (l (r d))))
def marked (d : D) := Accept (term (l d)) (term (l (r d)))

theorem candBuild : Build (pack2 cand) :=
  .casesD (.left (.right .input))
    (twoBuild (.right (.right .input)) (.pair (.left (.left .input)) (.fixed _)))
    (pathBuild.two (.pair (.left (.left (.right .input))) (.right (.right .input)))
      (.pair (.left (.left .input)) (.left (.right (.left .input)))))

theorem atTerm (g y : D) :
    Beta (term (two y (p g (raw blank)))) (put (term g) (term y)) :=
  (twoEq _ _).trans (boxCongr .refl (.app .refl (rawEq _)))

theorem markTest : Test marked := by
  apply check (L := fun d => l (r d)) candBuild (.left (.right .input))
  intro d
  constructor
  · rintro (⟨y,e⟩|h)
    · exact ⟨p z (raw y),e.trans ((atTerm (l d) (raw y)).trans
        (boxCongr (rawEq _) .refl)).symm⟩
    obtain ⟨a,b,t⟩ := pathComplete h (g := l d) (x := l (r d)) .refl .refl
    exact ⟨p (p a z) b,t.symm⟩
  rintro ⟨w,e⟩
  unfold cand at e
  cases b : l w with
  | z =>
    rw [b] at e
    exact .inl ⟨_,e.trans (atTerm _ _)⟩
  | p a t =>
    rw [b] at e
    exact .inr ((pathSound (l d) (l (r d)) a (r w)).move .refl .refl e.symm)

def boxTag (d : D) := two (l d) (pack (l (r d)) (r (r d)))
def boxBlank (d : D) := two (l d) (raw blank)

theorem tagEq (d : D) : Beta (term (boxTag d))
    (box (term (l d)) (packet (term (l (r d))) (term (r (r d))))) :=
  (twoEq _ _).trans (boxCongr .refl (packEq _ _))
theorem blankEq (d : D) : Beta (term (boxBlank d)) (box (term (l d)) blank) :=
  (twoEq _ _).trans (boxCongr .refl (rawEq _))

theorem dots : ∃ c, Dots c := by
  have v : Build boxTag := twoBuild (.left .input)
    (packBuild (.left (.right .input)) (.right (.right .input)))
  have u : Build boxBlank := twoBuild (.left .input) (.fixed _)
  obtain ⟨c,s,t⟩ := P28Print.printed v u markTest
  refine ⟨c,?_,?_⟩
  · intro i
    rcases s i with b|⟨d,h,q,r⟩
    · exact .inl b
    exact .inr ⟨_,.inr ⟨_,_,h,q.trans (tagEq d)⟩,.inl (r.trans (blankEq d))⟩
  intro G x u h
  let d := p (raw G) (p (raw x) (raw u))
  obtain ⟨i,a,b⟩ := t d (acceptMove h (rawEq G).symm (rawEq x).symm)
  exact ⟨i,(a.trans (tagEq d)).trans (boxCongr (rawEq G)
    (boxCongr .refl (boxCongr (rawEq x) (rawEq u)))),
    (b.trans (blankEq d)).trans (boxCongr (rawEq G) .refl)⟩

theorem good : ∃ G, Good G := by
  obtain ⟨_,h⟩ := dots
  exact ⟨_,fromPrinter h⟩

#print axioms markTest
#print axioms dots
#print axioms good

open P28Loop (Core loop wheel start ListOK)

def inCore (d : D) := Core (term (l d))
theorem coreTest : Test inCore := by
  let f := fun (_ w : D) => p (raw wheel) w
  have b : Build (pack2 f) := .pair (.fixed _) (.right .input)
  apply check (L := l) b (.left .input)
  intro d
  constructor
  · rintro ⟨x,e⟩
    exact ⟨raw x,e.trans (Beta.app (rawEq wheel) (rawEq x)).symm⟩
  rintro ⟨w,e⟩
  exact ⟨term w,e.trans (.app (rawEq _) .refl)⟩

theorem ok : ∃ c, ListOK c := by
  have v : Build (fun d => two (l d) (r d)) := twoBuild (.left .input) (.right .input)
  obtain ⟨c,s,t⟩ := P28Print.printed v (.fixed (raw start)) coreTest
  refine ⟨c,?_,?_⟩
  · intro i
    rcases s i with b|⟨d,h,q,r⟩
    · exact .inl b
    exact .inr ⟨⟨_,_,h,q.trans (twoEq _ _)⟩,
      ⟨loop ident,ident,⟨_,.refl⟩,r.trans (rawEq _)⟩⟩
  intro x u h
  obtain ⟨i,a,b⟩ := t (p (raw x) (raw u)) (h.move (rawEq x).symm)
  exact ⟨i,(a.trans (twoEq _ _)).trans (boxCongr (rawEq _) (rawEq _)),b.trans (rawEq _)⟩

#print axioms ok

open P28Agreement (Policy Prints transport Link pairLink rooted lifted allTogether)
variable {E : Policy}
def agreed (E : Policy) (d : D) :=
  E.use (term (l d)) (term (l (r d))) (term (r (r d)))

theorem policy (u : Test (agreed E)) : ∃ c, Prints E c := by
  have bl : Build (fun d => two (l d) (l (r d))) :=
    twoBuild (.left .input) (.left (.right .input))
  have br : Build (fun d => two (l d) (r (r d))) :=
    twoBuild (.left .input) (.right (.right .input))
  obtain ⟨c,s,t⟩ := P28Print.printed bl br u
  refine ⟨c,?_,?_⟩
  · intro i
    rcases s i with b|⟨d,h,q,r⟩
    · exact Link.beta b
    have e : Link E (box (term (l d)) (term (l (Data.r d))))
        (box (term (l d)) (term (Data.r (Data.r d)))) := pairLink.mpr ⟨.refl,h⟩
    exact (Link.beta (q.trans (twoEq _ _))).join (e.join (Link.beta (r.trans (twoEq _ _)).symm))
  intro x u v h
  obtain ⟨i,a,b⟩ := t (p (raw x) (p (raw u) (raw v)))
    (transport h (rawEq x).symm (rawEq u).symm (rawEq v).symm)
  exact ⟨i,(a.trans (twoEq _ _)).trans (boxCongr (rawEq _) (rawEq _)),
    (b.trans (twoEq _ _)).trans (boxCongr (rawEq _) (rawEq _))⟩

theorem compiled : ∃ a b, Dots a ∧ ListOK b ∧
    ∀ E, Test (agreed E) → ∃ c, Prints E c :=
  let ⟨a,da⟩ := dots
  let ⟨b,db⟩ := ok
  ⟨a,b,da,db,fun _ => policy⟩

#print axioms policy
#print axioms compiled

variable {S : Closed → Prop} {U' V' : D → Prop}

theorem union (a : Test U') (b : Test V') : Test (fun d => U' d ∨ V' d) := by
  obtain ⟨f,s,t⟩ := a
  obtain ⟨g,u,v⟩ := b
  refine ⟨fun d w => pick (f d w) z (g d w), .casesD s (.fixed _) u,?_⟩
  intro d
  dsimp only
  rw [t,v]
  constructor
  · rintro (⟨w,e⟩|⟨w,e⟩)
    · exact ⟨w,by rw [e]; rfl⟩
    exact ⟨w,by rw [e]; cases f d w <;> rfl⟩
  rintro ⟨w,e⟩
  cases a : f d w with
  | z => exact .inl ⟨w,a⟩
  | p _ _ => rw [a] at e; exact .inr ⟨w,e⟩

def Sat (S : Closed → Prop) := ∀ {x y}, Beta x y → S x → S y

def binary (S : Closed → Prop) (s : Sat S) : Policy where
  use x u v := Beta u v ∨ S x
  base e := .inl e
  flip e := e.imp Beta.symm id
  join := by
    rintro _ _ _ _ (b|b) (c|c)
    · exact .inl (b.trans c)
    · exact .inr c
    · exact .inr b
    · exact .inr b
  same e h := h.imp id (s e)

theorem binaryTest (s : Sat S) (t : Histories.Search S) :
    Test (agreed (binary S s)) := by
  have p : Test (fun d => Beta (term (l (r d))) (term (r (r d)))) := by
    let f := fun (d _ : D) => r (r d)
    have b : Build (pack2 f) := .right (.right (.left .input))
    apply check (L := fun d => l (r d)) b (.left (.right .input))
    exact fun _ => ⟨fun e => ⟨z,e⟩,fun ⟨_,e⟩ => e⟩
  obtain ⟨f,u,v⟩ := t
  have q : Test (fun d => S (term (l d))) :=
    ⟨fun d w => f (syntaxOf (term (l d))) w,
      u.two (codeBuild.after (.left (.left .input))) (.right .input),fun _ => v _⟩
  exact union p q

open OpenLabels.Wait (Zero)
open P28Loop (runOne)
theorem realize : ∃ a b, Dots a ∧ ListOK b ∧
    ∀ E, Test (agreed E) → ∃ c, Prints E c ∧
      (∀ F u v x : Closed, Beta (lifted a c F u ·ₗ x) (lifted a c F v ·ₗ x) ↔
        At (tied (Stages.classifier a)) x ∨ E.use x u v) ∧
      (∀ u v x : Closed, Beta (rooted b c u ·ₗ x) (rooted b c v ·ₗ x) ↔
        Core x ∨ E.use x u v) := by
  obtain ⟨a,b,da,db,p⟩ := compiled
  refine ⟨a,b,da,db,?_⟩
  intro E test
  obtain ⟨c,dc⟩ := p E test
  refine ⟨c,dc,?_,?_⟩
  · intro F u v x
    exact (agree (fromPrinter da)).trans (or_congr_right (P28Agreement.compare dc))
  intro u v x
  refine (P28Loop.agreement (P28Loop.printed db)).trans (or_congr_right ?_)
  have s := P28Agreement.observe (Stages.classifier c) x u
  have t := P28Agreement.observe (Stages.classifier c) x v
  exact ⟨fun d => (P28Agreement.compare dc).mp (s.symm.trans (d.trans t)),
    fun d => s.trans (((P28Agreement.compare dc).mpr d).trans t.symm)⟩

theorem prescribe : ∃ a b, Dots a ∧ ListOK b ∧
    ∀ S, Sat S → Histories.Search S → ∃ c, ∀ u v : Closed, ¬ Beta u v →
      (∀ F x : Closed, Zero x →
        (Beta (lifted a c F u ·ₗ x) (lifted a c F v ·ₗ x) ↔ S x)) ∧
      (∀ x y : Closed, Zero x →
        (Beta (rooted b c u ·ₗ (x ·ₗ y)) (rooted b c v ·ₗ (x ·ₗ y)) ↔ S (x ·ₗ y))) := by
  obtain ⟨a,b,da,db,p⟩ := compiled
  refine ⟨a,b,da,db,?_⟩
  intro S s t
  obtain ⟨c,dc⟩ := p _ (binaryTest s t)
  exact ⟨c,fun _ _ h => ⟨fun _ _ z => (P28Agreement.liftAt da dc z).trans (or_iff_right h),
    fun _ _ z => (P28Agreement.rootAt db dc z).trans (or_iff_right h)⟩⟩

#print axioms binaryTest
#print axioms realize
#print axioms prescribe

end FrontierResearch.P28Print
```
