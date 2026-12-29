# A single bare image and displayed anchors · Lean input

28 December 2026 · [Reproduction](bare-replay.md)

[Statement](bare.md). Includes the earlier identity tests with their actual imports. No use of η. The precompleteness deductions are ordinary arguments.

SHA-256 `2261c6c02482dbc2d9243e4e3a63aaa0f8924b72b22345b82b2186079ad01f59`

```lean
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
```
