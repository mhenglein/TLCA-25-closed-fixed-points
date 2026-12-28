# One address for all the readings · Lean input

28 December 2026 · [Reproduction](bare-replay.md)

[Statement](patterns.md). The first part replays [Spine7](Spine7.md). The second proves the address theorem on the actual untyped syntax. It does not formalize numerical self-reference.

SHA-256 `7bebcf66af96ef098759e84dddec6022c9095fd53eac10c1ed39f11b4c7ee9e1`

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

namespace FrontierResearch.P28Paint
open T Bohm Factor BohmSeed
open OpenLabels.Fill (Fills lift binder renClosed contract)
open WeakHead (Head Path)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C : Type} {s : A → Option Closed} {m n o v w : T A} {p q : List Bool}

/-- An address ending at an application. False also descends under a binder. -/
def Site : {A : Type} → T A → List Bool → Prop
 | _, app _ _, [] => True
 | _, app l _, false :: p => Site l p
 | _, app _ r, true :: p => Site r p
 | _, lam l, false :: p => Site l p
 | _, _, _ => False

/-- At a site of the filled term, hitting a variable before or at the end of
the address means the site is under an input mark. -/
def Painted : {A : Type} → T A → List Bool → Prop
 | _, var _, _ => True
 | _, app l _, false :: p => Painted l p
 | _, app _ r, true :: p => Painted r p
 | _, lam l, false :: p => Painted l p
 | _, _, _ => False

def Used : {A : Type} → A → T A → Prop
 | _, i, var j => i = j
 | _, i, app l r => Used i l ∨ Used i r
 | _, i, lam l => Used (some i) l

theorem usedRen {b : B} {r : A → B} (h : Used b (ren r n)) : ∃ a, r a = b := by
  induction n generalizing B with
  | var => exact ⟨_,Eq.symm h⟩
  | app _ _ ih jh =>
    rcases (show _ ∨ _ from h) with u|u
    · exact ih u
    exact jh u
  | lam _ ih =>
    obtain ⟨i,d⟩ := ih (b := some b) (r := Option.map r) h
    cases i with
    | none => cases d
    | some i => exact ⟨i,Option.some.inj d⟩

theorem unused {x : A} {Y : Closed} (d : Used x (closedIn Y)) : False := by
  obtain ⟨j,_⟩ := usedRen d
  cases j

theorem siteRen (r : A → B) : Site (ren r n) p ↔ Site n p := by
  induction n generalizing B p with
  | var => cases p <;> simp [ren, Site]
  | app _ _ ih jh =>
    cases p with
    | nil => exact Iff.rfl
    | cons h t => cases h <;> first | exact ih _ | exact jh _
  | lam _ ih =>
    cases p with
    | nil => exact Iff.rfl
    | cons h t =>
      cases h
      · exact ih _
      exact Iff.rfl

theorem paintRen (r : A → B) : Painted (ren r n) p ↔ Painted n p := by
  induction n generalizing B p with
  | var => exact Iff.rfl
  | app _ _ ih jh =>
    cases p with
    | nil => exact Iff.rfl
    | cons h t => cases h <;> first | exact ih _ | exact jh _
  | lam _ ih =>
    cases p with
    | nil => exact Iff.rfl
    | cons h t =>
      cases h
      · exact ih _
      exact Iff.rfl

def Keeps (s : A → Option Closed) (τ : A → T B) :=
  ∀ a X, s a = some X → ∃ j, τ a = var j

theorem Keeps.upward {τ : A → T B} (h : Keeps s τ) : Keeps (lift s) (up τ) := by
  rintro (_|a) X e
  · cases e
  obtain ⟨j,d⟩ := h a X e
  exact ⟨some j,by rw [up,d]; rfl⟩

/-- An application under substitution has one uniform origin. -/
def Origin (σ : A → T B) (n : T A) (p : List Bool) :=
  (∃ q, Site n q ∧ ∀ {s : A → Option Closed} {m}, Fills s m n → ∀ τ : A → T B, Keeps s τ →
    (Painted (sub τ m) p ↔ Painted m q)) ∨
  (∃ i, Used i n ∧ ∃ q, Site (σ i) q ∧ ∀ {s : A → Option Closed} {m},
    Fills s m n → ∀ τ : A → T B, Keeps s τ →
      (Painted (sub τ m) p ↔ Painted (τ i) q))

theorem filledApp (h : Fills s m (v ·ₗ w)) :
    (∃ i X Y, m = var i ∧ s i = some X ∧ v ·ₗ w = closedIn Y) ∨
    (∃ x y, m = x ·ₗ y ∧ Fills s x v ∧ Fills s y w) := by
  generalize e : v ·ₗ w = t at h
  cases h with
  | atZero d _ _ => exact .inl ⟨_,_,_,rfl,d,rfl⟩
  | ap d k => cases e; exact .inr ⟨_,_,rfl,d,k⟩
  | _ => cases e

theorem filledVar {i : A} (h : Fills s m (var i)) : m = var i := by
  generalize e : var i = t at h
  cases h with
  | v => cases e; rfl
  | atZero =>
    have u : Used i (var i) := rfl
    rw [e] at u
    exact (unused u).elim
  | _ => cases e

theorem origin (σ : A → T B) (h : Site (sub σ n) p) : Origin σ n p := by
  induction n generalizing p B with
  | var i =>
    refine .inr ⟨i,rfl,p,h,?_⟩
    intro s m d τ _
    cases filledVar d
    rfl
  | app v w ih jh =>
    cases p with
    | nil =>
      refine .inl ⟨[],trivial,?_⟩
      intro s m d τ keep
      rcases filledApp d with ⟨i,X,_,rfl,b,_⟩|⟨_,_,rfl,_,_⟩
      · obtain ⟨_,e⟩ := keep _ _ b
        rw [sub,e]
        exact iff_of_true trivial trivial
      rfl
    | cons b p =>
      cases b
      · rcases ih σ (p := p) h with ⟨q,g,t⟩|⟨i,u,q,g,t⟩
        · refine .inl ⟨false::q,g,?_⟩
          intro s m d τ keep
          rcases filledApp d with ⟨i,X,_,rfl,b,_⟩|⟨_,_,rfl,l,_⟩
          · obtain ⟨_,e⟩ := keep _ _ b
            rw [sub,e]
            exact iff_of_true trivial trivial
          exact t l _ keep
        have a : Used i (v ·ₗ w) := Or.inl u
        refine .inr ⟨i,a,q,g,?_⟩
        intro s m d τ keep
        rcases filledApp d with ⟨_,_,_,_,_,e⟩|⟨_,_,rfl,l,_⟩
        · rw [e] at a
          exact (unused a).elim
        exact t l _ keep
      rcases jh σ (p := p) h with ⟨q,g,t⟩|⟨i,u,q,g,t⟩
      · refine .inl ⟨true::q,g,?_⟩
        intro s m d τ keep
        rcases filledApp d with ⟨i,X,_,rfl,b,_⟩|⟨_,_,rfl,_,l⟩
        · obtain ⟨_,e⟩ := keep _ _ b
          rw [sub,e]
          exact iff_of_true trivial trivial
        exact t l _ keep
      have a : Used i (v ·ₗ w) := Or.inr u
      refine .inr ⟨i,a,q,g,?_⟩
      intro s m d τ keep
      rcases filledApp d with ⟨_,_,_,_,_,e⟩|⟨_,_,rfl,_,l⟩
      · rw [e] at a
        exact (unused a).elim
      exact t l _ keep
  | lam v ih =>
    cases p with
    | nil => cases h
    | cons b p =>
      cases b with
      | true => cases h
      | false =>
        rcases ih (up σ) (p := p) h with ⟨q,g,t⟩|⟨i,u,q,g,t⟩
        · refine .inl ⟨false::q,g,?_⟩
          intro s m d τ keep
          obtain ⟨_,rfl,l⟩ := binder d
          exact t l _ keep.upward
        cases i with
        | none =>
          change Site (var none) q at g
          cases q <;> cases g
        | some i =>
          rw [up] at g
          refine .inr ⟨i,u,q,(siteRen _).mp g,?_⟩
          intro s m d τ keep
          obtain ⟨_,rfl,l⟩ := binder d
          exact (t l _ keep.upward).trans (paintRen _)

#print axioms origin

inductive Stalled : T A → Prop where
  | var (i : A) : Stalled (var i)
  | left {l r : T A} : Stalled l → Stalled (l ·ₗ r)

def Progress (m n : T A) := Head m n ∨ (m = n ∧ Stalled m)

theorem stuck (k : Stalled m) (h : Head m n) : False := by
  induction k generalizing n with
  | var => cases h
  | left z ih =>
    cases h with
    | root => cases z
    | left h => exact ih h

theorem Progress.left (h : Progress m n) (r : T A) : Progress (m ·ₗ r) (n ·ₗ r) := by
  rcases h with d|⟨rfl,z⟩
  · exact .inl (.left d)
  exact .inr ⟨rfl,.left z⟩

theorem stays {i : A} (f : Fills s (var i) m) (d : Head m n) : Fills s (var i) n := by
  obtain ⟨_,u,f⟩ := OpenLabels.Fill.pullStep f d.par
  cases u
  exact f

def Back (m n : T A) (p q : List Bool) :=
  ∀ {s : A → Option Closed} {w}, Fills s w m →
    ∃ t, Progress w t ∧ Fills s t n ∧ (Painted t p ↔ Painted w q)

theorem atPlug (x : T A) : Keeps (lift s) (plug x) := by
  rintro (_|i) X a
  · cases a
  exact ⟨_,rfl⟩

theorem follows (d : Head m n) (f : Fills s w m) :
    ∃ t, Progress w t ∧ Fills s t n := by
  induction d generalizing w with
  | root =>
    rcases filledApp f with ⟨_,_,_,rfl,_,_⟩|⟨_,y,rfl,l,r⟩
    · exact ⟨_,.inr ⟨rfl,.var _⟩,stays f .root⟩
    obtain ⟨_,rfl,k⟩ := binder l
    exact ⟨_,.inl .root,contract k r⟩
  | left d ih =>
    rcases filledApp f with ⟨_,_,_,rfl,_,_⟩|⟨_,y,rfl,g,a⟩
    · exact ⟨_,.inr ⟨rfl,.var _⟩,stays f (.left d)⟩
    obtain ⟨_,l,t⟩ := ih g
    exact ⟨_,l.left y,.ap t a⟩

theorem fromStep (d : Head m n) (u : Site n p) :
    ∃ q, Site m q ∧ Back m n p q := by
  induction d generalizing p with
  | @root b x =>
    rcases origin (plug x) (n := b) u with ⟨q,g,t⟩|⟨i,_,q,g,t⟩
    · refine ⟨false::false::q,g,?_⟩
      intro s w f
      rcases filledApp f with ⟨_,_,_,rfl,_,_⟩|⟨_,y,rfl,l,r⟩
      · exact ⟨_,.inr ⟨rfl,.var _⟩,stays f .root,iff_of_true trivial trivial⟩
      obtain ⟨_,rfl,k⟩ := binder l
      exact ⟨_,.inl .root,contract k r,t k _ (atPlug y)⟩
    cases i with
    | some => cases q <;> cases g
    | none =>
      refine ⟨true::q,g,?_⟩
      intro s w f
      rcases filledApp f with ⟨_,_,_,rfl,_,_⟩|⟨_,y,rfl,l,r⟩
      · exact ⟨_,.inr ⟨rfl,.var _⟩,stays f .root,iff_of_true trivial trivial⟩
      obtain ⟨_,rfl,k⟩ := binder l
      exact ⟨_,.inl .root,contract k r,t k _ (atPlug y)⟩
  | @left l r x d ih =>
    cases p with
    | nil =>
      refine ⟨[],trivial,?_⟩
      intro s w f
      rcases filledApp f with ⟨_,_,_,rfl,_,_⟩|⟨_,y,rfl,g,a⟩
      · exact ⟨_,.inr ⟨rfl,.var _⟩,stays f (.left d),iff_of_true trivial trivial⟩
      obtain ⟨_,l,t⟩ := follows d g
      exact ⟨_,l.left y,.ap t a,Iff.rfl⟩
    | cons h p =>
      cases h with
      | false =>
        obtain ⟨q,e,k⟩ := ih (p := p) u
        refine ⟨false::q,e,?_⟩
        intro s w f
        rcases filledApp f with ⟨_,_,_,rfl,_,_⟩|⟨_,y,rfl,g,a⟩
        · exact ⟨_,.inr ⟨rfl,.var _⟩,stays f (.left d),iff_of_true trivial trivial⟩
        obtain ⟨_,l,t,j⟩ := k g
        exact ⟨_,l.left y,.ap t a,j⟩
      | true =>
        refine ⟨true::p,u,?_⟩
        intro s w f
        rcases filledApp f with ⟨_,_,_,rfl,_,_⟩|⟨_,y,rfl,g,a⟩
        · exact ⟨_,.inr ⟨rfl,.var _⟩,stays f (.left d),iff_of_true trivial trivial⟩
        obtain ⟨_,l,t⟩ := follows d g
        exact ⟨_,l.left y,.ap t a,Iff.rfl⟩

#print axioms fromStep

variable {X : Closed} {z l y : T Unit} {k : Nat}
abbrev hole : T Unit := var ()
def marking (X : Closed) : Unit → Option Closed := fun _ => some X

inductive Reaches : Nat → T Unit → Prop where
 | now {k : Nat} : Reaches k hole
 | later {k : Nat} {u v : T Unit} : Head u v → Reaches k v → Reaches (k+1) u

theorem lengthOf (r : Red z hole) : ∃ k, Reaches k z := by
  obtain ⟨_,h,q⟩ := WeakHead.factor r
  cases q
  clear r
  have p : Path z hole := h
  generalize e : hole = y at p
  clear h
  induction p with
  | refl => cases e; exact ⟨0,.now⟩
  | step d _ ih =>
    obtain ⟨k,s⟩ := ih e
    exact ⟨k+1,.later d s⟩

theorem Reaches.raise (h : Reaches k z) {j : Nat} (b : k ≤ j) :
    Reaches j z := by
  induction h generalizing j with
  | now => exact .now
  | later d _ ih =>
    cases j with
    | zero => omega
    | succ k => exact .later d (ih (by omega))

theorem Progress.forward (h : Progress z l) : Red z l := by
  rcases h with d|⟨rfl,_⟩
  · exact .step d.par .refl
  exact .refl

theorem Progress.same (h : Progress z l) (d : Progress z y) : l = y := by
  rcases h with g|⟨rfl,a⟩ <;> rcases d with d|⟨rfl,b⟩
  · exact g.det d
  · exact (stuck b g).elim
  · exact (stuck a d).elim
  rfl

theorem Progress.peel (h : Progress z l) (d : Reaches (k+1) z) : Reaches k l := by
  cases d with
  | now =>
    rcases h with h|⟨rfl,_⟩
    · cases h
    exact .now
  | later j t =>
    rw [h.same (.inl j)]
    exact t

theorem agrees (h : Red z l) : Red l hole ↔ Red z hole := by
  refine ⟨fun d => h.trans d,fun d => ?_⟩
  obtain ⟨_,g,f⟩ := h.confluent d
  have b : Rigid hole := rigidSpine () 0
  rwa [b.eq f] at g

theorem lifted (f : Fills s m n) (h : Head m o) : ∃ t, Head n t ∧ Fills s o t := by
  induction h generalizing n with
  | root =>
    cases f with
    | ap l r =>
      cases l with | abs k => exact ⟨_,.root,contract k r⟩
  | left _ ih =>
    cases f with
    | ap l r =>
      obtain ⟨_,d,t⟩ := ih l
      exact ⟨_,.left d,.ap t r⟩

theorem rootSite (h : Fills (marking X) hole z) : Site z [] := by
  cases h with
  | v t => cases t
  | @atZero _ _ _ _ Y _ d r =>
    cases Y with
    | var i => cases i
    | lam => exact (d _ r).elim
    | app => trivial

theorem cutAt (k : Nat) (nz : ∃ m, Fills (marking X) m z ∧ Red m hole) :
    ∃ p, Site z p ∧ ∀ {m}, Fills (marking X) m z →
      (Red m hole → Reaches k m) → (Painted m p ↔ Red m hole) := by
  induction k generalizing z with
  | zero =>
    obtain ⟨m,f,d⟩ := nz
    -- At an empty budget the given positive witness might not be at the root yet.
    have hist : Site z [] := by
      cases z with
      | app => trivial
      | var =>
        cases filledVar f
        exact rootSite f
      | lam =>
        obtain ⟨_,rfl,_⟩ := binder f
        obtain ⟨_,e,_⟩ := Shorten.binder d
        cases e
    refine ⟨[],hist,?_⟩
    intro m _ a
    constructor
    · intro h
      cases m with
      | var => exact .refl
      | _ => cases h
    · intro h
      cases a h
      trivial
  | succ k ih =>
    by_cases test : ∃ m, Fills (marking X) m z ∧ Red m hole ∧ m ≠ hole
    · obtain ⟨m,f,d,g⟩ := test
      obtain ⟨_,e⟩ := lengthOf d
      cases e with
      | now => exact (g rfl).elim
      | later b _ =>
        obtain ⟨v,j,t⟩ := lifted f b
        have u := (agrees (Red.step b.par .refl)).mpr d
        obtain ⟨p,h,w⟩ := ih ⟨_,t,u⟩
        obtain ⟨q,a,r⟩ := fromStep j h
        refine ⟨q,a,?_⟩
        intro m f y
        obtain ⟨_,i,l,mv⟩ := r f
        have same := agrees i.forward
        exact mv.symm.trans ((w l (fun s => i.peel (y (same.mp s)))).trans same)
    obtain ⟨m,f,d⟩ := nz
    have root {m} (f : Fills (marking X) m z) (d : Red m hole) : m = hole :=
      Classical.byContradiction (fun g => test ⟨m,f,d,g⟩)
    cases root f d
    refine ⟨[],rootSite f,?_⟩
    intro m f _
    constructor
    · intro h
      cases m with
      | var => exact .refl
      | _ => cases h
    · intro h
      cases root f h
      trivial

#print axioms cutAt

theorem budget {r : Nat} (xs : Fin r → T Unit) :
    ∃ k, ∀ i, Red (xs i) hole → Reaches k (xs i) := by
  induction r with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ r ih =>
    obtain ⟨k,w⟩ := ih (fun i => xs i.succ)
    by_cases h : Red (xs 0) hole
    · obtain ⟨j,u⟩ := lengthOf h
      refine ⟨k+j,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => u.raise (by omega)
      | succ i => exact fun p => (w i p).raise (by omega)
    refine ⟨k,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact fun d => (h d).elim
    | succ i => exact w i

theorem finite {r : Nat} (xs : Fin r → T Unit) (u : Site z [])
    (h : ∀ i, Fills (marking X) (xs i) z) :
    ∃ p, Site z p ∧ ∀ i, Painted (xs i) p ↔ Red (xs i) hole := by
  by_cases k : ∃ i, Red (xs i) hole
  · obtain ⟨i,d⟩ := k
    obtain ⟨j,b⟩ := budget xs
    obtain ⟨_,s,f⟩ := cutAt j ⟨_,h i,d⟩
    exact ⟨_,s,fun v => f (h v) (b v)⟩
  refine ⟨[],u,?_⟩
  intro i
  constructor
  · intro h
    generalize xs i = t at *
    cases t with
    | var => exact .refl
    | _ => cases h
  · exact fun d => (k ⟨i,d⟩).elim

#print axioms finite

open P28Names (behavior)
open P28Bare (idRead)

theorem decideAt {H : Closed} (f : Red (behavior H) l) :
    Red l hole ↔ Beta H ident := by
  constructor
  · intro d
    exact idRead (f.trans d)
  intro h
  have b : Beta (behavior H) hole :=
    (Beta.app (weaken h (Empty.elim : Empty → Unit)) .refl).trans .root
  obtain ⟨_,u,v⟩ := churchRosser.mp b
  have k : Rigid hole := rigidSpine () 0
  rw [k.eq v] at u
  exact (agrees f).mpr u

theorem simultaneous {r : Nat} {a Z : Closed} {H : Fin r → Closed} {m : Fin r → T Unit}
    (j : OpenLabels.Wait.Zero Z) (d : ∀ i, Red (behavior (H i)) (m i))
    (h : ∀ i, Fills (marking a) (m i) (closedIn Z)) :
    ∃ p, Site (closedIn Z : T Unit) p ∧ ∀ i, Painted (m i) p ↔ Beta (H i) ident := by
  have u : Site (closedIn Z : T Unit) [] := by
    cases Z with
    | var i => cases i
    | lam => exact (j _ .refl).elim
    | app => trivial
  obtain ⟨p,g,t⟩ := finite _ u h
  exact ⟨p,g,fun i => (t i).trans (decideAt (d i))⟩

#print axioms simultaneous

end FrontierResearch.P28Paint
```
