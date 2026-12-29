# Identity and head tests · Lean input

28 December 2026 · [Reproduction](names-replay.md)

[Statement](names.md). Operator equality is β. All open names in the tests are free. The computability deductions are ordinary arguments.

SHA-256 `ec5f74b39eaf3a8d32980ab273e3b52e015a3372929287010bf5ea601fcd487f`

```lean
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
```
