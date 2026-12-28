# A closed selector and the delayed family · Lean input

28 December 2026 · [Reproduction](late-replay.md)

[Proof](late.md). Prepend the parameterized base and TwoLook body as specified in the runner. The full input SHA-256 is `23b02b74ecc77752a7f6c97e7f9cfca9b360353ca9b9206e56b8b8c79b3f89ce`. Read W28.Generator.Separation, assemble and exist. No global classification is assumed.

SHA-256 `df08b185566094358879dd4ea01d34528ec4eb62cccf970fa44f2c2b65c02a37`

```lean
namespace FrontierResearch.W28
open T Factor Recurrence FixedTraces Shorten WeakHead W26 W26.Switch W27
open Injective (box boxCongr fst fstBox snd sndBox subBox project)
open PrivateTwoLists (closedTwoListLook)
open Bohm
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
noncomputable section
variable {A B : Type} {x y r t z w : Closed} {c : Stages.Data}

theorem boxTail {a b : Closed} (l : Red (box a x) r) (g : Red (box b y) r) :
    Smaller x y r := by
  obtain ⟨_,rfl,i⟩ := Shorten.binder l
  obtain ⟨_,s,j⟩ := Shorten.binder g
  cases T.lam.inj s
  obtain ⟨_,_,rfl,_,u⟩ := Payload.aRed i
  obtain ⟨_,_,v,_,h⟩ := Payload.aRed j
  cases (T.app.inj v).2
  obtain ⟨_,p,rfl⟩ := unrename x u
  obtain ⟨_,q,e⟩ := unrename y h
  have v := congrArg (sub (plug ident)) e
  rw [cancel,cancel] at v
  cases v
  exact ⟨_,p,q,by simp only [nodes,nodesRen]; omega⟩

theorem callJudge (t : Closed) : Head (judge ·ₗ t) (Shell.L judgeData t) := by
  have e : plug t = Put.arg t := by
    funext x; cases x with
    | none => rfl
    | some a => cases a
  rw [← Shell.outL,Put.out,← e]
  exact .root

theorem judgeAt (u : Red (label I z) r) :
    (∃ h v, r = h ·ₗ v ∧ Red (box I z) v) ∨ Red (Shell.L judgeData (box I z)) r := by
  rw [label,closedSelf] at u
  rcases Shorten.expose (callJudge _) u with t|t
  · cases t with
    | app _ a => exact .inl ⟨_,_,rfl,a⟩
  exact .inr t

theorem tagSmaller (l : Red (label I z) r) (g : Red (label I w) r) :
    Smaller z w r := by
  rcases judgeAt l with ⟨_,_,rfl,p⟩|p <;> rcases judgeAt g with ⟨_,_,v,q⟩|q
  · obtain ⟨rfl,rfl⟩ := T.app.inj v
    obtain ⟨_,a,b,u⟩ := boxTail p q
    exact ⟨_,a,b,by simp only [nodes]; omega⟩
  · obtain ⟨_,h,_⟩ := Shorten.binder q
    cases h
  · obtain ⟨_,h,_⟩ := Shorten.binder p
    cases v.symm.trans h
  obtain ⟨t,_,e,a,b,h⟩ := closedTwoListLook _ _ _ _ _ p q
  rcases e with rfl|e
  · obtain ⟨_,i,j,u⟩ := boxTail a b
    exact ⟨_,i,j,Nat.lt_trans u h⟩
  obtain ⟨_,m,d⟩ := Select.liftEnd e
  rw [closedSelf] at d
  subst t
  have k := TagA.onKeyClosed (b.sound.trans a.sound.symm) (judgeRange _ m)
  rcases k with k|k
  · exact (TagA.identNotKey false ((fstBox _ _).symm.trans k)).elim
  exact (TagA.identNotKey true ((fstBox _ _).symm.trans k)).elim

theorem stampSmaller {v u : Closed} (l : Red (stamp I z v) r) (g : Red (stamp I w u) r) :
    Smaller z w r ∧ Smaller v u r := by
  obtain ⟨_,_,rfl,a,b⟩ := headOnly _ _ l
  obtain ⟨_,_,e,f,h⟩ := headOnly _ _ g
  obtain ⟨k,rfl⟩ := T.app.inj e
  cases (T.app.inj k).2
  obtain ⟨_,s,t,m⟩ := tagSmaller a f
  exact ⟨⟨_,s,t,by simp only [nodes]; omega⟩,⟨_,b,h,by simp only [nodes]; omega⟩⟩

#print axioms stampSmaller

variable [cfg : Config] {q X Y : Closed}
def delaySurface (c : Stages.Data) (z f w v : T A) :=
  o ·ₗ (fst w ·ₗ f) ·ₗ Loom.row (Loom.reader c.e f)
    (closedIn c.s) (closedIn c.d) (closedIn c.t) (stamp f z v)

theorem delaySub (c : Stages.Data) (z f w v : T A) (s : A → T B) :
    sub s (delaySurface c z f w v) =
      delaySurface c (sub s z) (sub s f) (sub s w) (sub s v) := by
  simp only [delaySurface,o,d,sub,up,Loom.subRow,readerSub,closedSub,stampSub,fst,K,ren]

theorem delayClosed (c : Stages.Data) (z f w v : Closed) :
    delaySurface c z f w v = o ·ₗ (fst w ·ₗ f) ·ₗ Shell.L (listAt c f) (stamp f z v) := by
  rw [delaySurface,closedSelf,closedSelf,closedSelf,←Loom.closedRow]
  rfl

def dkFrame (c : Stages.Data) (q r f x : T A) : T A :=
  delaySurface c (q ·ₗ echoAt r x) f x (r ·ₗ r ·ₗ f ·ₗ x)

def dkHold (c : Stages.Data) (q r f : T A) :=
  lam (dkFrame c (ren some q) (ren some r) (ren some f) (var none))

def dkPointAt (c : Stages.Data) (q r : T A) :=
  lam (dkHold c (ren some q) (ren some r) (var none))

def dkStaff (c : Stages.Data) (q : T A) :=
  lam (dkPointAt c (ren some q) (var none))

def dkPath (c : Stages.Data) (q f x : T A) :=
  dkStaff c q ·ₗ dkStaff c q ·ₗ f ·ₗ x

def dkLoop (c : Stages.Data) (q x : T A) := echoAt (dkStaff c q) x

theorem dkFrameSub (c : Stages.Data) (q r f x : T A) (v : A → T B) :
    sub v (dkFrame c q r f x) =
    dkFrame c (sub v q) (sub v r) (sub v f) (sub v x) := by
  simp only [dkFrame,delaySub,sub,echoSub]

theorem dkHoldSub (c : Stages.Data) (q r f : T A) (v : A → T B) :
    sub v (dkHold c q r f) = dkHold c (sub v q) (sub v r) (sub v f) := by
  simp only [dkHold,sub,dkFrameSub,BohmSeed.shift,up]

theorem pointSub (c : Stages.Data) (q r : T A) (v : A → T B) :
    sub v (dkPointAt c q r) = dkPointAt c (sub v q) (sub v r) := by
  simp only [dkPointAt,sub,dkHoldSub,BohmSeed.shift,up]

theorem dkStaffSub (c : Stages.Data) (q : T A) (v : A → T B) :
    sub v (dkStaff c q) = dkStaff c (sub v q) := by
  simp only [dkStaff,sub,pointSub,BohmSeed.shift,up]

theorem dkLoopSub (c : Stages.Data) (q x : T A) (v : A → T B) :
    sub v (dkLoop c q x) = dkLoop c (sub v q) (sub v x) := by
  rw [dkLoop,echoSub,dkStaffSub]; rfl

theorem dkStaffRen (c : Stages.Data) (q : T A) (v : A → B) :
    ren v (dkStaff c q) = dkStaff c (ren v q) := by
  simpa only [BohmSeed.renAsSub] using dkStaffSub c q (fun x => var (v x))

theorem dkLoopRen (c : Stages.Data) (q x : T A) (v : A → B) :
    ren v (dkLoop c q x) = dkLoop c (ren v q) (ren v x) := by
  simpa only [BohmSeed.renAsSub] using dkLoopSub c q x (fun x => var (v x))

theorem dkFirstStep (c : Stages.Data) (q f x : T A) :
    Head (dkPath c q f x) (dkPointAt c q (dkStaff c q) ·ₗ f ·ₗ x) := by
  let r := dkStaff c q
  have t : Head (r ·ₗ r) (sub (plug r) (dkPointAt c (ren some q) (var none))) := .root
  rw [pointSub,cancel] at t
  exact .left (.left t)

theorem dkSecondStep (c : Stages.Data) (q f x : T A) :
    Head (dkPointAt c q (dkStaff c q) ·ₗ f ·ₗ x) (dkHold c q (dkStaff c q) f ·ₗ x) := by
  let r := dkStaff c q
  have t : Head (dkPointAt c q r ·ₗ f)
    (sub (plug f) (dkHold c (ren some q) (ren some r) (var none))) := .root
  rw [dkHoldSub,cancel,cancel] at t
  exact .left t

theorem dkThirdStep (c : Stages.Data) (q f x : T A) :
    Head (dkHold c q (dkStaff c q) f ·ₗ x)
      (delaySurface c (q ·ₗ dkLoop c q x) f x (dkPath c q f x)) := by
  let r := dkStaff c q
  have t : Head (dkHold c q r f ·ₗ x)
    (sub (plug x) (dkFrame c (ren some q) (ren some r) (ren some f) (var none))) := .root
  rw [dkFrameSub,cancel,cancel,cancel] at t
  exact t

def dkSupplier (c : Stages.Data) (q : Closed) : Closed :=
  lam (dkLoop c (ren some q) (var none))

theorem dkSupplierAt (c : Stages.Data) (q x : Closed) :
    Beta (dkSupplier c q ·ₗ x) (dkLoop c q x) := by
  apply Beta.trans Beta.root
  rw [dkLoopSub,cancel]
  exact .refl

theorem dkLoopAt (c : Stages.Data) (q x f : Closed) :
    Beta (dkLoop c q x ·ₗ f) (dkPath c q f x) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug,dkPath]
  exact .refl


theorem lateFixed (c : Stages.Data) (q x : Closed) (v : Beta (fst x) I) :
    Fixed (diagonal c q) (dkLoop c q x) := by
  apply Beta.trans (diagApply _ _ _)
  apply Beta.symm
  apply Beta.trans _ (opens _ _ _).symm
  apply Beta.lam
  simp only [ren,dkLoopRen]
  unfold dkLoop echoAt
  rw [dkStaffRen]
  apply (dkFirstStep _ _ _ _).par.sound.trans
  apply (dkSecondStep _ _ _ _).par.sound.trans
  apply (dkThirdStep _ _ _ _).par.sound.trans
  have d : Beta (ren some (dkLoop c q x) ·ₗ (var (none : Option Empty)))
      (dkPath c (ren some q) (var none) (ren some x)) := by
    have a := Factor.openBinder (m := dkLoop c q x)
      (b := ren some (dkStaff c q) ·ₗ ren some (dkStaff c q) ·ₗ var none ·ₗ ren some x) .refl
    simp only [dkStaffRen] at a
    exact a
  rw [dkLoopRen] at d
  have h : Beta (fst (ren some x) ·ₗ (var (none : Option Empty))) (var none) :=
    (Beta.app (weaken v some) .refl).trans .root
  exact .app (.app .refl h) (Loom.rowCongr _ _ _ _ (.app .refl d.symm))

#print axioms lateFixed

omit cfg in
theorem headStack {p g : Closed} (u : WeakHead.Path p g) (v : Red (p ·ₗ x) r) :
    (∃ h t, r = h ·ₗ t ∧ Beta h p ∧ Red x t) ∨ Red (g ·ₗ x) r := by
  induction u with
  | refl => exact .inr v
  | step a _ ih =>
    rcases Shorten.expose (.left a) v with w|w
    · cases w with
      | app h t => exact .inl ⟨_,_,rfl,h.red.sound.symm,t⟩
    rcases ih w with ⟨_,_,rfl,k,j⟩|b
    · exact .inl ⟨_,_,rfl,k.trans a.par.sound.symm,j⟩
    exact .inr b

omit cfg in
theorem beforeRoot {p g u : Closed} (l : WeakHead.Path p g)
    (step : Head (g ·ₗ x) u)
    (v : Red (p ·ₗ x) r) :
    (∃ h t, r = h ·ₗ t ∧ Beta h p ∧ Red x t) ∨ Red u r := by
  rcases headStack l v with k|k
  · exact .inl k
  rcases Shorten.expose step k with w|w
  · cases w with
    | app h t => exact .inl ⟨_,_,rfl,(l.red.trans h.red).sound.symm,t⟩
  exact .inr w

def Signal (p a : Closed) := ∃ b : T (Option Empty), Beta (p ·ₗ o) (o ·ₗ a ·ₗ lam b)

omit cfg in
theorem signalMap {p h a : Closed} (b : Beta h p) (e : Signal p a) :
    Signal h a := by
  obtain ⟨_,v⟩ := e
  exact ⟨_,(Beta.app b .refl).trans v⟩

omit cfg in
theorem noPending {p a : Closed} (u : Signal p a) (b : Closed) : p ≠ o ·ₗ b := by
  rintro rfl
  obtain ⟨_,k⟩ := u
  obtain ⟨_,l,h⟩ := churchRosser.mp (peelLast k)
  obtain ⟨_,e,_⟩ := Shorten.binder h
  cases (Rigid.eq rigO l).symm.trans e

def Early (r : Closed) :=
  ∃ h t, r = h ·ₗ t ∧ Signal h I

def Late (x r : Closed) :=
  ∃ h t a, r = h ·ₗ t ∧ Red x t ∧ Signal h a ∧ ¬ Beta a I

omit cfg in
theorem conflict (u : Early r) (v : Late x r) : False := by
  obtain ⟨_,_,rfl,_,a⟩ := u
  obtain ⟨_,_,_,h,_,⟨_,b⟩,n⟩ := v
  cases (T.app.inj h).1
  exact n (peelTag (b.symm.trans a))

theorem regularSignal (c : Stages.Data) (q s : Closed) :
    Signal (staff c q s ·ₗ staff c q s ·ₗ I) I := by
  have t := (firstStep c q s I (o : Closed)).par.sound.trans
    ((secondStep _ _ _ _ _).par.sound.trans (thirdStep _ _ _ _ _).par.sound)
  rw [surfaceClosed] at t
  exact ⟨_,t⟩

theorem delayedSignal (c : Stages.Data) (q : Closed) :
    Signal (dkStaff c q ·ₗ dkStaff c q ·ₗ I) (fst o ·ₗ I) := by
  have t := (dkFirstStep c q I (o : Closed)).par.sound.trans
    ((dkSecondStep _ _ _ _).par.sound.trans (dkThirdStep _ _ _ _).par.sound)
  rw [delayClosed] at t
  exact ⟨_,t⟩

omit cfg in
theorem fstApart : ¬ Beta (fst o ·ₗ I : Closed) I := by
  intro b
  obtain ⟨_,l,g⟩ := churchRosser.mp b
  obtain ⟨_,_,rfl,_,_⟩ := headOnly _ _ l
  obtain ⟨_,k,_⟩ := Shorten.binder g
  cases k

theorem loopSignal (c : Stages.Data) (q x : Closed) (v : Beta (fst x) I) :
    Signal (dkLoop c q x) o := by
  have u := (dkLoopAt c q x o).trans ((dkFirstStep c q o x).par.sound.trans
    ((dkSecondStep _ _ _ _).par.sound.trans (dkThirdStep _ _ _ _).par.sound))
  rw [delayClosed] at u
  exact ⟨_,u.trans (.app (.app .refl ((Beta.app v .refl).trans .root)) .refl)⟩

omit cfg in
theorem omegaApart : ¬ Beta (o : Closed) I := by
  intro b
  obtain ⟨_,l,g⟩ := churchRosser.mp b
  obtain ⟨_,k,_⟩ := Shorten.binder g
  cases (Rigid.eq rigO l).symm.trans k

#print axioms regularSignal
#print axioms delayedSignal
#print axioms loopSignal

theorem regularPath (c : Stages.Data) (q s : Closed) :
    WeakHead.Path (staff c q s ·ₗ staff c q s ·ₗ I)
      (hold c q s (staff c q s) I) := by
  have a := firstStep c q s I I
  have b := secondStep c q s I I
  cases a with
  | left v =>
    cases b with
    | left u => exact .step v (.step u .refl)

theorem delayedPath (c : Stages.Data) (q : Closed) :
    WeakHead.Path (dkStaff c q ·ₗ dkStaff c q ·ₗ I)
      (dkHold c q (dkStaff c q) I) := by
  have a := dkFirstStep c q I I
  have b := dkSecondStep c q I I
  cases a with
  | left v =>
    cases b with
    | left u => exact .step v (.step u .refl)

def Shown (c : Stages.Data) (z u r : Closed) :=
  ∃ b p, r = o ·ₗ b ·ₗ p ∧ Red (Shell.L (listAt c I) (stamp I z u)) p

theorem regularCut {s : Closed} (e : Red (path c q s I x) r) :
    Early r ∨ Shown c (q ·ₗ loop c q s x) (path c q s I (s ·ₗ x)) r := by
  rcases beforeRoot (regularPath _ _ _) (thirdStep _ _ _ _ _) e with ⟨_,_,rfl,h,_⟩|u
  · exact .inl ⟨_,_,rfl,signalMap h (regularSignal _ _ _)⟩
  rw [surfaceClosed] at u
  obtain ⟨_,_,k,_,v⟩ := headOnly _ _ u
  exact .inr ⟨_,_,k,v⟩

theorem delayedCut (e : Red (dkPath c q I x) r) :
    Late x r ∨ Shown c (q ·ₗ dkLoop c q x) (dkPath c q I x) r := by
  rcases beforeRoot (delayedPath _ _) (dkThirdStep _ _ _ _) e with ⟨_,_,rfl,h,t⟩|u
  · exact .inl ⟨_,_,_,rfl,t,signalMap h (delayedSignal _ _),fstApart⟩
  rw [delayClosed] at u
  obtain ⟨_,_,k,_,v⟩ := headOnly _ _ u
  exact .inr ⟨_,_,k,v⟩

theorem delayedAt (v : Beta (fst x) I) (e : Red (dkLoop c q x ·ₗ I) r) :
    (∃ t, Late t r) ∨ Red (dkPath c q I x) r := by
  have h : Head (dkLoop c q x ·ₗ I) (dkPath c q I x) := by
    have d : Head (dkLoop c q x ·ₗ I)
      (sub (plug I) (ren some (dkStaff c q) ·ₗ ren some (dkStaff c q) ·ₗ var none ·ₗ ren some x)) := .root
    simp only [sub,cancel,plug] at d
    exact d
  rcases Shorten.expose h e with u|u
  · cases u with
    | app a b =>
      exact .inl ⟨_,_,_,_,rfl,b,signalMap a.red.sound.symm (loopSignal _ _ _ v),omegaApart⟩
  exact .inr u

theorem noEarly {u : Closed} (a : Shown c z u r) (b : Early r) : False := by
  obtain ⟨_,_,rfl,_⟩ := a
  obtain ⟨_,_,h,s⟩ := b
  exact noPending s _ (T.app.inj h).1.symm

theorem noLate {u : Closed} (a : Shown c z u r) (b : Late x r) : False := by
  obtain ⟨_,_,rfl,_⟩ := a
  obtain ⟨_,_,_,h,_,s,_⟩ := b
  exact noPending s _ (T.app.inj h).1.symm

theorem readerHead (E f n : Closed) : Head (Loom.reader E f ·ₗ n)
    (stamp f core (E ·ₗ n ·ₗ f)) := by
  have a : Head (Loom.reader E f ·ₗ n)
      (sub (plug n) (stamp (ren some f) core (closedIn E ·ₗ var none ·ₗ ren some f))) := .root
  simp only [stampSub,cancel,sub,coreSub,closedSub,closedSelf,plug] at a
  exact a

omit cfg in
theorem literalArg {e : Stages.Data} {m : Closed} (s : Select.Literal e m) :
    ∃ k, m = e.e ·ₗ k := by
  obtain ⟨n,h|h⟩ := s
  · rw [h,Stage.entry]
    have a : (Stage.liftClosed e.e : Closed) = e.e := closedSelf _
    rw [a]
    exact ⟨_,rfl⟩
  rw [h,Stage.twice]
  have a : (Stage.liftClosed e.e : Closed) = e.e := closedSelf _
  rw [a]
  exact ⟨_,rfl⟩

theorem printed {u m : Closed} (s : Select.Literal (listAt c I) m)
    (l : Red (stamp I z u) r) (v : Red m r) :
    Smaller z core r := by
  have t : ∃ k, m = Loom.reader c.e I ·ₗ k := literalArg s
  obtain ⟨k,rfl⟩ := t
  rcases Shorten.expose (readerHead _ _ _) v with a|a
  · obtain ⟨_,_,rfl,_,_⟩ := headOnly _ _ l
    cases a with
    | app h _ =>
      unfold Loom.reader at h
      cases h
  exact (stampSmaller l a).1

theorem peelShown {e : Stages.Data} {u v : Closed}
    (l : Shown c z u r) (g : Shown e w v r) :
    Smaller z core r ∨ Smaller u v r := by
  obtain ⟨_,_,rfl,p⟩ := l
  obtain ⟨_,_,d,h⟩ := g
  cases (T.app.inj d).2
  obtain ⟨_,a,b,u0,v0,t⟩ := closedTwoListLook _ _ _ _ _ p h
  rcases b with rfl|b
  · obtain ⟨_,l1,r1,k⟩ := (stampSmaller u0 v0).2
    exact .inr ⟨_,l1,r1,by simp only [nodes]; omega⟩
  obtain ⟨_,l1,r1,k⟩ := printed b u0 v0
  exact .inl ⟨_,l1,r1,by simp only [nodes]; omega⟩

#print axioms regularCut
#print axioms delayedAt
#print axioms peelShown

theorem lateVsRegular {e : Stages.Data} {b s : Closed} {y r : Closed}
    (l : Red (dkPath c q I x) r) (g : Red (path e b s I y) r) :
    Smaller (q ·ₗ dkLoop c q x) core r := by
  rcases delayedCut l with a|a <;> rcases regularCut g with d|d
  · exact (conflict d a).elim
  · exact (noLate d a).elim
  · exact (noEarly a d).elim
  rcases peelShown a d with u|⟨t,n,m,k⟩
  · exact u
  obtain ⟨_,u,v,w⟩ := lateVsRegular n m
  exact ⟨_,u,v,Nat.lt_trans w k⟩
termination_by nodes r

def Emits (Q : Closed) :=
  ∀ n : Closed, ∃ (g : Closed) (e : Stages.Data) (b s y : Closed),
    WeakHead.Path Q g ∧ Head (g ·ₗ n) (path e b s I y)

theorem emitsSignal {Q : Closed} (u : Emits Q) :
    Signal Q I := by
  obtain ⟨_,e,b,s,y,h,k⟩ := u o
  have t := (firstStep e b s I y).par.sound.trans
    ((secondStep _ _ _ _ _).par.sound.trans (thirdStep _ _ _ _ _).par.sound)
  rw [surfaceClosed] at t
  exact ⟨_,(Beta.app h.red.sound .refl).trans (k.par.sound.trans t)⟩

theorem againstPrint {Q n : Closed} (u : Emits Q) (v : Beta (fst x) I)
    (l : Red (dkLoop c q x ·ₗ I) r) (g : Red (Q ·ₗ n) r) :
    Smaller (q ·ₗ dkLoop c q x) core r := by
  obtain ⟨_,_,_,_,_,h,k⟩ := u n
  rcases beforeRoot h k g with ⟨b,t,rfl,i,_⟩|j
  · have d : Early (b ·ₗ t) := ⟨_,_,rfl,signalMap i (emitsSignal u)⟩
    rcases delayedAt v l with ⟨_,b⟩|w
    · exact (conflict d b).elim
    rcases delayedCut w with b|b
    · exact (conflict d b).elim
    exact (noEarly b d).elim
  rcases delayedAt v l with ⟨_,a⟩|a
  · rcases regularCut j with d|d
    · exact (conflict d a).elim
    exact (noLate d a).elim
  exact lateVsRegular a j

def keyList (Q : Closed) := Loom.raw Q
def anchorOf (Q : Closed) : Closed :=
  o ·ₗ Shell.L (keyList Q) (Q ·ₗ (keyList Q).t)

def feedback (Q : Closed) : Closed :=
  lam (o ·ₗ Shell.L (keyList Q) (var none ·ₗ I))

omit cfg in
theorem evaluate (Q u : Closed) : Head (feedback Q ·ₗ u)
    (o ·ₗ Shell.L (keyList Q) (u ·ₗ I)) := by
  have k : Head (feedback Q ·ₗ u)
      (sub (plug u) (o ·ₗ Shell.L (keyList Q) (var none ·ₗ I))) := .root
  simp only [sub,subList,o,d,I,up,plug] at k
  exact k

omit cfg in
theorem oOne {P : Closed} (p : Red (o ·ₗ P) r) :
    ∃ t, r = o ·ₗ t ∧ Red P t := by
  generalize he : o ·ₗ P = v at p
  induction p generalizing P with
  | refl => exact ⟨_,he.symm,.refl⟩
  | step a _ ih =>
    cases he
    cases a with
    | app g h =>
      cases rigO g
      obtain ⟨_,e,u⟩ := ih rfl
      exact ⟨_,e,.step h u⟩

omit cfg in
theorem smallerTest {Q u : Closed} (l : Red (feedback Q ·ₗ u) r)
    (g : Red (anchorOf Q) r) :
    ∃ k t : Closed, Red (u ·ₗ I) t ∧ Red (Q ·ₗ k) t ∧ nodes t < nodes r := by
  obtain ⟨_,rfl,b⟩ := oOne g
  rcases Shorten.expose (evaluate Q u) l with a|a
  · cases a with
    | app h _ =>
      unfold feedback at h
      cases h
  obtain ⟨_,w,f⟩ := oOne a
  cases (T.app.inj w).2
  obtain ⟨m,_,j,s,d,k⟩ := closedTwoListLook _ _ _ _ _ f b
  have p : ∃ n, m = Q ·ₗ n := by
    rcases j with h|j
    · exact ⟨_,h⟩
    exact literalArg j
  obtain ⟨_,rfl⟩ := p
  exact ⟨_,_,s,d,by simp only [nodes]; omega⟩

variable {Q : Closed}

theorem circular {r : Closed} (a : (core : Closed) = anchorOf Q) (b : Emits Q)
    (v : Beta (fst x) I)
    (l : Red (feedback Q ·ₗ dkLoop c (feedback Q) x) r) (g : Red core r) : False := by
  obtain ⟨_,_,u,w,k⟩ := smallerTest l (a ▸ g)
  obtain ⟨_,h,p,m⟩ := againstPrint b v u w
  exact circular a b v h p
termination_by nodes r
decreasing_by exact Nat.lt_trans m k

theorem notCore (a : (core : Closed) = anchorOf Q) (b : Emits Q) (v : Beta (fst x) I) :
    ¬ Beta (feedback Q ·ₗ dkLoop c (feedback Q) x) core := by
  intro h
  obtain ⟨_,l,g⟩ := churchRosser.mp h
  exact circular a b v l g

theorem dkCompare {r : Closed} (d : ¬ Beta (q ·ₗ dkLoop c q x) core)
    (l : Red (dkPath c q I x) r) (g : Red (dkPath c q I y) r) : Beta x y := by
  rcases delayedCut l with v|v <;> rcases delayedCut g with w|w
  · obtain ⟨_,_,_,rfl,a,_⟩ := v
    obtain ⟨_,_,_,e,b,_⟩ := w
    cases (T.app.inj e).2
    exact a.sound.trans b.sound.symm
  · exact (noLate w v).elim
  · exact (noLate v w).elim
  rcases peelShown v w with ⟨_,u,f,_⟩|⟨_,u,f,_⟩
  · exact (d (u.sound.trans f.sound.symm)).elim
  exact dkCompare d u f
termination_by nodes r

def secondFamily (c : Stages.Data) (q : Closed) : Closed :=
  lam (dkLoop c (ren some q) (box I (var none)))

theorem secondAt (c : Stages.Data) (q t : Closed) :
    Beta (secondFamily c q ·ₗ t) (dkLoop c q (box I t)) := by
  apply Beta.trans Beta.root
  simp only [dkLoopSub,subBox,sub,up,cancel,plug,I]
  exact .refl

theorem secondEscape (c : Stages.Data) (a : (core : Closed) = anchorOf Q) (b : Emits Q) :
    Escape c (feedback Q) (fun _ => False) (secondFamily c (feedback Q)) := by
  have h (t : Closed) := secondAt c (feedback Q) t
  constructor
  · intro t
    exact (Beta.app .refl (h t)).trans ((lateFixed _ _ _ (fstBox _ _)).trans (h t).symm)
  · intro t e
    exact notCore a b (fstBox I t) ((Beta.app .refl (h t)).symm.trans e)
  · intro t f
    exact f
  intro t u e
  have j (v : Closed) := (Beta.app (h v) (Beta.refl (m := I))).trans (dkLoopAt _ _ _ _)
  obtain ⟨_,l,g⟩ := churchRosser.mp ((j t).symm.trans (e.trans (j u)))
  exact (project (dkCompare (notCore a b (fstBox _ _)) l g)).2

#print axioms lateVsRegular
#print axioms smallerTest
#print axioms notCore
#print axioms secondEscape

end
end FrontierResearch.W28
/- A numeral-indexed surjection onto all closed beta-classes, appended to
   Alpha5.src for the W28 compiler probe. -/
namespace FrontierResearch.RawCodes
open T Factor Recurrence
open Bohm
open FrontierResearch.Data
open FrontierResearch.EnumData
open FrontierResearch.Interpret
open FrontierResearch.W26
open FrontierResearch.W26.Loom
open Injective (it box)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
noncomputable section

def nextCode : Closed := Classical.choose (buildSound EnumData.nextBuild)
theorem nextCode_ok : Realizes nextCode EnumData.nextWord :=
  Classical.choose_spec (buildSound EnumData.nextBuild)

def decodeCode : Closed := Classical.choose (buildSound EnumData.decodeBuild)
theorem decodeCode_ok : Realizes decodeCode EnumData.decode :=
  Classical.choose_spec (buildSound EnumData.decodeBuild)

theorem iterateWord (k : Nat) :
    Beta (it nextCode k (lit D.z)) (lit (EnumData.word k)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    apply (Beta.app .refl ih).trans
    simpa [EnumData.word] using nextCode_ok (EnumData.word k)

def allPrograms : Closed :=
  lam (closedIn Interpret.read ·ₗ
    (closedIn decodeCode ·ₗ
      (var none ·ₗ closedIn nextCode ·ₗ closedIn (lit D.z))))

theorem allPrograms_at (k : Nat) :
    Beta (allPrograms ·ₗ W26.Loom.num k)
      (Interpret.term (EnumData.decode (EnumData.word k))) := by
  apply Beta.trans Beta.root
  simp only [sub,closedSub,closedSelf,plug]
  have hnum : Beta (W26.Loom.num k ·ₗ nextCode ·ₗ lit D.z)
      (lit (EnumData.word k)) := by
    simpa only [closedSelf] using
      ((W26.Loom.numeral k nextCode (lit D.z)).trans (iterateWord k))
  have hdecode : Beta (decodeCode ·ₗ (W26.Loom.num k ·ₗ nextCode ·ₗ lit D.z))
      (decodeCode ·ₗ lit (EnumData.word k)) :=
    Beta.app .refl hnum
  have hread := Beta.app (Beta.refl (m := Interpret.read)) hdecode
  exact hread.trans ((Beta.app .refl (decodeCode_ok _)).trans
    (Interpret.readSound _))

theorem allPrograms_surjective :
    ∃ w : Closed, ∀ U : Closed, ∃ k : Nat, Beta (w ·ₗ W26.Loom.num k) U := by
  refine ⟨allPrograms,?_⟩
  intro U
  obtain ⟨d,hd⟩ := Interpret.covers U
  obtain ⟨k,hk⟩ := EnumData.covers d
  refine ⟨k,?_⟩
  have hterm := allPrograms_at k
  rw [hk] at hterm
  exact hterm.trans hd

theorem covers :
    ∃ w : Closed, ∀ E q s x : Closed, ∃ k : Nat,
      Beta (w ·ₗ W26.Loom.num k)
        (Injective.box E (Injective.box q (Injective.box s x))) := by
  obtain ⟨w,hw⟩ := allPrograms_surjective
  refine ⟨w,?_⟩
  intro E q s x
  exact hw (Injective.box E (Injective.box q (Injective.box s x)))

#print axioms iterateWord
#print axioms allPrograms_at
#print axioms allPrograms_surjective
#print axioms covers

end
end FrontierResearch.RawCodes


namespace FrontierResearch.W28.Generator
open T Factor Recurrence FixedTraces Shorten WeakHead W26 W26.Switch W27
open Injective (box boxCongr fst fstBox snd sndBox subBox project)
open Bohm
open W26.Loom (num succ raw address)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
noncomputable section
variable {A B : Type} {x y r t z w : Closed} {c : Stages.Data}

def list (p v : T A) :=
  Loom.row p (closedIn succ) (closedIn (FrontierResearch.const (num 0)))
    (closedIn (num 0)) v
def mark (p : T A) := o ·ₗ list p (p ·ₗ closedIn (num 0))

def printer (a E f : T A) :=
  lam (stamp (ren some f) (ren some a) (ren some E ·ₗ var none ·ₗ ren some f))

def rawFrame (a E q s b f x : T A) :=
  o ·ₗ f ·ₗ list (printer a E f)
    (stamp f (q ·ₗ echoAt b x) (b ·ₗ b ·ₗ f ·ₗ (s ·ₗ x)))

def rawHold (a E q s b f : T A) :=
  lam (rawFrame (ren some a) (ren some E) (ren some q) (ren some s)
    (ren some b) (ren some f) (var none))

def rawPoint (a E q s b : T A) :=
  lam (rawHold (ren some a) (ren some E) (ren some q) (ren some s) (ren some b) (var none))

def rawStaff (a E q s : T A) :=
  lam (rawPoint (ren some a) (ren some E) (ren some q) (ren some s) (var none))

def rawCall (a E q s x : T A) :=
  rawStaff a E q s ·ₗ rawStaff a E q s ·ₗ I ·ₗ x

def code (p t : T A) :=
  rawCall (mark p) (fst t) (fst (snd t)) (fst (snd (snd t))) (snd (snd (snd t)))

def first (w : Closed) : Closed :=
  lam (lam (code (var (some none) ·ₗ var (some none)) (closedIn w ·ₗ var none)))

def active (w p : Closed) : Closed :=
  lam (code (ren some p) (closedIn w ·ₗ var none))

def send (w : Closed) := first w ·ₗ first w

theorem listSub (p v : T A) (f : A → T B) :
    sub f (list p v) = list (sub f p) (sub f v) := by
  simp only [list,Loom.subRow,closedSub]

theorem markSub (p : T A) (f : A → T B) :
    sub f (mark p) = mark (sub f p) := by
  simp only [mark,o,d,listSub,sub,up,closedSub]

theorem printerSub (a E x : T A) (f : A → T B) :
    sub f (printer a E x) = printer (sub f a) (sub f E) (sub f x) := by
  simp only [printer,sub,stampSub,BohmSeed.shift,up]

theorem rawFrameSub (a E q s b g x : T A) (f : A → T B) :
    sub f (rawFrame a E q s b g x) =
    rawFrame (sub f a) (sub f E) (sub f q) (sub f s) (sub f b) (sub f g) (sub f x) := by
  simp only [rawFrame,sub,o,d,up,listSub,printerSub,stampSub,echoSub]

theorem rawHoldSub (a E q s b g : T A) (f : A → T B) :
    sub f (rawHold a E q s b g) =
    rawHold (sub f a) (sub f E) (sub f q) (sub f s) (sub f b) (sub f g) := by
  simp only [rawHold,sub,rawFrameSub,BohmSeed.shift,up]

theorem rawPointSub (a E q s b : T A) (f : A → T B) :
    sub f (rawPoint a E q s b) =
    rawPoint (sub f a) (sub f E) (sub f q) (sub f s) (sub f b) := by
  simp only [rawPoint,sub,rawHoldSub,BohmSeed.shift,up]

theorem rawStaffSub (a E q s : T A) (f : A → T B) :
    sub f (rawStaff a E q s) =
    rawStaff (sub f a) (sub f E) (sub f q) (sub f s) := by
  simp only [rawStaff,sub,rawPointSub,BohmSeed.shift,up]

theorem rawCallSub (a E q s x : T A) (f : A → T B) :
    sub f (rawCall a E q s x) =
    rawCall (sub f a) (sub f E) (sub f q) (sub f s) (sub f x) := by
  simp only [rawCall,sub,rawStaffSub,I,up]

theorem codeSub (p t : T A) (f : A → T B) :
    sub f (code p t) =
    code (sub f p) (sub f t) := by
  simp only [code,sub,rawCallSub,markSub,fst,snd,K,up,ren,const,I,Option.map]

theorem firstOnce (w : Closed) :
    Head (send w) (active w (send w)) := by
  let v := first w
  have t : Head (send w)
    (sub (plug v) (lam (code (var (some none) ·ₗ var (some none))
      (closedIn w ·ₗ var none)))) := .root
  simp only [sub,codeSub,up,plug,closedSub] at t
  exact t

theorem firstTwice (w p n : Closed) :
    Head (active w p ·ₗ n) (code p (w ·ₗ n)) := by
  have t : Head (active w p ·ₗ n)
    (sub (plug n) (code (ren some p) (closedIn w ·ₗ var none))) := .root
  simp only [codeSub,sub,cancel,plug,closedSub,closedSelf] at t
  exact t

theorem markEq (p : Closed) : mark p = anchorOf p := by
  rw [mark,list,closedSelf,closedSelf,closedSelf]
  rw [anchorOf,←Loom.closedRow]
  rfl

theorem liftClosed (p : Closed) : ren some p = (closedIn p : T (Option Empty)) := by
  unfold closedIn
  congr 1
  funext a
  cases a

variable [cfg : Config]

theorem staffEq (E q s : Closed) :
    rawStaff core E q s = staff (raw E) q s := by
  simp only [rawStaff,rawPoint,rawHold,rawFrame,printer,list,staff,pointAt,hold,
    frame,surface,Loom.reader,raw,coreRen]
  simp only [liftClosed,Put.closedRen]

theorem callEq (E q s x : Closed) :
    rawCall core E q s x = path (raw E) q s I x := by
  rw [rawCall,staffEq]
  rfl

theorem run (p w n : Closed) (a : (core : Closed) = anchorOf p) :
    Head (active w p ·ₗ n)
      (path (raw (fst (w ·ₗ n))) (fst (snd (w ·ₗ n))) (fst (snd (snd (w ·ₗ n)))) I
        (snd (snd (snd (w ·ₗ n))))) := by
  have t := firstTwice w p n
  rw [code,markEq,←a,callEq] at t
  exact t

theorem emits (w : Closed) (a : (core : Closed) = anchorOf (send w)) :
    Emits (send w) :=
  fun n => ⟨_,_,_,_,_,.step (firstOnce w) .refl,run _ _ n a⟩

#print axioms firstOnce
#print axioms callEq
#print axioms emits

inductive Arg where
  | e | q | s | x

def putFour (E q s x : Closed) : Arg → Closed
  | .e => E
  | .q => q
  | .s => s
  | .x => x

omit cfg in
theorem callCongr {E E' q q' s s' x x' : Closed} (a : Closed)
    (e : Beta E E') (b : Beta q q') (d : Beta s s') (g : Beta x x') :
    Beta (rawCall a E q s x) (rawCall a E' q' s' x') := by
  have t := Bohm.betaSub (s := putFour E q s x) (t := putFour E' q' s' x')
    (by intro i; cases i <;> assumption)
    (rawCall (closedIn a) (var .e) (var .q) (var .s) (var .x))
  rw [rawCallSub,rawCallSub,closedSub,closedSub,closedSelf] at t
  exact t

def Whole (w : Closed) : Prop :=
  ∀ E q s x : Closed, ∃ k : Nat,
    Beta (w ·ₗ num k) (box E (box q (box s x)))

omit cfg in
theorem unpack {a b d : Closed} (v : Beta d (box a b)) :
    Beta (fst d) a ∧ Beta (snd d) b :=
  ⟨(Beta.app v .refl).trans (fstBox _ _), (Beta.app v .refl).trans (sndBox _ _)⟩

theorem wire (a : (core : Closed) = anchorOf (send w)) (h : Whole w)
    (E q s x : Closed) : ∃ k : Nat,
    Beta (Stages.entry (keyList (send w)) k) (path (raw E) q s I x) := by
  obtain ⟨k,g⟩ := h E q s x
  let i := Stages.index (keyList (send w)) k
  have b : Beta (w ·ₗ i) (box E (box q (box s x))) :=
    (Beta.app .refl (address _ _)).trans g
  obtain ⟨b₀,d⟩ := unpack b
  obtain ⟨b₁,j⟩ := unpack d
  obtain ⟨b₂,b₃⟩ := unpack j
  have t := (Beta.app (firstOnce w).par.sound (Beta.refl (m := i))).trans
    (firstTwice w (send w) i).par.sound
  rw [code,markEq,←a] at t
  exact ⟨k,t.trans ((callCongr core b₀ b₁ b₂ b₃).trans (by rw [callEq]; exact .refl))⟩

omit cfg in
theorem listConvert (m : Stages.Data) (v : Closed) :
    Beta (Stages.classifier m ·ₗ v) (Shell.L m v) := by
  have d := Put.supply (lam (Stages.body m)) v
  rw [closedSelf,Shell.outL] at d
  exact d.sound

omit cfg in
theorem hit {Q U : Closed} (k : Nat) (v : Beta (U ·ₗ I) (Stages.entry (keyList Q) k)) :
    Beta (feedback Q ·ₗ U) (anchorOf Q) := by
  have b : Beta (Stages.twice (keyList Q) k) (Q ·ₗ (keyList Q).t) :=
    .app .refl (constApply (num 0) _)
  apply (evaluate Q U).par.sound.trans
  apply Beta.app Beta.refl
  exact (listConvert _ _).symm.trans ((Beta.app .refl v).trans
    ((Links.realize _ _).trans ((Beta.app .refl b).trans (listConvert _ _))))

theorem coversInput (a : (core : Closed) = anchorOf (send w)) (h : Whole w)
    {U E q s x : Closed} (v : Beta (U ·ₗ I) (loop (raw E) q s x ·ₗ I)) :
    Beta (feedback (send w) ·ₗ U) core := by
  obtain ⟨k,g⟩ := wire a h E q s x
  have t := hit k (v.trans ((loopAt _ _ _ _ _).trans g.symm))
  rw [a]
  exact t

#print axioms wire
#print axioms hit
#print axioms coversInput

def Seen (U : Closed) :=
  ∃ E q s x : Closed, Beta (U ·ₗ I) (loop (raw E) q s x ·ₗ I)

theorem printed {U n : Closed} (a : (core : Closed) = anchorOf (send w))
    (v : Beta (U ·ₗ I) (send w ·ₗ n)) : Seen U := by
  have t := (Beta.app (firstOnce w).par.sound (Beta.refl (m := n))).trans
    (run _ _ n a).par.sound
  exact ⟨_,_,_,_,v.trans (t.trans (loopAt _ _ _ _ _).symm)⟩

theorem readTest (a : (core : Closed) = anchorOf (send w)) (h : Whole w)
    (U : Closed) : Beta (feedback (send w) ·ₗ U) core ↔ Seen U := by
  constructor
  · intro j
    rw [a] at j
    obtain ⟨_,l,g⟩ := churchRosser.mp j
    obtain ⟨_,_,p,r,_⟩ := smallerTest l g
    exact printed a (p.sound.trans r.sound.symm)
  rintro ⟨_,_,_,_,v⟩
  exact coversInput a h v

omit cfg in
theorem asShell (Q U : Closed) :
    Beta (feedback Q ·ₗ U) (o ·ₗ (Stages.classifier (keyList Q) ·ₗ (U ·ₗ I))) :=
  (evaluate Q U).par.sound.trans (.app .refl (listConvert _ _).symm)

theorem exactRead (a : (core : Closed) = anchorOf (send w)) (h : Whole w)
    (U V : Closed) :
    Beta (feedback (send w) ·ₗ U) (feedback (send w) ·ₗ V) ↔
      Beta (U ·ₗ I) (V ·ₗ I) ∨ Seen U ∧ Seen V := by
  constructor
  · intro e
    have d := (evaluate _ U).par.sound.symm.trans (e.trans (evaluate _ V).par.sound)
    obtain ⟨_,l,g⟩ := churchRosser.mp d
    obtain ⟨_,rfl,u⟩ := oOne l
    obtain ⟨_,b,v⟩ := oOne g
    cases (T.app.inj b).2
    obtain ⟨t,_,j,r,p,_⟩ := PrivateTwoLists.closedTwoListLook _ _ _ _ _ u v
    rcases j with rfl|b
    · exact .inl (r.sound.trans p.sound.symm)
    obtain ⟨_,rfl⟩ := literalArg b
    have w₁ := printed a (U := U) (r.sound.trans p.sound.symm)
    exact .inr ⟨w₁,(readTest a h V).mp (e.symm.trans ((readTest a h U).mpr w₁))⟩
  rintro (e|⟨u,v⟩)
  · exact (asShell _ _).trans ((Beta.app .refl (.app .refl e)).trans (asShell _ _).symm)
  exact ((readTest a h _).mpr u).trans ((readTest a h _).mpr v).symm

theorem collapse {E D : Closed} (a : (core : Closed) = anchorOf (send w)) (h : Whole w)
    (ok : DataOK (raw E) D) (x : Closed) :
    Beta (loop (raw E) (feedback (send w)) I x) D :=
  (fixedTests ok (allLoops _ _ _)).1.mp
    ((readTest a h _).mpr ⟨E,_,I,x,.refl⟩)

theorem outside (c : Stages.Data) (a : (core : Closed) = anchorOf (send w)) (h : Whole w) :
    Escape c (feedback (send w)) Seen (secondFamily c (feedback (send w))) := by
  have u := secondEscape c a (emits w a)
  exact ⟨u.fixed,u.off,fun x b => u.off x ((readTest a h _).mpr b),u.sep⟩

structure Separation (E D Q : Closed) : Prop where
  diagonalOK : W27.Result (raw E) D
  classes : ∀ U V : Closed, Beta (feedback Q ·ₗ U) (feedback Q ·ₗ V) ↔
    Beta (U ·ₗ I) (V ·ₗ I) ∨ Seen U ∧ Seen V
  entire : ∀ U, Beta (feedback Q ·ₗ U) core ↔ Seen U
  default : Fixed (diagonal (raw E) (feedback Q)) D
  absorbs : ∀ x, Beta (loop (raw E) (feedback Q) I x) D
  exactly : ∀ U, Fixed (diagonal (raw E) (feedback Q)) U → (Seen U ↔ Beta U D)
  extra : Escape (raw E) (feedback Q) Seen (secondFamily (raw E) (feedback Q))
  many : Infinite (diagonal (raw E) (feedback Q))

theorem assemble {E D : Closed} (a : (core : Closed) = anchorOf (send w)) (h : Whole w)
    (ok : DataOK (raw E) D) : Separation E D (send w) := by
  have j := outside (raw E) a h
  refine ⟨complete ok,exactRead a h,readTest a h,?_,collapse a h ok,?_,j,j.many⟩
  · apply (fixedBase ok).mpr
    exact (readTest a h D).mpr ⟨E,feedback (send w),I,I,.app (collapse a h ok I).symm .refl⟩
  intro U f
  exact (readTest a h U).symm.trans (fixedTests ok f).1

omit cfg in
theorem exist : ∃ (b : Config) (E D Q : Closed), @Separation b E D Q := by
  obtain ⟨w,h⟩ := RawCodes.covers
  letI : Config := ⟨anchorOf (send w)⟩
  obtain ⟨E,v⟩ := W26.Conclusion.closedProbes
  have ok : DataOK (raw E) (Loom.memory E) := by
    unfold DataOK
    rw [initial]
    exact v
  exact ⟨inferInstance,E,Loom.memory E,send w,assemble own h ok⟩

#print axioms exactRead
#print axioms outside
#print axioms assemble
#print axioms exist

end
end FrontierResearch.W28.Generator
```
