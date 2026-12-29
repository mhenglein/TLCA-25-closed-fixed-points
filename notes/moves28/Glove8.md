# A literal second row inside its own output · Lean input

28 December 2026 · [Reproduction](inner-replay.md)

[Proof](inner.md). This is the appended fragment. The runner prepends imports and [Fresh12](Fresh12.md). See makeLiteral, collapse, hasCodes, apartBase, escape, rowKernel, total and realised. Full input SHA-256 `eb014f36dc985b24e6b59fd30d95df87ad84e32e4706cc61a6e1555848418389`.

SHA-256 `812d712ef3a738b7d3e80f964d595f091e68894713bc8e0638e55b1f66ed30ea`

```lean
namespace FrontierResearch.InnerRow
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Injective (box boxCongr fst fstBox project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {p q r x y z u v t : Closed}

structure Codes where
  step : Closed
  start : Closed
  read : Closed

def ledger (c : Codes) (e x : T A) :=
  Loom.row e (closedIn c.step) (closedIn (const c.start)) (closedIn c.start) x

def paperAt (c : Codes) (e : Closed) : Stages.Data :=
  ⟨e,c.step,const c.start,c.start⟩

theorem ledgerClosed (c : Codes) (e x : Closed) :
    ledger c e x = Shell.L (paperAt c e) x := by
  rw [ledger,closedSelf,closedSelf,closedSelf]
  exact Loom.closedRow (paperAt c e) x

theorem ledgerSub (c : Codes) (e x : T A) (f : A → T B) :
    sub f (ledger c e x) = ledger c (sub f e) (sub f x) := by
  simp only [ledger,Loom.subRow,closedSub]

theorem ledgerRen (c : Codes) (e x : T A) (f : A → B) :
    ren f (ledger c e x) = ledger c (ren f e) (ren f x) := by
  simpa only [BohmSeed.renAsSub] using ledgerSub c e x (fun a => var (f a))

theorem ledgerCongr (c : Codes) (e : T A) {m n : T A} (h : Beta m n) :
    Beta (ledger c e m) (ledger c e n) := Loom.rowCongr _ _ _ _ h

def back (s : T A) := lam (ren some s ·ₗ ren some s ·ₗ var none)
def behind (c : Codes) (e s a : T A) := layer (ledger c e (back s)) a a
def introAt (c : Codes) (e s : T A) := lam (behind c (ren some e) (ren some s) (var none))
def introTerm (c : Codes) (e : T A) := lam (introAt c (ren some e) (var none))
def base (c : Codes) (e : T A) := back (introTerm c e)
def lock (c : Codes) (e : T A) := ledger c e (base c e)

theorem backSub (s : T A) (v : A → T B) : sub v (back s) = back (sub v s) := by
  simp only [back,sub,BohmSeed.shift,up]

theorem behindSub (c : Codes) (e s a : T A) (v : A → T B) :
    sub v (behind c e s a) = behind c (sub v e) (sub v s) (sub v a) := by
  simp only [behind,layerSub,ledgerSub,backSub]

theorem introAtSub (c : Codes) (e s : T A) (v : A → T B) :
    sub v (introAt c e s) = introAt c (sub v e) (sub v s) := by
  simp only [introAt,sub,behindSub,BohmSeed.shift,up]

theorem introSub (c : Codes) (e : T A) (v : A → T B) :
    sub v (introTerm c e) = introTerm c (sub v e) := by
  simp only [introTerm,sub,introAtSub,BohmSeed.shift,up]

theorem baseSub (c : Codes) (e : T A) (v : A → T B) :
    sub v (base c e) = base c (sub v e) := by
  rw [base,backSub,introSub]; rfl

theorem lockSub (c : Codes) (e : T A) (v : A → T B) :
    sub v (lock c e) = lock c (sub v e) := by
  rw [lock,ledgerSub,baseSub]; rfl

theorem introRen (c : Codes) (e : T A) (v : A → B) :
    ren v (introTerm c e) = introTerm c (ren v e) := by
  simpa only [BohmSeed.renAsSub] using introSub c e (fun x => var (v x))

theorem lockRen (c : Codes) (e : T A) (v : A → B) :
    ren v (lock c e) = lock c (ren v e) := by
  simpa only [BohmSeed.renAsSub] using lockSub c e (fun x => var (v x))

theorem introOne (c : Codes) (e : T A) :
    Head (introTerm c e ·ₗ introTerm c e) (introAt c e (introTerm c e)) := by
  have t : Head (introTerm c e ·ₗ introTerm c e)
    (sub (plug (introTerm c e)) (introAt c (ren some e) (var none))) := .root
  rw [introAtSub,cancel] at t
  exact t

theorem introTwo (c : Codes) (e a : T A) :
    Head (introAt c e (introTerm c e) ·ₗ a) (layer (lock c e) a a) := by
  have t : Head (introAt c e (introTerm c e) ·ₗ a)
    (sub (plug a) (behind c (ren some e) (ren some (introTerm c e)) (var none))) := .root
  rw [behindSub,cancel,cancel] at t
  exact t

theorem introPath (c : Codes) (e a : T A) :
    WeakHead.Path (introTerm c e ·ₗ introTerm c e ·ₗ a) (layer (lock c e) a a) :=
  .step (.left (introOne _ _)) (.step (introTwo _ _ _) .refl)

def op (c : Codes) (e : Closed) : Closed :=
  lam (wrap (ren some (lock c e)) (ledger c (ren some e) (var none)))

theorem opAt (c : Codes) (e x : Closed) :
    Beta (op c e ·ₗ x) (wrap (lock c e) (ledger c e x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,cancel,ledgerSub,cancel]
  exact .refl

theorem baseFixed (c : Codes) (e : Closed) : Fixed (op c e) (base c e) := by
  apply (opAt _ _ _).trans
  change Beta (wrap (lock c e) (lock c e)) (back (introTerm c e))
  apply Beta.lam
  simp only [introRen,lockRen]
  apply Beta.trans _ (introPath c (ren some e) (var none)).red.sound.symm
  exact .app .refl (link _ _).symm

#print axioms introPath
#print axioms baseFixed


def cue (dly : Bool) (a t : T A) := if dly then fst t ·ₗ a else a
def outer (c : Codes) (dly : Bool) (e a t u : T A) :=
  o ·ₗ cue dly a t ·ₗ ring (lock c e) a (ledger c e u)

theorem outerSub (c : Codes) (dly : Bool) (e a t u : T A) (s : A → T B) :
    sub s (outer c dly e a t u) =
      outer c dly (sub s e) (sub s a) (sub s t) (sub s u) := by
  cases dly <;> simp only [outer,cue,Bool.false_eq_true,if_false,if_true,o,d,ring,I,
    sub,up,Loom.subRow,holdSub,lockSub,ledgerSub,fst,K,ren]

def rFrame (c : Codes) (dly : Bool) (z p a u : T A) := outer c dly z a u (echoAt p u)
def rWait (c : Codes) (dly : Bool) (z p a : T A) := lam (rFrame c dly (ren some z) (ren some p) (ren some a) (var none))
def rPointAt (c : Codes) (dly : Bool) (z p : T A) := lam (rWait c dly (ren some z) (ren some p) (var none))
def rEngine (c : Codes) (dly : Bool) (z : T A) := lam (rPointAt c dly (ren some z) (var none))
def rPath (c : Codes) (dly : Bool) (z a u : T A) := rEngine c dly z ·ₗ rEngine c dly z ·ₗ a ·ₗ u
def rLoop (c : Codes) (dly : Bool) (z u : T A) := echoAt (rEngine c dly z) u

theorem rFrameSub (c : Codes) (dly : Bool) (z p a u : T A) (v : A → T B) :
    sub v (rFrame c dly z p a u) = rFrame c dly (sub v z) (sub v p) (sub v a) (sub v u) := by
  simp only [rFrame,outerSub,echoSub]

theorem rWaitSub (c : Codes) (dly : Bool) (z p a : T A) (v : A → T B) :
    sub v (rWait c dly z p a) = rWait c dly (sub v z) (sub v p) (sub v a) := by
  simp only [rWait,sub,rFrameSub,BohmSeed.shift,up]

theorem rPointSub (c : Codes) (dly : Bool) (z p : T A) (v : A → T B) :
    sub v (rPointAt c dly z p) = rPointAt c dly (sub v z) (sub v p) := by
  simp only [rPointAt,sub,rWaitSub,BohmSeed.shift,up]

theorem rEngineSub (c : Codes) (dly : Bool) (z : T A) (v : A → T B) :
    sub v (rEngine c dly z) = rEngine c dly (sub v z) := by
  simp only [rEngine,sub,rPointSub,BohmSeed.shift,up]

theorem rLoopSub (c : Codes) (dly : Bool) (z u : T A) (v : A → T B) :
    sub v (rLoop c dly z u) = rLoop c dly (sub v z) (sub v u) := by
  rw [rLoop,echoSub,rEngineSub]; rfl

theorem rEngineRen (c : Codes) (dly : Bool) (z : T A) (v : A → B) :
    ren v (rEngine c dly z) = rEngine c dly (ren v z) := by
  simpa only [BohmSeed.renAsSub] using rEngineSub c dly z (fun a => var (v a))

theorem rLoopRen (c : Codes) (dly : Bool) (z u : T A) (v : A → B) :
    ren v (rLoop c dly z u) = rLoop c dly (ren v z) (ren v u) := by
  simpa only [BohmSeed.renAsSub] using rLoopSub c dly z u (fun a => var (v a))

theorem rEngineStep (c : Codes) (dly : Bool) (z : T A) : Head (rEngine c dly z ·ₗ rEngine c dly z) (rPointAt c dly z (rEngine c dly z)) := by
  have t : Head (rEngine c dly z ·ₗ rEngine c dly z)
    (sub (plug (rEngine c dly z)) (rPointAt c dly (ren some z) (var none))) := .root
  rw [rPointSub,cancel] at t
  exact t

theorem rWaitStep (c : Codes) (dly : Bool) (z a : T A) :
    Head (rPointAt c dly z (rEngine c dly z) ·ₗ a) (rWait c dly z (rEngine c dly z) a) := by
  have t : Head (rPointAt c dly z (rEngine c dly z) ·ₗ a)
    (sub (plug a) (rWait c dly (ren some z) (ren some (rEngine c dly z)) (var none))) := .root
  rw [rWaitSub,cancel,cancel] at t
  exact t

theorem rFrameStep (c : Codes) (dly : Bool) (z a x : T A) :
    Head (rWait c dly z (rEngine c dly z) a ·ₗ x) (outer c dly z a x (rLoop c dly z x)) := by
  have t : Head (rWait c dly z (rEngine c dly z) a ·ₗ x)
    (sub (plug x) (rFrame c dly (ren some z) (ren some (rEngine c dly z)) (ren some a) (var none))) := .root
  rw [rFrameSub,cancel,cancel,cancel] at t
  exact t

theorem rLeadPath (c : Codes) (dly : Bool) (z a : T A) :
    WeakHead.Path (rEngine c dly z ·ₗ rEngine c dly z ·ₗ a) (rWait c dly z (rEngine c dly z) a) :=
  .step (.left (rEngineStep c dly _)) (.step (rWaitStep c dly _ _) .refl)

theorem rRun (c : Codes) (dly : Bool) (z a x : T A) : Beta (rPath c dly z a x) (outer c dly z a x (rLoop c dly z x)) :=
  (Beta.app (rLeadPath c dly _ _).red.sound .refl).trans (rFrameStep c dly _ _ _).par.sound

theorem rLoopAt (c : Codes) (dly : Bool) (z u a : T A) : Beta (rLoop c dly z u ·ₗ a) (rPath c dly z a u) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug,rPath]
  exact .refl


theorem rWrap (c : Codes) (dly : Bool) (e x : Closed)
    (v : dly = true → Beta (fst x) I) :
    Beta (rLoop c dly e x) (wrap (lock c e) (ledger c e (rLoop c dly e x))) := by
  rw [wrap,lockRen,ledgerRen,rLoopRen]
  apply Beta.lam
  simp only [rEngineRen]
  apply (rRun c dly (ren some e) (var none) (ren some x)).trans
  apply Beta.app _ .refl
  apply Beta.app .refl
  cases dly with
  | false => exact .refl
  | true => exact (Beta.app (weaken (v rfl) some) .refl).trans .root

theorem rFixed (c : Codes) (dly : Bool) (e x : Closed)
    (v : dly = true → Beta (fst x) I) : Fixed (op c e) (rLoop c dly e x) :=
  (opAt _ _ _).trans (rWrap _ _ _ _ v).symm

theorem standard (c : Codes) (e x : Closed) : Fixed (op c e) (rLoop c false e x) :=
  rFixed _ _ _ _ (by intro h; cases h)

theorem late (c : Codes) (e x : Closed) :
    Fixed (op c e) (rLoop c true e (box I x)) :=
  rFixed _ _ _ _ (fun _ => fstBox _ _)

#print axioms standard
#print axioms late


def page (c : Codes) (e : T A) :=
  lam (rLoop c false (ren some e) (closedIn c.read ·ₗ var none))
def setter (c : Codes) : Closed := lam (page c (var none ·ₗ var none))
def press (c : Codes) : Closed := setter c ·ₗ setter c
def normal (c : Codes) (x : Closed) := rLoop c false (press c) x
def alternate (c : Codes) (x : Closed) := rLoop c true (press c) (box I x)
def ref (c : Codes) := base c (press c)
def printRow (c : Codes) (x : Closed) := ledger c (press c) x
def target (c : Codes) := op c (press c)

theorem pageSub (c : Codes) (e : T A) (s : A → T B) :
    sub s (page c e) = page c (sub s e) := by
  simp only [page,sub,rLoopSub,BohmSeed.shift,up,closedSub]

theorem makePage (c : Codes) : Head (press c) (page c (press c)) := by
  have t : Head (press c) (sub (plug (setter c)) (page c (var none ·ₗ var none))) := .root
  rw [pageSub] at t
  exact t

theorem makeNormal (c : Codes) (j : Closed) :
    Head (page c (press c) ·ₗ j) (normal c (c.read ·ₗ j)) := by
  have t : Head (page c (press c) ·ₗ j)
    (sub (plug j) (rLoop c false (ren some (press c)) (closedIn c.read ·ₗ var none))) := .root
  rw [rLoopSub,cancel,sub,closedSub,closedSelf] at t
  exact t

theorem make (c : Codes) (j : Closed) :
    Beta (press c ·ₗ j) (normal c (c.read ·ₗ j)) :=
  (Beta.app (makePage c).par.sound .refl).trans (makeNormal c j).par.sound

theorem makeLiteral (c : Codes) (h : Select.Literal (paperAt c (press c)) v)
    {b : T (Option Empty)} (k : Red v (lam b)) : ∃ t, Red (normal c t) (lam b) := by
  have u : ∃ j, v = press c ·ₗ j := by
    obtain ⟨i,rfl|rfl⟩ := h
    · exact ⟨_,congrArg (fun e => e ·ₗ _) (closedSelf (press c))⟩
    · exact ⟨_,congrArg (fun e => e ·ₗ _) (closedSelf (press c))⟩
  obtain ⟨j,rfl⟩ := u
  exact ⟨_,lambdaNext (makeNormal c j) ⟨_,_,rfl⟩
    (lambdaNext (.left (makePage c)) ⟨_,_,rfl⟩ k)⟩

theorem fixedEq {c : Codes} (a : Fixed (target c) x) (b : Fixed (target c) y) :
    Beta x y ↔ Beta (printRow c x) (printRow c y) := by
  constructor
  · exact ledgerCongr c _
  · intro h
    apply a.symm.trans
    apply (opAt _ _ _).trans
    apply Beta.trans _ (((opAt _ _ _).symm).trans b)
    exact (wrapKernel _ _ _).mpr h

def Full (c : Codes) := ∀ x : Closed, ∃ k : Nat,
  Beta (c.read ·ₗ Loom.count c.step c.start k) x

theorem readCongr (c : Codes) (b : Bool) (e : Closed) {x y : Closed} (u : Beta x y) :
    Beta (rLoop c b e x) (rLoop c b e y) :=
  .lam (.app .refl (weaken u some))

theorem printed (c : Codes) (k : Nat) :
    Beta (printRow c (normal c (c.read ·ₗ Loom.count c.step c.start k)))
      (printRow c (normal c (c.read ·ₗ c.start))) := by
  let j := Loom.count c.step c.start k
  have h := Loom.pairPrint (press c) c.step (const c.start) c.start k
  unfold printRow ledger
  simp only [closedSelf]
  apply (Loom.rowCongr _ _ _ _ (make c j).symm).trans
  apply h.trans
  exact Loom.rowCongr _ _ _ _ ((Beta.app .refl (constApply c.start j)).trans (make c c.start))

theorem collapse (c : Codes) (a : Full c) (x : Closed) :
    Beta (normal c x) (normal c (c.read ·ₗ c.start)) := by
  obtain ⟨k,h⟩ := a x
  apply (readCongr c false _ h.symm).trans
  apply (fixedEq (c := c) (standard c _ _) (standard c _ _)).mpr
  exact printed _ _

#print axioms makeLiteral
#print axioms printed
#print axioms collapse


open FrontierResearch.Data FrontierResearch.EnumData FrontierResearch.Interpret in
theorem hasCodes : ∃ c : Codes, Full c := by
  obtain ⟨step,hs⟩ := buildSound EnumData.nextBuild
  obtain ⟨decode,hd⟩ := buildSound EnumData.decodeBuild
  let readback : Closed := lam (closedIn Interpret.read ·ₗ (closedIn decode ·ₗ var none))
  have litStep (k : Nat) :
      Beta (Loom.count step (lit D.z) k) (lit (EnumData.word k)) := by
    induction k with
    | zero => exact .refl
    | succ k ih => exact (Beta.app .refl ih).trans (hs _)
  have readAt (k : Nat) : Beta (readback ·ₗ Loom.count step (lit D.z) k)
      (Interpret.term (EnumData.decode (EnumData.word k))) := by
    apply Beta.trans Beta.root
    simp only [sub,closedSub,closedSelf,plug]
    exact (Beta.app .refl ((Beta.app .refl (litStep k)).trans (hd _))).trans
      (Interpret.readSound _)
  refine ⟨⟨step,lit D.z,readback⟩,?_⟩
  intro x
  obtain ⟨d,h⟩ := Interpret.covers x
  obtain ⟨k,g⟩ := EnumData.covers d
  refine ⟨k,?_⟩
  have v := readAt k
  rw [g] at v
  exact v.trans h

theorem ledgerNotI (c : Codes) (e x : Closed) : ¬ Beta (ledger c e x) I := by
  rw [ledgerClosed]
  intro f
  obtain ⟨_,l,h⟩ := churchRosser.mp f
  obtain ⟨_,rfl,u⟩ := binder l
  have eq := Rigid.eq (rigidLam (rigidSpine none 0)) h
  obtain ⟨_,_,_,_,_,k,_,_⟩ := Stage.stageCases u
  cases (T.lam.inj eq).symm.trans k

variable {c : Codes} {e : Closed} {i j : Bool}

theorem atBase (r1 : Red (base c e) r) :
    Red (introTerm c e ·ₗ introTerm c e ·ₗ I) (atI r) := by
  obtain ⟨b,rfl,h⟩ := binder r1
  have k := Probes.subRed (plug (I : Closed)) h
  simp only [sub,cancel,plug] at k
  exact k

theorem atChild (r1 : Red (rLoop c i e x) r) :
    Red (rPath c i e I x) (atI r) := by
  obtain ⟨b,rfl,h⟩ := binder r1
  have k := Probes.subRed (plug (I : Closed)) h
  simp only [sub,cancel,plug] at k
  exact k

def waiting (mark tag r : Closed) := ∃ h t, r = h ·ₗ t ∧ Signal h mark ∧ Red tag t
def sig (i : Bool) : Closed := cue i I o

theorem cutBase (l : Red (base c e) r) :
    waiting o I (atI r) ∨ Visible (lock c e) I (atI r) := by
  have h := atBase l
  have d : WeakHead.Path (introTerm c e ·ₗ introTerm c e) (introAt c e (introTerm c e)) :=
    .step (introOne c e) .refl
  rcases beforeRoot d (introTwo c e I) h with ⟨_,_,b,p,q⟩|u
  · exact .inl ⟨_,_,b,signalMap p ⟨_,(introPath c e o).red.sound⟩,q⟩
  exact .inr (showLayer u)

theorem cutChild (l : Red (rLoop c i e x) r) :
    waiting (sig i) x (atI r) ∨ Visible (lock c e) (ledger c e (rLoop c i e x)) (atI r) := by
  have h := atChild l
  rcases beforeRoot (rLeadPath c i e I) (rFrameStep c i e I x) h with ⟨_,_,b,p,q⟩|u
  · exact .inl ⟨_,_,b,signalMap p ⟨_,rRun c i e I o⟩,q⟩
  obtain ⟨_,_,b,_,h⟩ := headOnly _ _ u
  rw [ringClosed] at h
  exact .inr ⟨_,_,b,h⟩

#print axioms hasCodes
#print axioms ledgerNotI
#print axioms cutBase
#print axioms cutChild


theorem peelMark {a b x y : Closed} (e : Beta (o ·ₗ a ·ₗ x) (o ·ₗ b ·ₗ y)) :
    Beta a b := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,u,m,_⟩ := headOnly _ _ l
  obtain ⟨_,_,v,n,_⟩ := headOnly _ _ r
  rw [(app.inj (app.inj (u.symm.trans v)).1).2] at m
  exact m.sound.trans n.sound.symm

theorem pending (a : waiting p x r) (b : waiting q y r) : Beta p q ∧ Beta x y := by
  obtain ⟨_,_,rfl,⟨_,d⟩,h⟩ := a
  obtain ⟨_,_,k,⟨_,f⟩,u⟩ := b
  obtain ⟨rfl,rfl⟩ := app.inj k
  exact ⟨peelMark (d.symm.trans f),h.sound.trans u.sound.symm⟩

theorem incompatible (u : waiting p x r) (w : Visible z v r) : False := by
  obtain ⟨_,_,rfl,h,_⟩ := u
  obtain ⟨b,_,e,_⟩ := w
  exact noPending h b (app.inj e).1

theorem noConfusion (h : Beta (sig i) o) : False := by
  obtain ⟨_,l,g⟩ := churchRosser.mp h
  have eq := Rigid.eq rigO g
  cases i with
  | false =>
    obtain ⟨_,k,_⟩ := binder l
    cases eq.symm.trans k
  | true =>
    obtain ⟨_,_,k,_,_⟩ := headOnly _ _ l
    cases eq.symm.trans k

theorem lateOnly (h : Beta (sig true) (sig j)) : j = true := by
  cases j with
  | true => rfl
  | false =>
    obtain ⟨_,l,g⟩ := churchRosser.mp h
    obtain ⟨_,_,k,_,_⟩ := headOnly _ _ l
    obtain ⟨_,f,_⟩ := binder g
    cases k.symm.trans f

theorem dropOuter (b : Visible (lock c e) (ledger c e x) p)
    (f : Visible (lock c e) y p) :
    Drop (ledger c e x) y p ∨ Drop (ledger c e x) (lock c e) p := by
  obtain ⟨w,k,rfl,l⟩ := b
  obtain ⟨_,_,d,g⟩ := f
  cases (app.inj d).2
  obtain ⟨v,u,t,u1,m,lt⟩ := closedTwoListLook _ _ _ _ _ l g
  have sm : bsize u < bsize (o ·ₗ w ·ₗ k) := by rw [bsize]; omega
  rcases t with rfl|a
  · exact .inl ⟨_,u1,m,sm⟩
  rcases rightLiteral a with s|s
  · exact (ledgerNotI _ _ _ ((u1.sound.trans m.sound.symm).trans s)).elim
  obtain ⟨b,rfl,_⟩ := binder u1
  exact .inr ⟨_,u1,s m,sm⟩

theorem dropInner {b : T (Option Empty)} (a : x = lam b)
    (l : Red (printRow c x) r) (h : Red (printRow c y) r) :
    Drop x y r ∨ ∃ t, Drop x (normal c t) r := by
  cases a
  unfold printRow at l h
  rw [ledgerClosed] at l h
  obtain ⟨v,u,t,u1,m,lt⟩ := closedTwoListLook _ _ _ _ _ l h
  rcases t with rfl|a
  · exact .inl ⟨_,u1,m,lt⟩
  obtain ⟨_,rfl,_⟩ := binder u1
  obtain ⟨_,s⟩ := makeLiteral _ a m
  exact .inr ⟨_,_,u1,s,lt⟩

#print axioms noConfusion
#print axioms dropOuter
#print axioms dropInner


def child (c : Codes) (i : Bool) (x : Closed) := rLoop c i (press c) x

theorem shrink {p : Closed} (u : Drop x y p) (e : bsize p < bsize r) :
    Drop x y r := by
  obtain ⟨_,a,b,h⟩ := u
  exact ⟨_,a,b,Nat.lt_trans h e⟩

theorem through {b : T (Option Empty)} (a : x = lam b)
    (u : Drop (printRow c x) (printRow c y) (atI r)) :
    Drop x y r ∨ ∃ t, Drop x (normal c t) r := by
  obtain ⟨p,l,h,e⟩ := u
  rw [atISize] at e
  rcases dropInner a l h with s | ⟨t,s⟩
  · exact .inl (shrink s e)
  · exact .inr ⟨t,shrink s e⟩

theorem smallerBase (a : Red (child c i x) r) (b : Red (ref c) r) :
    ∃ j y, Drop (ref c) (child c j y) r := by
  rcases cutChild a with u|u <;> rcases cutBase b with v|v
  · exact (noConfusion (pending u v).1).elim
  · exact (incompatible u v).elim
  · exact (incompatible v u).elim
  rcases dropOuter u v with ⟨_,m,n,_⟩ | ⟨w,m,n,lt⟩
  · exact (ledgerNotI _ _ _ (m.sound.trans n.sound.symm)).elim
  have g : Drop (printRow c (ref c)) (printRow c (child c i x)) (atI r) :=
    ⟨w,n,m,lt⟩
  rcases through rfl g with s | ⟨t,s⟩
  · exact ⟨i,x,s⟩
  · exact ⟨false,t,s⟩

theorem apartBase {i : Bool} {x r : Closed} (a : Red (child c i x) r)
    (b : Red (ref c) r) : False := by
  obtain ⟨j,y,w,u,v,lt⟩ := smallerBase a b
  exact apartBase v u
termination_by bsize r
decreasing_by exact lt

theorem noBase (c : Codes) (i : Bool) (x : Closed) :
    ¬ Beta (child c i x) (ref c) := by
  intro e
  obtain ⟨_,a,b⟩ := churchRosser.mp e
  exact apartBase a b

theorem apartLock (c : Codes) (i : Bool) (x : Closed) :
    ¬ Beta (printRow c (child c i x)) (lock c (press c)) := by
  intro e
  obtain ⟨_,a,b⟩ := churchRosser.mp e.symm
  have d : Red (printRow c (ref c)) _ := a
  rcases dropInner rfl d b with ⟨_,m,n,_⟩ | ⟨_,_,m,n,_⟩
  · exact apartBase n m
  · exact apartBase n m

theorem escapeStep (a : Red (child c true x) r) (b : Red (child c j y) r) :
    (j = true ∧ Beta x y) ∨ Drop (child c true x) (child c j y) r ∨
      ∃ t, Drop (child c true x) (child c false t) r := by
  rcases cutChild a with u|u <;> rcases cutChild b with v|v
  · have h := pending u v
    exact .inl ⟨lateOnly h.1,h.2⟩
  · exact (incompatible u v).elim
  · exact (incompatible v u).elim
  rcases dropOuter u v with d|⟨_,m,n,_⟩
  · have h : Drop (printRow c (child c true x)) (printRow c (child c j y)) (atI r) := d
    exact .inr (through rfl h)
  · exact (apartLock c true x (m.sound.trans n.sound.symm)).elim

theorem escape {j : Bool} {y r : Closed} (a : Red (child c true x) r)
    (b : Red (child c j y) r) : j = true ∧ Beta x y := by
  rcases escapeStep a b with s | ⟨w,m,n,lt⟩ | ⟨t,w,m,n,lt⟩
  · exact s
  · exact escape m n
  · cases (escape m n).1
termination_by bsize r
decreasing_by all_goals exact lt

#print axioms noBase
#print axioms apartLock
#print axioms escape


def B0 (c : Codes) := normal c (c.read ·ₗ c.start)

theorem endpoints (a : Full c) (h : Select.Literal (paperAt c (press c)) v) :
    Beta v (B0 c) := by
  have u : ∃ j, v = press c ·ₗ j := by
    obtain ⟨i,rfl|rfl⟩ := h
    · exact ⟨_,congrArg (fun e => e ·ₗ _) (closedSelf (press c))⟩
    · exact ⟨_,congrArg (fun e => e ·ₗ _) (closedSelf (press c))⟩
  obtain ⟨j,rfl⟩ := u
  exact (make c j).trans (collapse _ a _)

theorem oneRow (a : Full c) (h : Beta (printRow c x) (printRow c y)) :
    Beta x y ∨ Beta x (B0 c) := by
  unfold printRow at h
  rw [ledgerClosed,ledgerClosed] at h
  obtain ⟨p,l,r⟩ := churchRosser.mp h
  obtain ⟨v,u,d,g,k,_⟩ := closedTwoListLook _ _ _ _ _ l r
  have i := g.sound.trans k.sound.symm
  rcases d with rfl|q
  · exact .inl i
  exact .inr (i.trans (endpoints a q))

theorem rowKernel (a : Full c) (x y : Closed) :
    Beta (printRow c x) (printRow c y) ↔ Beta x y := by
  constructor
  · intro h
    rcases oneRow a h with u|u
    · exact u
    rcases oneRow a h.symm with v|v
    · exact v.symm
    exact u.trans v.symm
  exact ledgerCongr c _

theorem targetKernel (a : Full c) (x y : Closed) :
    Beta (target c ·ₗ x) (target c ·ₗ y) ↔ Beta x y := by
  constructor
  · intro h
    exact (rowKernel a _ _).mp ((wrapKernel _ _ _).mp
      (((opAt c (press c) _).symm.trans h).trans (opAt _ _ _)))
  exact Beta.app .refl

theorem outside (c : Codes) (x y : Closed) :
    ¬ Beta (alternate c x) (normal c y) := by
  intro u
  obtain ⟨_,a,b⟩ := churchRosser.mp u
  have h := (escape (c := c) (x := box I x) (j := false) (y := y) a b).1
  cases h

theorem reflectState (c : Codes) (x y : Closed) (u : Beta (alternate c x) (alternate c y)) :
    Beta x y := by
  obtain ⟨_,a,b⟩ := churchRosser.mp u
  exact (project (escape (c := c) (x := box I x) (j := true) (y := box I y) a b).2).2

def normalProgram (c : Codes) : Closed :=
  lam (rLoop c false (ren some (press c)) (var none))

def altProgram (c : Codes) : Closed :=
  lam (rLoop c true (ren some (press c)) (box I (var none)))

theorem normalAt (c : Codes) (x : Closed) :
    Beta (normalProgram c ·ₗ x) (normal c x) := by
  apply Beta.trans Beta.root
  rw [rLoopSub,cancel]
  exact .refl

theorem altAt (c : Codes) (x : Closed) :
    Beta (altProgram c ·ₗ x) (alternate c x) := by
  apply Beta.trans Beta.root
  rw [rLoopSub,cancel,Injective.subBox]
  exact .refl

theorem total (c : Codes) : Infinite (target c) :=
  ⟨fun i => alternate c (witness i),
    fun _ => late _ _ _, fun i j h => witnessDistinct i j (reflectState _ _ _ h)⟩

#print axioms rowKernel
#print axioms targetKernel
#print axioms outside
#print axioms reflectState
#print axioms total


def Admits (c : Codes) : Prop :=
  Full c ∧
  (∀ x y, Beta (printRow c x) (printRow c y) ↔ Beta x y) ∧
  (∀ x y, Beta (target c ·ₗ x) (target c ·ₗ y) ↔ Beta x y) ∧
  Fixed (target c) (ref c) ∧ Fixed (target c) (B0 c) ∧
  ¬ Beta (B0 c) (ref c) ∧
  (∀ x, Fixed (target c) (normalProgram c ·ₗ x) ∧ Beta (normalProgram c ·ₗ x) (B0 c)) ∧
  (∀ x, Fixed (target c) (altProgram c ·ₗ x) ∧
    ¬ Beta (altProgram c ·ₗ x) (ref c) ∧ ¬ Beta (altProgram c ·ₗ x) (B0 c)) ∧
  (∀ x y, Beta (altProgram c ·ₗ x) (altProgram c ·ₗ y) ↔ Beta x y) ∧
  Infinite (target c)

theorem transport {f x y : Closed} (u : Beta x y) (a : Fixed f y) : Fixed f x :=
  (Beta.app .refl u).trans (a.trans u.symm)

theorem verified {c : Codes} (a : Full c) : Admits c := by
  refine ⟨a,rowKernel a,targetKernel a,baseFixed _ _,standard _ _ _,
    noBase c false _,?_,?_,?_,total c⟩
  · intro x
    exact ⟨transport (normalAt c x) (standard _ _ _),
      (normalAt c x).trans (collapse _ a _)⟩
  · intro x
    exact ⟨transport (altAt c x) (late _ _ _),
      fun u => noBase c true (box I x) ((altAt c x).symm.trans u),
      fun u => outside c x _ ((altAt c x).symm.trans u)⟩
  · intro x y
    constructor
    · exact fun u => reflectState c x y (((altAt c x).symm.trans u).trans (altAt c y))
    · exact Beta.app .refl

theorem realised : ∃ c : Codes, Admits c := by
  obtain ⟨c,h⟩ := hasCodes
  exact ⟨c,verified h⟩

#print axioms verified
#print axioms realised

end FrontierResearch.InnerRow
```
