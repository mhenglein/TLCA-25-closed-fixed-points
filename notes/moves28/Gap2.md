# Which anchors admit a uniform separation? · Lean input

29 December 2026 · [Reproduction](arc-replay.md)

[Proof](arc.md). This is the appended fragment. First reconstruct the [Twin21](Twin21.md) input. Inspect Skew.leftArm and rightArm, Arc.strict, uniform, uniformMaps, LargeGap, defeat, PriceFan.large, unbounded and fails. Full input SHA-256 `69d982427629c02c63cd75c1121fba71ed216eac94653653a18aabdd005ac140`.

SHA-256 `938631e471e5b751a619b26aebd27f05360917c5100b4380e5e30367c91f4516`

```lean
namespace FrontierResearch.Skew
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open FixedTraces.Stage
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
abbrev Cell := T (Option Empty)
variable {A : Type} {z x y : Closed} {w u v : Cell}


abbrev dat (z : Closed) := paper z I
def top (z x : Closed) : Cell := op (dat z) 0 x
def back (z : Closed) : Cell := gAt (dat z) 0
def cell (z x : Closed) : Cell := top z x ·ₗ back z
def frame (u v : Cell) : Cell := lam (ren some u ·ₗ (ren some v ·ₗ var none))

theorem put {m n : T A} (h : Red m n) : Red (ren some m) (ren some n) :=
  h.map (fun d => d.rename some)

theorem indexId (z : Closed) (k : Nat) :
    Red (index (A := Empty) (dat z) k) I := by
  induction k with
  | zero => change Red (closedIn I) I; rw [closedSelf]; exact .refl
  | succ k ih =>
    change Red (closedIn I ·ₗ _) _
    rw [closedSelf]
    exact .step (.root (.refl _) (.refl _)) ih

theorem entryId (z : Closed) (k : Nat) :
    Red (entry (A := Empty) (dat z) k) I := by
  change Red (closedIn I ·ₗ _) _
  rw [closedSelf]
  exact .step (.root (.refl _) (.refl _)) (indexId z k)

theorem twiceVal (z : Closed) (k : Nat) :
    Red (twice (A := Empty) (dat z) k) z := by
  change Red (closedIn I ·ₗ (closedIn (hold z) ·ₗ _)) _
  rw [closedSelf,closedSelf]
  apply Red.step (.root (.refl _) (.refl _))
  change Red (hold z ·ₗ _) z
  apply Red.step (.root (.refl _) (.refl _))
  rw [cancel]
  exact .refl

theorem opRed {k : Nat} (h : Red x y) :
    Red (op (dat z) k x) (top z y) := by
  have t : Red (index (A := Empty) (dat z) k) (index (dat z) 0) := by
    change Red _ (closedIn I)
    rw [closedSelf]
    exact indexId _ _
  exact Red.app (Red.app .refl (put t)) (Red.app .refl (put h))

theorem backRed (z : Closed) (k : Nat) :
    Red (gAt (dat z) k) (back z) := by
  have t : Red (index (A := Empty) (dat z) k) (index (dat z) 0) := by
    change Red _ (closedIn I)
    rw [closedSelf]
    exact indexId _ _
  exact Red.app .refl (put t)

theorem toCell {k : Nat} (h : Red x y) : Red (item (dat z) k x) (cell z y) :=
  Red.app (opRed h) (backRed _ _)

theorem pend (z x : Closed) :
    Red (top z x) (frame (top z I) (cell z x)) := by
  apply (reachRow (A := Empty) (dat z) 0 x).red.trans
  exact Red.lam (Red.app (put (opRed (entryId _ _)))
    (Red.app (put (toCell .refl)) .refl))

#print axioms pend


theorem doFrame (u v w : Cell) : Red (frame u v ·ₗ w) (u ·ₗ (v ·ₗ w)) := by
  apply Red.step (.root (.refl _) (.refl _))
  simp only [sub,cancel,plug]
  exact .refl

theorem frameRed {u' v' : Cell} (a : Red u u') (b : Red v v') :
    Red (frame u v) (frame u' v') :=
  Red.lam (Red.app (put a) (Red.app (put b) .refl))

theorem advance (z x : Closed) :
    Red (cell z x) (top z I ·ₗ (cell z x ·ₗ back z)) :=
  (Red.app (pend z x) .refl).trans (doFrame _ _ _)

theorem rear (a : Red z x) : Red (back z) (cell z x ·ₗ back z) := by
  apply (Red.app (reachG (A := Empty) (dat z)).red .refl).trans
  apply Red.step (finalG (A := Empty) (dat z) 0).par
  exact Red.app (toCell ((twiceVal _ 0).trans a)) .refl

def stepCell (z x : Closed) := top z I ·ₗ (cell z x ·ₗ back z)
def result (z x y : Closed) : Closed :=
  lam (frame (top z I) (stepCell z x) ·ₗ (cell z y ·ₗ back z))

theorem frontContact (a : Red z x) : Red (cell z I) (stepCell z x) :=
  Red.app .refl (rear a)

theorem inside (a : Red z x) :
    Red (top z I) (frame (top z I) (stepCell z x)) :=
  (pend _ _).trans (frameRed .refl (frontContact a))

theorem cellEq (z x : Closed) : ring z I x = lam (cell z x) :=
  ringClosed _ _ _

theorem leftArm (a : Red z y) (x : Closed) :
    Red (ring z I x) (result z x y) := by
  rw [cellEq]
  exact Red.lam (Red.app ((pend _ _).trans (frameRed .refl (advance z x))) (rear a))

theorem rightArm (a : Red z x) (y : Closed) :
    Red (ring z I y) (result z x y) := by
  rw [cellEq]
  exact Red.lam ((advance z y).trans (Red.app (inside a) .refl))

#print axioms leftArm
#print axioms rightArm


theorem topCost (z x : Closed) :
    bsize (top z x) ≤ 100 + bsize z + bsize x := by
  simp only [top,op,fAt,F,G,fstAux,sndAux,Stages.fixF,Stages.fixG,Stages.Y,Stages.D,
    Stages.auxA,Stages.auxB,Stages.a3,Stages.b2,wA,index,liftClosed,Stages.w,free,
    bsize,bsizeRen,dat,paper,I,hold]
  omega

theorem backCost (z : Closed) :
    bsize (back z) ≤ 100 + bsize z := by
  simp only [back,gAt,G,fstAux,sndAux,Stages.fixF,Stages.fixG,Stages.Y,Stages.D,
    Stages.auxA,Stages.auxB,Stages.a3,Stages.b2,wA,index,liftClosed,Stages.w,free,
    bsize,bsizeRen,dat,paper,I,hold]
  omega

theorem cost (z x y : Closed) :
    bsize (result z x y) ≤ 1000 * (bsize z + bsize x + bsize y + 1) := by
  have a := topCost z x
  have b := topCost z y
  have c := topCost z I
  have e : bsize (I : Closed) = 0 := rfl
  have d := backCost z
  simp only [result,frame,stepCell,cell,bsize,bsizeRen]
  omega

#print axioms cost

end FrontierResearch.Skew

namespace FrontierResearch.Arc
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Stream word checkRun earlyOnly stopId run ready fill)
open CurryRow (Chooses sel Tall Clear)
open Injective (box project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {h g r p u v s t x y z a b : Closed}


def sign (h t : Closed) := run true h I ·ₗ box o t

theorem reach (h t : Closed) :
    WeakHead.Path (sign h t) (ready h (sign h t) (sign h t) (box o t)) :=
  Cloak.goPath true h I _

theorem arise (h t : Closed) :
    Beta (sign h t) (layer (sign h t) (word h (sign h t) (sign h t)) (sign h t)) :=
  (reach _ _).red.sound.trans (.app (.app (Injective.fstBox _ _) .refl) .refl)

theorem atSign (d : Chooses h) (t : Closed) : Beta (h ·ₗ fresh (sign h t)) (sign h t) := by
  let k := sign h t
  have e : Beta (wrap k k) (fresh k) := .lam (.app .refl (link _ _).symm)
  exact (Beta.app .refl e.symm).trans ((CurryRow.atPoint d _ _).trans (arise _ _).symm)

theorem signTall (h t : Closed) : Tall (sign h t) := ⟨_,_,arise _ _⟩

theorem signDeep (d : Chooses h) (t : Closed) : Twin.Always (sign h t) :=
  (Twin.deepWord d _ _).move ((CurryRow.atPoint d _ _).trans (arise _ _).symm)

variable {j0 : Bool} {z0 : Closed}

def give (j0 : Bool) (z0 h t : Closed) := run j0 h z0 ·ₗ box o t
def mark (j0 : Bool) (z0 h t : Closed) := CurryRow.field j0 z0 (give j0 z0 h t)
def Before (t r : Closed) := ∃ k w, r = k ·ₗ w ∧ Cloak.Checks k ∧ Red (box o t) w
def After (j0 : Bool) (z0 h t r : Closed) :=
  ∃ u a p, r = u ·ₗ a ·ₗ p ∧ Beta u o ∧
    Red (ring (mark j0 z0 h t) (word h (mark j0 z0 h t) (give j0 z0 h t)) (give j0 z0 h t)) p

theorem parts (l : Red (give j0 z0 h t) r) : Before t r ∨ After j0 z0 h t r := by
  rcases beforeRoot (.step (Cloak.goStep j0 h z0) .refl)
      (Cloak.jobStep j0 h z0 (box o t)) l with ⟨_,_,u,k,d⟩|u
  · exact .inl ⟨_,_,u,Cloak.switchCheck k (checkRun _ _ _),d⟩
  exact .inr (Cloak.appShape (Injective.fstBox _ _) u)

theorem mixed (d : Before s r) (j : After j0 z0 h t r) : False := by
  obtain ⟨_,_,rfl,u,_⟩ := d
  obtain ⟨_,_,_,e,w,_⟩ := j
  cases (app.inj e).1
  exact stopId u (.app w .refl)

#print axioms atSign
#print axioms signDeep
#print axioms parts


theorem varDrop {i : A} {a b r : T A} (d : Red (var i ·ₗ a ·ₗ b) r) :
    ∃ x y, r = var i ·ₗ x ·ₗ y ∧ Red b y := by
  generalize eq : var i ·ₗ a ·ₗ b = z at d
  induction d generalizing a b with
  | refl => exact ⟨_,_,eq.symm,.refl⟩
  | step h _ ih =>
    cases eq
    cases h with
    | app k j =>
      cases k with
      | app q _ =>
        cases q
        obtain ⟨_,_,e,r⟩ := ih rfl
        exact ⟨_,_,e,.step j r⟩

theorem boxDrop (l : Red (box o x) r) (j : Red (box o y) r) : Drop x y r := by
  obtain ⟨_,rfl,u⟩ := binder l
  obtain ⟨_,e,g⟩ := binder j
  cases lam.inj e
  obtain ⟨_,_,rfl,a⟩ := varDrop u
  obtain ⟨_,_,q,b⟩ := varDrop g
  cases (app.inj q).2
  obtain ⟨t,a',rfl⟩ := unrename _ a
  obtain ⟨_,b',i⟩ := unrename _ b
  have v := congrArg (sub (plug (I : Closed))) i
  rw [cancel,cancel] at v
  cases v
  exact ⟨_,a',b',by simp only [bsize,bsizeRen]; omega⟩

theorem tags (l : Before x r) (j : Before y r) : Drop x y r := by
  obtain ⟨_,_,rfl,_,a⟩ := l
  obtain ⟨_,_,e,_,b⟩ := j
  cases (app.inj e).2
  obtain ⟨_,u,v,t⟩ := boxDrop a b
  exact ⟨_,u,v,by rw [bsize]; omega⟩

open CurryRow (badId badHold atIndex clearVia headClear)
open Cloak (noTallLam)

theorem clearEndpoint (l : Red (give j0 z0 h x) r) {k a : Closed} (e : r = k ·ₗ a) :
    Clear k ∨ Beta a (box o x) := by
  cases e
  rcases parts l with ⟨_,_,u,_,d⟩|⟨_,_,_,u,v,_⟩
  · cases (app.inj u).2
    exact .inr d.sound.symm
  cases (app.inj u).1
  exact .inl (clearVia (.app v .refl) (headClear _))



theorem clean (e0 : Red (give j0 z0 h x) r) (d : ¬ Beta (box o x) t) (u : Red (I ·ₗ t) r) :
    Red t r := by
  have a : Head (I ·ₗ t) t := .root
  rcases Shorten.expose a u with k|k
  · cases k with
    | app f g =>
      rcases clearEndpoint e0 rfl with e|e
      · exact (badId e f.red.sound.symm).elim
      exact (d (e.symm.trans g.sound.symm)).elim
  exact k

theorem cleanHold (e0 : Red (give j0 z0 h x) r) (d : ¬ Beta (box o x) t)
    (u : Red (hold z ·ₗ t) r) : Red z r := by
  have a : Head (hold z ·ₗ t) (sub (plug t) (ren some z)) := .root
  rw [cancel] at a
  rcases Shorten.expose a u with k|k
  · cases k with
    | app f g =>
      rcases clearEndpoint e0 rfl with e|e
      · exact (badHold e f.red.sound.symm).elim
      exact (d (e.symm.trans g.sound.symm)).elim
  exact k

theorem peelLiteral (q : Tall z) (e0 : Red (give j0 z0 h x) r) (d : ¬ Beta (box o x) a)
    (l : Select.Literal (paper z a) v) (g : Red v r) :
    Red a r ∨ Red z r := by
  obtain ⟨k,rfl|rfl⟩ := l
  · left
    rw [Stage.entry,Select.indexLift] at g
    change Red (closedIn I ·ₗ closedIn (Stages.index (paper z a) k)) r at g
    rw [closedSelf,closedSelf] at g
    have e := clean e0 (fun u => d (u.trans (atIndex z a k))) g
    clear g
    induction k with
    | zero => exact e
    | succ k ih => exact ih (clean e0 (fun u => d (u.trans (atIndex z a k))) e)
  · right
    rw [Stage.twice,Select.indexLift] at g
    change Red (closedIn I ·ₗ (closedIn (hold z) ·ₗ
      closedIn (Stages.index (paper z a) k))) r at g
    rw [closedSelf,closedSelf,closedSelf] at g
    have s := clean e0 (fun u => noTallLam q (u.trans (constApply _ _)).symm) g
    exact cleanHold e0 (fun u => d (u.trans (atIndex _ _ _))) s

#print axioms tags
#print axioms peelLiteral


inductive Source (g s : Closed) : Closed → Prop where
  | raw : Source g s (sign g s)
  | residual {m : Cloak.Body} :
      Stream m → Source g s (fill (wrap (sign g s) (sign g s)) m)

def Falls (j0 : Bool) (z0 h x g s r : Closed) := ∃ y, Source g s y ∧ Drop (give j0 z0 h x) y r

theorem readRows {m : Cloak.Body} (d : Stream m)
    (l : Red (ring (mark j0 z0 h x) a (give j0 z0 h x)) p)
    (j : Red (ring (sign g s) (fill (wrap (sign g s) (sign g s)) m) (sign g s)) p)
    (sm : bsize p < bsize r) : Falls j0 z0 h x g s r := by
  rw [ringClosed] at l j
  obtain ⟨_,_,k,u,v,lt⟩ := closedTwoListLook _ _ _ _ _ l j
  have t := Nat.lt_trans lt sm
  rcases k with rfl|b
  · exact ⟨_,.raw,_,u,v,t⟩
  rcases peelLiteral (signTall _ _) u (fun e => noTallLam (Cloak.isTall d _ _) e.symm) b v with z|z
  · exact ⟨_,.residual d,_,u,z,t⟩
  exact ⟨_,.raw,_,u,z,t⟩

theorem compareLate (k : Chooses g)
    (l : After j0 z0 h x r) (j : After true I g s r) : Falls j0 z0 h x g s r := by
  obtain ⟨_,_,_,rfl,_,a⟩ := l
  obtain ⟨_,_,_,e,_,b⟩ := j
  cases (app.inj e).2
  apply readRows (Cloak.beginStream k) a _ (by rw [bsize]; omega)
  rw [Cloak.beginFill]
  exact b

theorem compareResidual {m : Cloak.Body} (d : Stream m)
    (l : After j0 z0 h x r)
    (j : Red (fill (wrap (sign g s) (sign g s)) m) r) : Falls j0 z0 h x g s r := by
  obtain ⟨_,_,_,rfl,v,l⟩ := l
  obtain ⟨_,p,n⟩ := Cloak.streamStep d
  have w := j.trans (Red.app (Red.app (Cloak.toO v) .refl) .refl)
  have e := Cloak.mustPass p (Cloak.noSpread _ _ _ _) w
  obtain ⟨_,_,q,_,u⟩ := headOnly _ _ e
  cases (app.inj q).2
  exact readRows n l u (by rw [bsize]; omega)

theorem split (d : Chooses g) (f : Source g s y) (l : Red (give j0 z0 h x) r) (j : Red y r) :
    Drop x s r ∨ Falls j0 z0 h x g s r := by
  cases f with
  | raw =>
    rcases parts l with u|u <;> rcases parts (j0 := true) (z0 := I) j with v|v
    · exact .inl (tags u v)
    · exact (mixed u v).elim
    · exact (mixed v u).elim
    exact .inr (compareLate d u v)
  | residual b =>
    rcases parts l with u|u
    · obtain ⟨_,_,q,k,t⟩ := u
      exact (Cloak.denyEarly b ⟨_,_,q,k,t.sound.symm⟩ j).elim
    exact .inr (compareResidual b u j)

theorem smaller (d : Chooses g) {y r : Closed}
    (f : Source g s y) (l : Red (give j0 z0 h x) r) (j : Red y r) : Drop x s r := by
  rcases split d f l j with a|⟨_,q,_,u,v,lt⟩
  · exact a
  obtain ⟨_,a,b,m⟩ := smaller d q u v
  exact ⟨_,a,b,Nat.lt_trans m lt⟩
termination_by bsize r
decreasing_by exact lt

theorem strict (d : Chooses g) (l : Red (give j0 z0 h x) r) (j : Red (sign g s) r) :
    Drop x s r := smaller d .raw l j

theorem separate (d : Chooses g) (l : Beta (give j0 z0 h x) (sign g s)) : Beta x s := by
  obtain ⟨_,u,v⟩ := churchRosser.mp l
  obtain ⟨_,m,n,_⟩ := strict d u v
  exact m.sound.trans n.sound.symm

#print axioms strict
#print axioms separate


theorem price (d : Chooses g) (l : Red (sign g x) r) (j : Red (sign g s) r) :
    Drop x s r := strict (j0 := true) (z0 := I) d l j

theorem infiniteAt (d : Chooses h) (e : Chooses g) (s : Closed) :
    Infinite (sel h (sign g s)) := by
  apply Classical.byContradiction
  intro c
  have same (x : Closed) : Beta (box I x) s :=
    separate (j0 := false) (z0 := sign g s) (h := h) e (Twin.mustCollapse d c x)
  exact CurryRow.Iapart (project ((same I).trans (same o).symm)).2

theorem uniform (d : Chooses g) :
    (∀ x, Beta (g ·ₗ fresh (sign g x)) (sign g x)) ∧
    (∀ h x, Chooses h → Infinite (sel h (sign g x))) ∧
    (∀ x y, Beta (sign g x) (sign g y) ↔ Beta x y) :=
  ⟨atSign d,fun _ x p => infiniteAt p d x,
     fun _ _ => ⟨fun e => separate (j0 := true) (z0 := I) d e,
        fun e => Beta.app .refl (Injective.boxCongr .refl e)⟩⟩

#print axioms price
#print axioms infiniteAt
#print axioms uniform


def tag (u t : Closed) := box I (box u t)
def chooseMap (h z u : Closed) : Closed :=
  lam (ren some (Twin.supplier h z) ·ₗ box (ren some u) (var none))

theorem chooseAt (h z u x : Closed) :
    Beta (chooseMap h z u ·ₗ x) (Twin.supplier h z ·ₗ box u x) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,Injective.subBox,cancel]
  exact .refl

theorem oneColour (s : Closed) : ∃ u : Closed, (u = I ∨ u = o) ∧ ∀ x, ¬ Beta (tag u x) s := by
  by_cases a : ∀ x, ¬ Beta (tag I x) s
  · exact ⟨_,.inl rfl,a⟩
  refine ⟨_,.inr rfl,?_⟩
  intro x e
  apply a
  intro y f
  exact CurryRow.Iapart (project (project (f.trans e.symm)).2).1

theorem uniformMaps (e : Chooses g) (s : Closed) :
    ∃ u : Closed, (u = I ∨ u = o) ∧ ∀ h, Chooses h → ∀ x y,
      Fixed (sel h (sign g s)) (chooseMap h (sign g s) u ·ₗ x) ∧
      ¬ Beta (chooseMap h (sign g s) u ·ₗ x) (fresh (sign g s)) ∧
      (Beta (chooseMap h (sign g s) u ·ₗ x) (chooseMap h (sign g s) u ·ₗ y) ↔ Beta x y) := by
  obtain ⟨u,i,k⟩ := oneColour s
  refine ⟨u,i,?_⟩
  intro h d x y
  let z := sign g s
  have off : ¬ Beta (Twin.raw h z (box u x)) z :=
    fun a => k x (separate (j0 := false) (z0 := z) (h := h) e a)
  have f := chooseAt h z u x
  have v := Twin.kernel d z (box u x) (box u y)
  refine ⟨(Beta.app .refl f).trans (v.1.trans f.symm),?_,?_,Beta.app .refl⟩
  · exact fun a => off (v.2.1.mp (f.symm.trans a))
  intro a
  rcases v.2.2.mp ((f.symm.trans a).trans (chooseAt _ _ _ _)) with j|j
  · exact (project j).2
  exact (off j.1).elim

#print axioms uniformMaps


def baseCost (h : Closed) := bsize (run true h I) + bsize (o : Closed) + 3

theorem bill (h t : Closed) : bsize (sign h t) = baseCost h + bsize t := by
  unfold baseCost
  rw [sign,bsize,Injective.box,bsize,bsize,bsize,bsize,bsizeRen,bsizeRen]
  omega

theorem signRed (h : Closed) (d : Red x y) : Red (sign h x) (sign h y) :=
  Red.app .refl (Red.lam (Red.app .refl (Skew.put d)))

def Big (k : Nat) := ∃ z x y : Closed, Red z x ∧ Red z y ∧
  ∀ t, Red x t → Red y t → k * (bsize z + bsize x + bsize y + 1) ≤ bsize t

def rate (h : Closed) (n : Nat) := n * (1000 * (3 * baseCost h + 1))

theorem estimate (h z x y : Closed) (n : Nat) :
    n * bsize (Skew.result (sign h z) (sign h x) (sign h y)) ≤
      rate h n * (bsize z + bsize x + bsize y + 1) := by
  have v := Skew.cost (sign h z) (sign h x) (sign h y)
  rw [bill,bill,bill] at v
  rw [rate,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans v
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add _ _ 1,Nat.mul_one]
  omega

def LargeGap (h : Closed) (n : Nat) :=
  ∃ z x y r : Closed,
      Red z x ∧ Red z y ∧
      (∀ a, (a = z ∨ a = x ∨ a = y) →
        Beta (h ·ₗ fresh a) a ∧ Twin.Always a ∧
        CurryRow.Hit h z a ∧ ¬ Beta I a) ∧
      Red (ring z I x) r ∧ Red (ring z I y) r ∧
      (∃ w, Red x w ∧ Red y w) ∧
      ∀ t, Red x t → Red y t → n * bsize r < bsize t

theorem transferHit {a z : Closed} (u : Beta (h ·ₗ fresh z) z)
    (b : Red z a) : CurryRow.Hit h z a :=
  (CurryRow.rowCongr _ _ b.sound.symm).trans ((CurryRow.atZ u).trans b.sound)

theorem defeat (d : Chooses h) (n : Nat) (peak : Big (rate h n)) : LargeGap h n := by
  obtain ⟨z,x,y,a,b,c⟩ := peak
  have e := signRed h a
  have f := signRed h b
  have label (t : Closed) (k : Red (sign h z) (sign h t)) :
      Beta (h ·ₗ fresh (sign h t)) (sign h t) ∧ Twin.Always (sign h t) ∧
      CurryRow.Hit h (sign h z) (sign h t) ∧ ¬ Beta I (sign h t) :=
    ⟨atSign d _,signDeep d _,transferHit (atSign d _) k,
      fun p => noTallLam (signTall _ _) p.symm⟩
  refine ⟨_,_,_,_,e,f,?_,Skew.leftArm f _,Skew.rightArm e _,Red.confluent e f,?_⟩
  · rintro a (rfl|rfl|rfl)
    · exact label _ .refl
    · exact label _ e
    · exact label _ f
  intro t u v
  obtain ⟨_,p,q,r⟩ := price d u v
  exact Nat.lt_of_le_of_lt (Nat.le_trans (estimate _ _ _ _ _) (c _ p q)) r

#print axioms estimate
#print axioms defeat

end FrontierResearch.Arc

namespace FrontierResearch.PriceFan
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open AffineIterates
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def fan {A : Type} : Nat → T A → T A
  | 0, _ => o
  | n+1, a => o ·ₗ fan n a ·ₗ a

theorem fanSub {A B : Type} (n : Nat) (a : T A) (s : A → T B) :
    sub s (fan n a) = fan n (sub s a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fan, sub, up, o, d, ih]

theorem fanRigid {A : Type} (n : Nat) (a : T A) (ha : Rigid a) :
    Rigid (fan n a) := by
  induction n with
  | zero => exact rigO
  | succ n ih =>
    apply rigidPair
    · exact rigidPair rigO (by simp [absHead, o, d]) ih
    · simp [absHead]
    · exact ha

def B (n : Nat) : Closed := lam (fan n (var none))
def M0 (n : Nat) : Closed := fan n I
def M (n : Nat) : Closed := fan n (M0 n)
def N (n : Nat) : Closed := B n ·ₗ M0 n
def z (n : Nat) : Closed := B n ·ₗ N n
def x (n : Nat) : Closed := fan n (N n)
def y (n : Nat) : Closed := B n ·ₗ M n

theorem parLamAppCases {A : Type} {body : T (Option A)} {m q : T A}
    (hb : Rigid body) (hm : Rigid m) (p : Par (lam body ·ₗ m) q) :
    q = lam body ·ₗ m ∨ q = sub (plug m) body := by
  generalize he : lam body ·ₗ m = s at p
  cases he
  cases p with
  | app p q =>
    cases p with
    | lam p =>
      have ep := hb p
      have eq := hm q
      left
      cases ep
      cases eq
      rfl
  | root p q =>
    have ep := hb p
    have eq := hm q
    right
    cases ep
    cases eq
    rfl

theorem redLamAppCases {A : Type} {body : T (Option A)} {m r : T A}
    (hb : Rigid body) (hm : Rigid m) (hr : Rigid (sub (plug m) body))
    (h : Red (lam body ·ₗ m) r) :
    r = lam body ·ₗ m ∨ r = sub (plug m) body := by
  generalize he : lam body ·ₗ m = s at h
  induction h with
  | refl =>
    cases he
    exact .inl rfl
  | step p q ih =>
    cases he
    rcases parLamAppCases hb hm p with e|e
    · rcases ih e.symm with j|j
      · exact .inl (j.trans e)
      · exact .inr j
    · exact .inr (hr.eq (e ▸ q))

theorem mRigid (n : Nat) : Rigid (M n) :=
  fanRigid n (M0 n) (fanRigid n I (normalRigid rfl))

theorem fanMRigid (n : Nat) : Rigid (fan n (M n)) :=
  fanRigid n (M n) (mRigid n)

theorem yCases {n : Nat} {t : Closed} (h : Red (y n) t) :
    t = y n ∨ t = fan n (M n) := by
  have hb : Rigid (fan n (var none : T (Option Empty))) :=
    fanRigid n (var none : T (Option Empty))
      (normalRigid (by simp [normal]))
  have hr : Rigid (sub (plug (M n)) (fan n (var none))) := by
    rw [fanSub]
    change Rigid (fan n (M n))
    exact fanMRigid n
  have q := redLamAppCases hb (mRigid n) hr (by simpa only [y, B] using h)
  simpa only [y, B, fanSub, sub, plug] using q

theorem xNoY (m : Nat) : ¬ Red (x (m+1)) (y (m+1)) := by
  intro h
  unfold x at h
  obtain ⟨b',q',e,_,_⟩ := headOnly _ _ h
  have eleft := (app.inj e).1
  unfold y B at eleft
  cases eleft

theorem fanSize {A : Type} (n : Nat) (a : T A) :
    bsize (fan n a) = bsize (o : T A) + n *
      (bsize a + bsize (o : T A) + 2) := by
  induction n with
  | zero => simp [fan]
  | succ n ih =>
    simp only [fan, bsize]
    rw [ih, Nat.succ_mul]
    omega

theorem small (n : Nat) (d : 1 ≤ n) :
    bsize (z n) + bsize (x n) + bsize (y n) + 1 ≤ 10 * bsize (M n) := by
  let p := bsize (M0 n)
  have sizeB : bsize (B n) = p := by
    change bsize (fan n (var none : T (Option Empty))) = bsize (fan n (I : Closed))
    rw [fanSize,fanSize]
    rfl
  have sizeN : bsize (N n) = 2*p + 1 := by
    change bsize (B n) + p + 1 = _
    omega
  have sizeM : bsize (M n) = 3 + n * (p + 5) := by
    unfold M
    rw [fanSize]
    change 3 + n * (p + 3 + 2) = _
    rw [Nat.add_assoc]
  have high : p + 5 ≤ n * (p + 5) := Nat.le_mul_of_pos_left _ d
  have sizeX : bsize (x n) ≤ 2 * bsize (M n) := by
    unfold x
    rw [fanSize,sizeN,sizeM]
    change 3 + n * (2*p + 1 + 3 + 2) ≤ _
    have w := Nat.mul_le_mul_left n (show 2*p + 1 + 3 + 2 ≤ 2*(p+5) by omega)
    rw [Nat.mul_left_comm] at w
    omega
  change bsize (B n) + bsize (N n) + 1 + bsize (x n) +
      (bsize (B n) + bsize (M n) + 1) + 1 ≤ _
  omega

theorem large (k : Nat) : Arc.Big k := by
  let n := k * 10 + 1
  have b (a : Closed) : Red (B n ·ₗ a) (fan n a) := by
    apply Red.step (.root (.refl _) (.refl _))
    rw [fanSub]
    exact .refl
  refine ⟨z n,x n,y n,b _,Red.app .refl (b _),?_⟩
  intro t l r
  rcases yCases r with e|e
  · exact (xNoY (k * 10) (e ▸ l)).elim
  rw [e,fanSize,Nat.add_assoc (bsize (M n))]
  have a := Nat.mul_le_mul_left k (small n (by unfold n;omega))
  rw [←Nat.mul_assoc] at a
  exact Nat.le_trans a (Nat.le_trans
    (Nat.mul_le_mul (show k*10 ≤ n by unfold n;omega) (Nat.le_add_right _ _))
    (Nat.le_add_left _ _))

theorem unbounded {h : Closed} (d : CurryRow.Chooses h) (n : Nat) : Arc.LargeGap h n :=
  Arc.defeat d n (large _)

theorem fails {h : Closed} (d : CurryRow.Chooses h) :
    ∃ z x y : Closed, Beta (h ·ₗ fresh z) z ∧ Twin.Always x ∧ Twin.Always y ∧
      CurryRow.Hit h z x ∧ CurryRow.Hit h z y ∧ ¬ Twin.Sync z x y := by
  obtain ⟨z,x,y,r,_,_,e,l,g,_,f⟩ := unbounded d 1
  have a := e x (.inr (.inl rfl))
  have b := e y (.inr (.inr rfl))
  refine ⟨_,_,_,(e z (.inl rfl)).1,a.2.1,b.2.1,a.2.2.1,b.2.2.1,?_⟩
  intro p
  obtain ⟨_,u,v,t⟩ := p b.2.2.2 a.2.2.2 l g
  have m := f _ u v
  omega

#print axioms large
#print axioms unbounded
#print axioms fails

end FrontierResearch.PriceFan
```
