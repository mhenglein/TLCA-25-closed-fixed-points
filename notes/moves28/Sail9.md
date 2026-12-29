# Selecting a fixed value at each row · Lean input

29 December 2026 · [Reproduction](selector-replay.md)

[Proof](selector.md). This is the appended fragment. The runner prepends [Fresh12](Fresh12.md). Inspect common, uniqueRow, intersection, pieces, readRows, uniqueTag, couriers, many and selectors. Full input SHA-256 `50287201ec29a3ebd69f2c339fcbf94a032668c5450374504082ab81d4c3ccd5`.

SHA-256 `7f2f368389cc7e2997efb05edaf7facda3732c293366541397f23ac1608fb638`

```lean
namespace FrontierResearch.CurryRow
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Injective (box boxCongr fst fstBox project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {p q r x y z u v t w a b f : Closed}

def sel (h z : Closed) : Closed :=
  lam (wrap (ren some z) (ren some h ·ₗ var none))

def Chooses (h : Closed) := ∀ f : Closed, Fixed f (h ·ₗ f)
def Hit (h z y : Closed) := Beta (h ·ₗ wrap z y) y

theorem selAt (h z x : Closed) : Beta (sel h z ·ₗ x) (wrap z (h ·ₗ x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,cancel,sub,cancel]
  exact .refl

theorem chosen (d : Fixed (sel f z) x) : Beta x (wrap z (f ·ₗ x)) :=
  d.symm.trans (selAt _ _ _)

theorem atSelf (k : Chooses f) (b : Hit f z y) : Fixed (fresh z) y := by
  have d := k (wrap z y)
  have w : Fixed (wrap z y) y :=
    (Beta.app .refl b.symm).trans (d.trans b)
  apply Beta.trans Beta.root
  rw [layerSub,cancel]
  exact (wrapAt z y y).symm.trans w

theorem criterion : Fixed (sel f z) x ↔ ∃ y, Hit f z y ∧ Beta x (wrap z y) := by
  constructor
  · intro d
    exact ⟨_,Beta.app .refl (chosen d).symm,chosen d⟩
  · rintro ⟨y,h,p⟩
    apply (selAt _ _ _).trans
    apply Beta.trans _ p.symm
    exact (wrapKernel _ _ _).mpr ((Beta.app .refl p).trans h)

theorem special (h : Beta (f ·ₗ fresh z) z) : Fixed (sel f z) (fresh z) := by
  apply (selAt _ _ _).trans
  apply ((wrapKernel z _ _).mpr h).trans
  exact .lam (.app .refl (link _ _).symm)

theorem equal (h : Fixed (sel f z) x) (g : Fixed (sel f z) y) :
    Beta x y ↔ Beta (f ·ₗ x) (f ·ₗ y) := by
  constructor
  · exact Beta.app .refl
  · intro e
    exact (chosen h).trans (((wrapKernel _ _ _).mpr e).trans (chosen g).symm)

theorem pull (d : Hit f z y) : Fixed (sel f z) (wrap z y) :=
  criterion.mpr ⟨y,d,.refl⟩

theorem pullAt (k : Chooses f) (b : Fixed (sel f z) x) :
    Fixed (fresh z) (f ·ₗ x) :=
  atSelf k (Beta.app .refl (chosen b).symm)

def curr : Closed := lam (point (var none))

theorem pointSub (f : T A) (s : A → T B) : sub s (point f) = point (sub s f) := by
  simp only [point,delta,sub,up,BohmSeed.shift]

theorem currAt (f : Closed) : Beta (curr ·ₗ f) (point f) := by
  apply Beta.trans Beta.root
  rw [pointSub]
  exact .refl

theorem currOk : Chooses curr := by
  intro f
  exact (Beta.app .refl (currAt f)).trans ((pointFixed _).trans (currAt f).symm)

def half (z x : T A) :=
  lam (layer (ren some z) (var none ·ₗ var none) (ren some x))

def choose (z x : T A) := half z x ·ₗ half z x

theorem halfSub (z x : T A) (s : A → T B) :
    sub s (half z x) = half (sub s z) (sub s x) := by
  simp only [half,sub,layerSub,BohmSeed.shift,up]

theorem chooseSub (z x : T A) (s : A → T B) :
    sub s (choose z x) = choose (sub s z) (sub s x) := by
  simp only [choose,sub,halfSub]

theorem halfAt (z x t : T A) : Head (half z x ·ₗ t) (layer z (t ·ₗ t) x) := by
  have k : Head (half z x ·ₗ t)
      (sub (plug t) (layer (ren some z) (var none ·ₗ var none) (ren some x))) := .root
  rw [layerSub,cancel,cancel] at k
  exact k

theorem exposeChoice (z x : T A) : Head (choose z x) (layer z (choose z x) x) :=
  halfAt _ _ _

theorem currWrap (z x : Closed) : Beta (curr ·ₗ wrap z x) (choose z x) := by
  apply (currAt _).trans
  have q : Beta (delta (wrap z x)) (half z x) := by
    apply Beta.lam
    have e : ren some (wrap z x) = wrap (ren some z) (ren some x) := by
      simpa only [BohmSeed.renAsSub] using wrapSub z x (fun a => var (some a))
    rw [e]
    exact wrapAt _ _ _
  exact .app q q

#print axioms criterion
#print axioms pullAt
#print axioms currOk
#print axioms currWrap


theorem freshEq (z x : T A) : Beta (fresh z ·ₗ x) (layer z x x) := by
  apply Beta.trans Beta.root
  rw [layerSub,cancel]
  exact .refl

theorem atPoint (h : Chooses f) (z x : Closed) :
    Beta (f ·ₗ wrap z x) (layer z (f ·ₗ wrap z x) x) :=
  (h _).symm.trans (wrapAt _ _ _)

def row (f z x : Closed) := f ·ₗ wrap z x

theorem atZ (h : Beta (f ·ₗ fresh z) z) : Beta (row f z z) z := by
  have b : Beta (wrap z z) (fresh z) := .lam (.app .refl (link _ _).symm)
  exact (Beta.app .refl b).trans h

theorem see (p : Fixed (wrap z x) t) (q : Fixed (wrap z y) t) :
    Beta x y ∨ Beta x t ∨ Beta x z := by
  have b := peelLast (((wrapAt _ _ _).symm.trans p).trans (q.symm.trans (wrapAt _ _ _)))
  rw [ringClosed,ringClosed] at b
  obtain ⟨_,l,h⟩ := churchRosser.mp b
  obtain ⟨u,v,d,e,g,_⟩ := closedTwoListLook _ _ _ _ _ l h
  have s := e.sound.trans g.sound.symm
  rcases d with rfl|a
  · exact .inl s
  exact .inr ((listed _ _ _ a).imp (s.trans ·) (s.trans ·))

theorem common (p : Fixed (wrap z x) t) (q : Fixed (wrap z y) t) :
    Beta x y ∨ (Beta x z ∧ Beta y t) ∨ (Beta x t ∧ Beta y z) := by
  rcases see p q with a|a|a <;> rcases see q p with b|b|b
  all_goals first | exact .inl a | exact .inl b.symm | exact .inl (a.trans b.symm) |
                  exact .inr (.inl ⟨a,b⟩) | exact .inr (.inr ⟨a,b⟩)

theorem rowCongr (f z : Closed) (d : Beta x y) :
    Beta (row f z x) (row f z y) := .app .refl ((wrapKernel _ _ _).mpr d)

theorem uniqueRow (k : Chooses f) (h : Beta (f ·ₗ fresh z) z) (x y : Closed) :
    Beta (row f z x) (row f z y) ↔ Beta x y := by
  constructor
  · intro e
    have d : Fixed (wrap z y) (row f z x) :=
      (Beta.app .refl e).trans ((k _).trans e.symm)
    rcases common (k (wrap z x)) d with s|⟨a,b⟩|⟨a,b⟩
    · exact s
    · have j := (rowCongr f z a).trans (atZ h)
      exact a.trans (b.trans j).symm
    · exact (a.trans (e.trans ((rowCongr f z b).trans (atZ h)))).trans b.symm
  exact rowCongr _ _

theorem atP (p : Fixed (fresh z) t) : Fixed (wrap z t) t :=
  (wrapAt _ _ _).trans ((freshEq _ _).symm.trans p)

theorem selected (k : Chooses f) (h : Beta (f ·ₗ fresh z) z) (x : Closed) :
    Fixed (fresh z) (row f z x) ↔ Hit f z x := by
  constructor
  · intro d
    rcases common (k (wrap z x)) (atP d) with s|⟨u,_⟩|⟨s,_⟩
    · exact s.symm
    · exact (rowCongr f z u).trans ((atZ h).trans u.symm)
    · exact s.symm
  · intro s
    exact (Beta.app .refl s).trans ((atSelf k s).trans s.symm)

theorem intersection (k : Chooses f) (h : Beta (f ·ₗ fresh z) z) (y : Closed) :
    Hit f z y ↔ Fixed (fresh z) y ∧ ∃ x, Beta (row f z x) y := by
  constructor
  · exact fun a => ⟨atSelf k a,_,a⟩
  rintro ⟨q,x,d⟩
  have p := (selected k h x).mp ((Beta.app .refl d).trans (q.trans d.symm))
  exact (rowCongr f z (d.symm.trans p)).trans d

#print axioms common
#print axioms uniqueRow
#print axioms selected
#print axioms intersection


def field (b : Bool) (z v : T A) := if b then v else z
def task (b : Bool) (z p t : T A) :=
  choose (field b z (p ·ₗ p ·ₗ t)) (p ·ₗ p ·ₗ t)
def waitFor (b : Bool) (z p : T A) := lam (task b (ren some z) (ren some p) (var none))
def roller (b : Bool) (z : T A) := lam (waitFor b (ren some z) (var none))
def ride (b : Bool) (z t : T A) := roller b z ·ₗ roller b z ·ₗ t

theorem taskSub (b : Bool) (z p t : T A) (s : A → T B) :
    sub s (task b z p t) = task b (sub s z) (sub s p) (sub s t) := by
  cases b <;> simp only [task,field,Bool.false_eq_true,if_false,if_true,chooseSub,sub]

theorem waitSub (b : Bool) (z p : T A) (s : A → T B) :
    sub s (waitFor b z p) = waitFor b (sub s z) (sub s p) := by
  simp only [waitFor,sub,taskSub,BohmSeed.shift,up]

theorem rollerSub (b : Bool) (z : T A) (s : A → T B) :
    sub s (roller b z) = roller b (sub s z) := by
  simp only [roller,sub,waitSub,BohmSeed.shift,up]

theorem rideSub (b : Bool) (z t : T A) (s : A → T B) :
    sub s (ride b z t) = ride b (sub s z) (sub s t) := by
  simp only [ride,sub,rollerSub]

theorem rideStep (b : Bool) (z : T A) :
    Head (roller b z ·ₗ roller b z) (waitFor b z (roller b z)) := by
  have t : Head (roller b z ·ₗ roller b z)
    (sub (plug (roller b z)) (waitFor b (ren some z) (var none))) := .root
  rw [waitSub,cancel] at t
  exact t

theorem chooseStep (b : Bool) (z x : T A) :
    Head (waitFor b z (roller b z) ·ₗ x)
      (choose (field b z (ride b z x)) (ride b z x)) := by
  have t : Head (waitFor b z (roller b z) ·ₗ x)
    (sub (plug x) (task b (ren some z) (ren some (roller b z)) (var none))) := .root
  rw [taskSub,cancel,cancel] at t
  exact t

theorem ridePath (b : Bool) (z t : T A) :
    WeakHead.Path (ride b z t) (choose (field b z (ride b z t)) (ride b z t)) :=
  .step (.left (rideStep _ _)) (.step (chooseStep _ _ _) .refl)

def pin : Closed := ride true I I
def pick (t : Closed) := ride false pin (box I t)
def test := sel curr pin

theorem pinStart : WeakHead.Path pin (choose pin pin) := ridePath true I I
theorem pickStart (t : Closed) : WeakHead.Path (pick t) (choose pin (pick t)) :=
  ridePath false _ _

theorem pinEq : Beta (curr ·ₗ fresh pin) pin := by
  have b : Beta (wrap pin pin) (fresh pin) := .lam (.app .refl (link _ _).symm)
  exact (Beta.app .refl b.symm).trans ((currWrap _ _).trans pinStart.red.sound.symm)

theorem pickEq (t : Closed) : Hit curr pin (pick t) :=
  (currWrap _ _).trans (pickStart t).red.sound.symm

theorem picks (t : Closed) : Fixed test (wrap pin (pick t)) := pull (pickEq t)
theorem mainPin : Fixed test (fresh pin) := special pinEq

theorem choiceCongr (x y : Closed) : Beta (choose pin x) (choose pin y) ↔ Beta x y := by
  have a := currWrap pin x
  have b := currWrap pin y
  constructor
  · intro s
    exact (uniqueRow currOk pinEq _ _).mp (a.trans (s.trans b.symm))
  · intro s
    exact a.symm.trans ((rowCongr curr pin s).trans b)

#print axioms mainPin
#print axioms picks
#print axioms choiceCongr


theorem peelMark {a b x y : Closed} (e : Beta (o ·ₗ a ·ₗ x) (o ·ₗ b ·ₗ y)) :
    Beta a b := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,u,m,_⟩ := headOnly _ _ l
  obtain ⟨_,_,v,n,_⟩ := headOnly _ _ r
  rw [(app.inj (app.inj (u.symm.trans v)).1).2] at m
  exact m.sound.trans n.sound.symm

def Tall (u : Closed) := ∃ x y, Beta u (o ·ₗ x ·ₗ y)

theorem tallChoice (z x : Closed) : Tall (choose z x) :=
  ⟨_,_,(exposeChoice _ _).par.sound⟩

theorem tallNe (q : Tall u) : ¬ Beta u o := by
  rintro h
  obtain ⟨_,_,d⟩ := q
  obtain ⟨_,l,r⟩ := churchRosser.mp (d.symm.trans h)
  obtain ⟨_,_,k,_,_⟩ := headOnly _ _ l
  cases (Rigid.eq rigO r).symm.trans k

theorem tallShort (q : Tall u) : ¬ Beta u (o ·ₗ o) := by
  intro h
  obtain ⟨_,_,d⟩ := q
  obtain ⟨_,l,r⟩ := churchRosser.mp (d.symm.trans h)
  obtain ⟨_,_,k,_,_⟩ := headOnly _ _ l
  have t : Rigid (o ·ₗ o : Closed) := by
    intro v f
    cases f with
    | app a b => rw [rigO a,rigO b]
  cases (Rigid.eq t r).symm.trans k

theorem Iapart : ¬ Beta (I : Closed) o := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,d,_⟩ := binder l
  cases (Rigid.eq rigO r).symm.trans d

theorem twiceApart : ¬ Beta (I ·ₗ I : Closed) (o ·ₗ o) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp ((identAt I).symm.trans e)
  obtain ⟨_,d,_⟩ := binder l
  have t : Rigid (o ·ₗ o : Closed) := by
    intro v f
    cases f with
    | app a b => rw [rigO a,rigO b]
  cases (Rigid.eq t r).symm.trans d

def Clear (f : Closed) := ¬ Beta (f ·ₗ I) (f ·ₗ o) ∧ ¬ Beta (f ·ₗ o) o

theorem clearVia (h : Beta f p) (e : Clear p) : Clear f := by
  constructor
  · intro d
    exact e.1 ((Beta.app h.symm .refl).trans (d.trans (Beta.app h .refl)))
  · intro d
    exact e.2 ((Beta.app h.symm .refl).trans d)

theorem halfClear (z x : Closed) : Clear (half z x) := by
  constructor
  · intro h
    exact twiceApart (peelMark (((halfAt z x I).par.sound.symm.trans h).trans
      (halfAt z x o).par.sound))
  · intro h
    exact tallNe (u := half z x ·ₗ o) ⟨_,_,(halfAt z x o).par.sound⟩ h

theorem headClear (t : Closed) : Clear (o ·ₗ t) :=
  ⟨fun h => Iapart (peelLast h),tallNe ⟨_,_,.refl⟩⟩

def safe (x r : Closed) := ∀ {f t}, r = f ·ₗ t → Clear f ∨ Beta t (box I x)

theorem clearEndpoint (l : Red (pick x) r) : safe x r := by
  intro f t d
  cases d
  rcases beforeRoot (.step (rideStep false pin) .refl)
      (chooseStep false pin (box I x)) l with ⟨p,_,u,_,d⟩|u
  · cases (app.inj u).2
    exact .inr d.sound.symm
  rcases Shorten.expose (exposeChoice _ _) u with b|b
  · cases b with
    | app c _ => exact .inl (clearVia c.red.sound.symm (halfClear _ _))
  obtain ⟨_,_,k,_,_⟩ := headOnly _ _ b
  cases (app.inj k).1
  exact .inl (headClear _)

#print axioms clearEndpoint


theorem pairNeI (t : Closed) : ¬ Beta (box I t) I := by
  intro h
  have v := ((fstBox I t).symm.trans (Beta.app h .refl)).trans (identAt K)
  have e := (identAt o).symm.trans ((Beta.app v .refl).trans (Beta.root (n := o)))
  obtain ⟨_,l,g⟩ := churchRosser.mp e
  obtain ⟨_,d,_⟩ := binder g
  cases (Rigid.eq rigO l).symm.trans d

theorem pairNeTall (h : Tall u) (t : Closed) : ¬ Beta (box I t) u := by
  intro q
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,l,g⟩ := churchRosser.mp (q.trans a)
  obtain ⟨_,d,_⟩ := binder l
  obtain ⟨_,_,b,_,_⟩ := headOnly _ _ g
  cases d.symm.trans b

theorem pinTall : Tall pin := by
  obtain ⟨_,_,b⟩ := tallChoice pin pin
  exact ⟨_,_,pinStart.red.sound.trans b⟩

theorem badId (d : Clear p) (e : Beta p I) : False :=
  d.2 ((Beta.app e .refl).trans (identAt _))

theorem badHold (d : Clear p) (e : Beta p (hold z)) : False :=
  d.1 (((Beta.app e .refl).trans (constApply z I)).trans
    ((Beta.app e .refl).trans (constApply z o)).symm)

theorem clean (h : Red (pick x) r) (d : ¬ Beta (box I x) t) (u : Red (I ·ₗ t) r) :
    Red t r := by
  have a : Head (I ·ₗ t) t := .root
  rcases Shorten.expose a u with k|k
  · cases k with
    | app f g =>
      rcases clearEndpoint h rfl with e|e
      · exact (badId e f.red.sound.symm).elim
      exact (d (e.symm.trans g.sound.symm)).elim
  exact k

theorem cleanHold (h : Red (pick x) r) (d : ¬ Beta (box I x) t)
    (u : Red (hold z ·ₗ t) r) : Red z r := by
  have a : Head (hold z ·ₗ t) (sub (plug t) (ren some z)) := .root
  rw [cancel] at a
  rcases Shorten.expose a u with k|k
  · cases k with
    | app f g =>
      rcases clearEndpoint h rfl with e|e
      · exact (badHold e f.red.sound.symm).elim
      exact (d (e.symm.trans g.sound.symm)).elim
  exact k

theorem atIndex (z a : Closed) (k : Nat) : Beta (Stages.index (paper z a) k) a := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact (identAt _).trans ih

theorem peelLiteral (h : Red (pick x) r) (d : ¬ Beta (box I x) a)
    (l : Select.Literal (paper pin a) v) (g : Red v r) :
    Red a r ∨ Red pin r := by
  obtain ⟨k,rfl|rfl⟩ := l
  · left
    rw [Stage.entry,Select.indexLift] at g
    change Red (closedIn I ·ₗ closedIn (Stages.index (paper pin a) k)) r at g
    rw [closedSelf,closedSelf] at g
    have e := clean h (fun u => d (u.trans (atIndex pin a k))) g
    clear g
    induction k with
    | zero => exact e
    | succ k ih => exact ih (clean h (fun u => d (u.trans (atIndex pin a k))) e)
  · right
    rw [Stage.twice,Select.indexLift] at g
    change Red (closedIn I ·ₗ (closedIn (hold pin) ·ₗ
      closedIn (Stages.index (paper pin a) k))) r at g
    rw [closedSelf,closedSelf,closedSelf] at g
    have s := clean h (fun u => pairNeTall pinTall _ (u.trans (constApply _ _))) g
    exact cleanHold h (fun u => d (u.trans (atIndex _ _ _))) s

#print axioms pairNeI
#print axioms peelLiteral


inductive Shape : Closed → Closed → Prop where
  | start : Shape I pin
  | tagged (x : Closed) : Shape (box I x) (pick x)

theorem movesOn (d : Shape t y) : Red y (choose pin y) := by
  cases d with
  | start => exact pinStart.red
  | tagged x => exact (pickStart x).red

def AtLast (t r : Closed) :=
  ∃ h u m, r = h ·ₗ u ∧ Red t u ∧ Tall m ∧ Signal h m

def AtHalf (y r : Closed) :=
  ∃ h u, r = h ·ₗ u ∧ Red (half pin y) h

def Out (y r : Closed) :=
  ∃ b p, r = o ·ₗ b ·ₗ p ∧ Red (ring pin (choose pin y) y) p

theorem reach (b : Bool) (z t : Closed) (v : Red (ride b z t) r) :
    AtLast t r ∨ Red (choose (field b z (ride b z t)) (ride b z t)) r := by
  rcases beforeRoot (.step (rideStep b z) .refl)
      (chooseStep b z t) v with ⟨_,_,u,h,d⟩|u
  · have l := ridePath b z (o : Closed)
    exact .inl ⟨_,_,_,u,d,tallChoice _ _,
      signalMap h ⟨_,l.red.sound.trans (exposeChoice _ _).par.sound⟩⟩
  exact .inr u

theorem pieces (g : Shape t y) (l : Red y r) : AtLast t r ∨ AtHalf y r ∨ Out y r := by
  have v : AtLast t r ∨ Red (choose pin y) r := by
    cases g with
    | start => exact reach true I I l
    | tagged k => exact reach false pin (box I k) l
  rcases v with v|v
  · exact .inl v
  rcases Shorten.expose (exposeChoice _ _) v with a|a
  · cases a with
    | app f _ => exact .inr (.inl ⟨_,_,rfl,f.red⟩)
  obtain ⟨_,_,k,_,u⟩ := headOnly _ _ a
  exact .inr (.inr ⟨_,_,k,u⟩)

theorem bothLast (m : AtLast t r) (n : AtLast w r) : Beta t w := by
  obtain ⟨_,_,_,rfl,d,_⟩ := m
  obtain ⟨_,_,_,e,f,_⟩ := n
  cases (app.inj e).2
  exact d.sound.trans f.sound.symm

theorem lastHalf (m : AtLast t r) (n : AtHalf y r) : False := by
  obtain ⟨_,_,_,rfl,_,a,⟨_,v⟩⟩ := m
  obtain ⟨_,_,e,h⟩ := n
  cases (app.inj e).1
  have u := (Beta.app h.sound.symm .refl).trans (halfAt pin y o).par.sound
  exact tallShort a (peelMark (v.symm.trans u))

theorem lastOut (m : AtLast t r) (n : Out y r) : False := by
  obtain ⟨_,_,_,rfl,_,_,f⟩ := m
  obtain ⟨b,_,e,_⟩ := n
  exact noPending f b (app.inj e).1

theorem halfOut (m : AtHalf x r) (n : Out y r) : False := by
  obtain ⟨_,_,rfl,h⟩ := m
  obtain ⟨_,_,e,_⟩ := n
  obtain ⟨_,q,_⟩ := binder h
  cases q.symm.trans (app.inj e).1

theorem halfRead (h : Red (half pin y) r) : Red (layer pin (I ·ₗ I) y) (atI r) := by
  obtain ⟨b,rfl,u⟩ := binder h
  have k := Probes.subRed (plug (I : Closed)) u
  rw [layerSub,cancel,cancel] at k
  exact k

#print axioms pieces
#print axioms halfRead


def Falls (x y r : Closed) := Drop (pick x) y r ∨ Drop (pick x) pin r

theorem readRows (h : ¬ Beta (box I x) b)
    (l : Red (ring pin a (pick x)) p) (m : Red (ring pin b y) p)
    (sm : bsize p < bsize r)
    (k : ∀ {w}, Red (pick x) w → Red b w → Red y w) : Falls x y r := by
  rw [ringClosed] at l m
  obtain ⟨v,u,d,e,f,lt⟩ := closedTwoListLook _ _ _ _ _ l m
  have t := Nat.lt_trans lt sm
  rcases d with rfl|g
  · exact .inl ⟨_,e,f,t⟩
  rcases peelLiteral e h g f with w|w
  · exact .inl ⟨_,e,k e w,t⟩
  exact .inr ⟨_,e,w,t⟩

theorem deepOut (g : Shape t y) (m : Out (pick x) r) (n : Out y r) : Falls x y r := by
  obtain ⟨_,_,rfl,u⟩ := m
  obtain ⟨_,_,e,v⟩ := n
  cases (app.inj e).2
  exact readRows (pairNeTall (tallChoice pin y) x) u v (by rw [bsize]; omega)
    (fun _ q => (movesOn g).trans q)

theorem deepHalf (m : AtHalf (pick x) r) (n : AtHalf y r) : Falls x y r := by
  obtain ⟨h,t,rfl,u⟩ := m
  obtain ⟨_,_,e,v⟩ := n
  cases (app.inj e).1
  obtain ⟨_,p,g,_,l⟩ := headOnly _ _ (halfRead u)
  obtain ⟨_,_,b,_,s⟩ := headOnly _ _ (halfRead v)
  cases (app.inj (g.symm.trans b)).2
  have d : bsize p < bsize (h ·ₗ t) := by
    have w := atISize h
    rw [g,bsize] at w
    rw [bsize]
    omega
  apply readRows (fun u => pairNeI x (u.trans (identAt I))) l s d
  intro w a b
  have i : Beta (pick x) I := a.sound.trans (b.sound.symm.trans (identAt _))
  have g : Tall (pick x) := by
    obtain ⟨_,_,e⟩ := tallChoice pin (pick x)
    exact ⟨_,_,(pickStart x).red.sound.trans e⟩
  obtain ⟨_,_,q⟩ := g
  obtain ⟨_,l',r'⟩ := churchRosser.mp (q.symm.trans i)
  obtain ⟨_,_,k,_,_⟩ := headOnly _ _ l'
  obtain ⟨_,w',_⟩ := binder r'
  cases k.symm.trans w'

theorem split (g : Shape t y) (u : Red (pick x) r) (v : Red y r) :
    Beta (box I x) t ∨ Falls x y r := by
  rcases pieces (.tagged x) u with m|m|m <;> rcases pieces g v with n|n|n
  · exact .inl (bothLast m n)
  · exact (lastHalf m n).elim
  · exact (lastOut m n).elim
  · exact (lastHalf n m).elim
  · exact .inr (deepHalf m n)
  · exact (halfOut m n).elim
  · exact (lastOut n m).elim
  · exact (halfOut n m).elim
  · exact .inr (deepOut g m n)

theorem uniqueTag {t y r : Closed} (g : Shape t y) (u : Red (pick x) r) (v : Red y r) :
    Beta (box I x) t := by
  rcases split g u v with a|⟨w,p,q,lt⟩|⟨w,p,q,lt⟩
  · exact a
  · exact uniqueTag g p q
  exact (pairNeI _ (uniqueTag .start p q)).elim
termination_by bsize r
decreasing_by all_goals exact lt

theorem away (x : Closed) : ¬ Beta (pick x) pin := by
  intro h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact pairNeI _ (uniqueTag .start l r)

theorem different (x y : Closed) (d : Beta (pick x) (pick y)) : Beta x y := by
  obtain ⟨_,l,r⟩ := churchRosser.mp d
  exact (project (uniqueTag (.tagged y) l r)).2

#print axioms deepHalf
#print axioms split
#print axioms away
#print axioms different


def courier : Closed := lam (wrap (ren some pin) (ride false (ren some pin) (box I (var none))))

theorem courierAt (x : Closed) : Beta (courier ·ₗ x) (wrap pin (pick x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,cancel,rideSub,cancel,Injective.subBox]
  exact .refl

theorem couriers (x y : Closed) :
    Fixed test (courier ·ₗ x) ∧ ¬ Beta (courier ·ₗ x) (fresh pin) ∧
    (Beta (courier ·ₗ x) (courier ·ₗ y) ↔ Beta x y) := by
  constructor
  · have h := courierAt x
    exact (Beta.app .refl h).trans ((picks x).trans h.symm)
  constructor
  · intro h
    have d : Beta (wrap pin pin) (fresh pin) := .lam (.app .refl (link _ _).symm)
    exact away x ((wrapKernel _ _ _).mp (((courierAt x).symm.trans h).trans d.symm))
  constructor
  · intro h
    exact different x y ((wrapKernel _ _ _).mp
      (((courierAt x).symm.trans h).trans (courierAt y)))
  · exact Beta.app .refl

theorem many : Infinite test :=
  ⟨fun i => courier ·ₗ witness i,
    fun _ => (couriers _ I).1,
    fun i j h => witnessDistinct i j ((couriers _ _).2.2.mp h)⟩

theorem selectors (k : Chooses f) (h : Beta (f ·ₗ fresh z) z) :
    Fixed (sel f z) (fresh z) ∧
    (∀ x y, Beta (row f z x) (row f z y) ↔ Beta x y) ∧
    (∀ x, Fixed (fresh z) (row f z x) ↔ Hit f z x) ∧
    (∀ y, Hit f z y ↔ Fixed (fresh z) y ∧ ∃ x, Beta (row f z x) y) ∧
    (∀ x, Fixed (sel f z) x ↔ ∃ y, Hit f z y ∧ Beta x (wrap z y)) :=
  ⟨special h,uniqueRow k h,selected k h,intersection k h,fun _ => criterion⟩

#print axioms courierAt
#print axioms couriers
#print axioms many
#print axioms selectors

end FrontierResearch.CurryRow
```
