# Which anchors do selectors choose? · Lean input

29 December 2026 · [Reproduction](nest-replay.md)

[Proof](nest.md). This is the appended fragment. First reconstruct the [Gap2](Gap2.md) input. Inspect unlock, CoveredBy, descend, apart, stable, member, selectors, generic, missing and allSelections. Full input SHA-256 `ca522917771b9bb6f2eb0522a84cc5b01e8b9f28896179e956d0df53219c7a16`.

SHA-256 `3376694d472cfb331f950992bdff7ce8ef5fea904abffc18ae8143bb51e45603`

```lean
namespace FrontierResearch.Nest
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f fill Stream streamStep Checks alternative liftPacket varArg signalSwap
  packetSub liftOne notSingle stopId beginStream beginFill beginAt noTallLam)
open CurryRow (Chooses Tall)
open Injective (box project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h g u v x y a b r z t : Closed} {m n l p q : Body}

def lid (p q : Body) : Closed := lam (o ·ₗ p ·ₗ q)

theorem denied (d : Red (m ·ₗ n) (f ·ₗ l))
    (tag : Beta (fill (lid p q) n) (box o x))
    (check : Checks (fill (lid p q) m)) : False := by
  obtain ⟨w,u⟩ := liftPacket (x := lid p q) .abs tag
  obtain ⟨a,k,b⟩ := Red.confluent (Red.app .refl u) d
  obtain ⟨_,rfl,_⟩ := varArg b
  obtain ⟨_,d⟩ := signalSwap _ _ alternative k
  have r := Probes.subRed (plug (lid p q)) d
  rw [sub,packetSub,sub] at r
  have e : Beta (lid p q ·ₗ _) I := r.sound.symm.trans (check _)
  exact noTallLam ⟨_,_,Beta.root⟩ e

def Forced (p q : Body) (r : Closed) :=
  ∀ {l b n : Body}, Red (l ·ₗ b) (f ·ₗ n) → Below (fill (lid p q) (l ·ₗ b)) r → False

theorem pass (path : WeakHead.Path m l) (tail : Red l (f ·ₗ n))
    (safe : Forced p q r) (d : Red (fill (lid p q) m) r) :
    Red (fill (lid p q) l) r := by
  induction path with
  | refl => exact d
  | step a k ih =>
    rcases Shorten.expose (Canonical.headSub a (plug (lid p q))) d with u|u
    · have h := Red.step a.par (k.red.trans tail)
      cases a <;> exact (safe h u).elim
    exact ih tail u

theorem unlock (path : WeakHead.Path m (f ·ₗ n)) (safe : Forced p q r)
    (d : Red (fill (lid p q) m) r) :
    Red (o ·ₗ fill (fill (lid p q) n) p ·ₗ fill (fill (lid p q) n) q) r := by
  have h := pass path .refl safe d
  have a : Head (lid p q ·ₗ fill (lid p q) n)
      (o ·ₗ fill (fill (lid p q) n) p ·ₗ fill (fill (lid p q) n) q) := .root
  rcases Shorten.expose a h with e|e
  · exact (safe (l := f) (b := n) .refl e).elim
  exact e

theorem early (k : Checks u) (tag : Beta v (box o x)) (p q : Body) :
    Forced p q (u ·ₗ v) := by
  intro l b n h d
  change Below (fill (lid p q) l ·ₗ fill (lid p q) b) (u ·ₗ v) at d
  cases d with
  | app e g => exact denied h (g.sound.trans tag) fun w =>
      (Beta.app e.red.sound .refl).trans (k w)

theorem late (p q : Body) (a b : Closed) : Forced p q (o ·ₗ a ·ₗ b) := by
  intro l c n h d
  change Below (fill (lid p q) l ·ₗ fill (lid p q) c) (o ·ₗ a ·ₗ b) at d
  cases d with
  | app e _ =>
    obtain ⟨q',g⟩ := liftOne (x := lid p q) .abs e.red
    have i := (Probes.subRed (plug (o : Closed)) ((Red.app g (Red.refl (m := c))))).sound
    have j := (Probes.subRed (plug (o : Closed)) h).sound
    exact notSingle ⟨_,_,i⟩ j

#print axioms unlock
#print axioms early
#print axioms late


def Tied (D : Closed → Prop) (q : Body) (v : Closed) :=
  ∃ z a x : Closed, D z ∧ D a ∧ D x ∧ Red (ring z a x) (fill v q)

def CoveredBy (D : Closed → Prop) (y : Closed) :=
  ∃ m p q : Body, Stream m ∧ Red (fill (lid p q) m) y ∧
    ∀ n, Stream n → Tied D q (fill (lid p q) n)

def Stable (D : Closed → Prop) := ∀ y, D y → CoveredBy D y

variable {D : Closed → Prop} {j0 : Bool} {z0 : Closed}

theorem tall (d : CoveredBy D y) : Tall y := by
  obtain ⟨m,p,q,k,u,_⟩ := d
  obtain ⟨n,l,_⟩ := streamStep k
  have t := Probes.subRed (plug (lid p q)) l.red
  exact ⟨_,_,u.sound.symm.trans (t.sound.trans Beta.root)⟩

theorem cannot (d : CoveredBy D y) (l : Arc.Before x r) (j : Red y r) : False := by
  obtain ⟨m,p,q,k,u,_⟩ := d
  obtain ⟨_,_,rfl,i,g⟩ := l
  obtain ⟨_,v,_⟩ := streamStep k
  have e := unlock v (early i g.sound.symm _ _) (u.trans j)
  obtain ⟨_,_,h,_,_⟩ := headOnly _ _ e
  cases (app.inj h).1
  exact stopId i .refl

theorem readTail (d : CoveredBy D y) (j : Red y (o ·ₗ a ·ₗ b)) :
    ∃ z c x : Closed, D z ∧ D c ∧ D x ∧ Red (ring z c x) b := by
  obtain ⟨m,p,q,k,u,t⟩ := d
  obtain ⟨_,v,g⟩ := streamStep k
  have e := unlock v (late _ _ _ _) (u.trans j)
  obtain ⟨_,_,h,_,l⟩ := headOnly _ _ e
  cases (app.inj h).2
  obtain ⟨_,_,_,i,f,w,c⟩ := t _ g
  exact ⟨_,_,_,i,f,w,c.trans l⟩

theorem descend (d : Stable D) (f : D y) (l : Red (Arc.give j0 z0 h x) r) (j : Red y r) :
    ∃ a : Closed, D a ∧ Drop (Arc.give j0 z0 h x) a r := by
  rcases Arc.parts l with g|⟨_,_,_,rfl,u,g⟩
  · exact (cannot (d _ f) g j).elim
  have w := j.trans (Red.app (Red.app (Cloak.toO u) .refl) .refl)
  obtain ⟨_,_,_,v,b,i,k⟩ := readTail (d _ f) w
  rw [ringClosed] at g k
  obtain ⟨_,_,c,m,n,t⟩ := closedTwoListLook _ _ _ _ _ g k
  rcases c with rfl|a
  · exact ⟨_,i,_,m,n,by simp only [bsize]; omega⟩
  rcases Arc.peelLiteral (tall (d _ v)) m (fun e => noTallLam (tall (d _ b)) e.symm) a n with q|q
  · exact ⟨_,b,_,m,q,by simp only [bsize]; omega⟩
  exact ⟨_,v,_,m,q,by simp only [bsize]; omega⟩

theorem apartRed {y r : Closed} (d : Stable D) (f : D y) (l : Red (Arc.give j0 z0 h x) r) (j : Red y r) :
    False := by
  obtain ⟨_,i,_,m,n,t⟩ := descend d f l j
  exact apartRed d i m n
termination_by bsize r
decreasing_by exact t

theorem apart (d : Stable D) (f : D y) : ¬ Beta (Arc.give j0 z0 h x) y := by
  intro e
  obtain ⟨_,l,j⟩ := churchRosser.mp e
  exact apartRed d f l j

#print axioms readTail
#print axioms descend
#print axioms apart


def slot (k : Body) : Body := sub (fun _ => fresh f) k

def cap (k : Body) : Closed := lid (slot k) (ring f (slot k) (slot k))

theorem slotAt (k : Body) (v : Closed) : fill v (slot k) = fill (fresh v) k := by
  rw [fill,slot,subSub,freshSub,fill]
  apply congrArg (fun s => sub s k)
  funext i
  cases i with
  | none => rfl
  | some i => cases i

inductive Chain : Closed → Prop where
  | top {m k : Body} : Stream m → Stream k → Chain (fill (cap k) m)
  | inside {m : Body} {v : Closed} : Stream m → Chain v → Chain (fill (fresh v) m)

theorem stable : Stable Chain := by
  intro y u
  cases u with
  | @top m k d e =>
    refine ⟨m,slot k,ring f (slot k) (slot k),d,.refl,?_⟩
    intro n g
    let v := fill (cap k) n
    have s : Chain v := .top g e
    have h : Chain (fill (fresh v) k) := .inside e s
    refine ⟨v,_,_,s,h,h,?_⟩
    change Red _ (sub (plug v) (ring f (slot k) (slot k)))
    rw [Twin.subR,←slotAt]
    exact .refl
  | @inside m v d e =>
    refine ⟨m,f,ring (ren some v) f f,d,.refl,?_⟩
    intro n g
    have h : Chain (fill (fresh v) n) := .inside g e
    refine ⟨v,_,_,e,h,h,?_⟩
    unfold fill
    rw [Twin.subR,cancel]
    exact .refl

#print axioms stable


def ask (n : Body) : Closed := lam (slot n)
def answer (m n : Body) : Closed := fill (ask n) m

theorem expose (e : Stream n) :
    ∃ k, Stream k ∧ Red (ask n) (cap k) := by
  obtain ⟨k,p,b⟩ := streamStep e
  have q : Red (slot n) (fresh f ·ₗ slot k) :=
    Probes.subRed (fun _ => fresh f) p.red
  refine ⟨_,b,Red.lam (q.trans ?_)⟩
  apply Red.step (.root (.refl _) (.refl _))
  rw [layerSub,cancel]
  exact .refl

theorem askAt (n : Body) (z : Closed) :
    Beta (ask n ·ₗ z) (fill (fresh z) n) :=
  Beta.trans Beta.root (by rw [←slotAt]; exact .refl)

theorem member (d : Stream m) (e : Stream n) :
    ∃ a : Closed, Chain a ∧ Beta (answer m n) a := by
  obtain ⟨k,b,q⟩ := expose e
  have u : Beta (fill (ask n) m) (fill (cap k) m) := by
    have g (a : Closed) : Beta (lam m ·ₗ a) (fill a m) := .root
    exact (g _).symm.trans ((Beta.app .refl q.sound).trans (g _))
  exact ⟨_,.top d b,u⟩

#print axioms expose
#print axioms member


def Allowed (z : Closed) := ∃ v, Chain v ∧ Beta z v

theorem excluded (u : Allowed z) : ¬ Beta (Arc.give j0 z0 h x) z :=
  let ⟨_,i,j⟩ := u
  fun k => apart stable i (k.trans j)

theorem injection (u : Allowed z) (d : Chooses h) (x y : Closed) :
    Fixed (CurryRow.sel h z) (Twin.supplier h z ·ₗ x) ∧
    ¬ Beta (Twin.supplier h z ·ₗ x) (fresh z) ∧
    (Beta (Twin.supplier h z ·ₗ x) (Twin.supplier h z ·ₗ y) ↔ Beta x y) := by
  have off : ¬ Beta (Twin.raw h z x) z :=
    excluded (j0 := false) (z0 := z) (h := h) (x := box I x) u
  have c := Twin.kernel d z x y
  refine ⟨c.1,fun v => off (c.2.1.mp v),?_,Beta.app .refl⟩
  intro v
  rcases c.2.2.mp v with w|w
  · exact w
  exact (off w.1).elim

theorem many (u : Allowed z) (d : Chooses h) : Infinite (CurryRow.sel h z) :=
  ⟨fun i => Twin.supplier h z ·ₗ witness i,
    fun _ => (injection u d _ I).1,
    fun i j l => witnessDistinct i j ((injection u d _ _).2.2.mp l)⟩

def chosen (g h : Closed) := g ·ₗ ask (beginAt h)

theorem isAnchor (k : Chooses g) (h : Closed) :
    Beta (h ·ₗ fresh (chosen g h)) (chosen g h) := by
  have a := askAt (beginAt h) (chosen g h)
  rw [beginFill] at a
  exact a.symm.trans (k _)

theorem admit (k : Chooses g) (d : Chooses h) : Allowed (chosen g h) := by
  have m := member (beginStream k) (beginStream d)
  rw [answer,beginFill] at m
  exact m

theorem selectors (k : Chooses g) (d : Chooses h) :
    Beta (h ·ₗ fresh (chosen g h)) (chosen g h) ∧
    Fixed (CurryRow.sel h (chosen g h)) (fresh (chosen g h)) ∧
    ∀ a, Chooses a → Infinite (CurryRow.sel a (chosen g h)) := by
  have t := isAnchor k h
  refine ⟨t,?_,fun _ => many (admit k d)⟩
  apply (CurryRow.selAt _ _ _).trans
  exact ((wrapKernel _ _ _).mpr t).trans (.lam (.app .refl (link _ _).symm))

theorem disjoint (h x : Closed) (u : Allowed z) : ¬ Beta (Arc.sign h x) z :=
  excluded (j0 := true) (z0 := I) u

#print axioms injection
#print axioms many
#print axioms selectors
#print axioms disjoint


def operator (h : Closed) : Closed := lam (ren some h ·ₗ fresh f)

theorem literal (h : Closed) : ask (beginAt h) = operator h := by
  unfold ask slot beginAt operator
  rw [sub,subRen,BohmSeed.renAsSub]
  have e : (fun (_ : Empty) => (fresh f : Body)) = (fun i : Empty => (var (some i) : Body)) := by
    funext a
    cases a
  rw [e]
  rfl

theorem atOperator (h z : Closed) : Beta (operator h ·ₗ z) (h ·ₗ fresh z) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,freshSub]
  exact .refl

theorem generic (k : Stream m) (d : Chooses h) : Allowed (fill (operator h) m) := by
  rw [←literal]
  exact member k (beginStream d)

theorem missing (d : Chooses h) (s t : Closed) :
    Fixed (operator h) (Arc.sign h s) ∧
    (Beta (Arc.sign h s) (Arc.sign h t) ↔ Beta s t) ∧
    (∀ m : Body, Stream m → ¬ Beta (Arc.sign h s) (fill (operator h) m)) ∧
    (∀ g, Chooses g → ¬ Beta (Arc.sign h s) (g ·ₗ operator h)) :=
  ⟨(atOperator _ _).trans (Arc.atSign d _),(Arc.uniform d).2.2 _ _,
    fun _ e => disjoint _ _ (generic e d),
    fun _ e => by rw [←literal];exact disjoint _ _ (admit e d)⟩

theorem allSelections (k : Chooses g) (d : Chooses h) (c : Chooses a) :
    Fixed (operator h) (g ·ₗ operator h) ∧
    Infinite (CurryRow.sel a (g ·ₗ operator h)) ∧
    ∀ x y, Fixed (CurryRow.sel a (g ·ₗ operator h)) (Twin.supplier a (g ·ₗ operator h) ·ₗ x) ∧
      ¬ Beta (Twin.supplier a (g ·ₗ operator h) ·ₗ x) (fresh (g ·ₗ operator h)) ∧
      (Beta (Twin.supplier a (g ·ₗ operator h) ·ₗ x)
        (Twin.supplier a (g ·ₗ operator h) ·ₗ y) ↔ Beta x y) := by
  rw [←literal]
  exact ⟨k _,many (admit k d) c,injection (admit k d) c⟩

#print axioms literal
#print axioms missing
#print axioms allSelections

end FrontierResearch.Nest
```
