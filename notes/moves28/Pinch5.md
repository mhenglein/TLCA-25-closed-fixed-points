# Can one force exactly one designated label? · Lean input

29 December 2026 · [Reproduction](pinch-replay.md)

[Proof](pinch.md). This is the appended fragment. First reconstruct the [Nest6](Nest6.md) input. Inspect Region, strict, expose, Family, region, reflected, pinKernel, prescribed, two, finiteObstruction and acceptsIff. Full input SHA-256 `748f409a154f124e865cdd685714c046c8c86a3ee4d38a16aa8dafdd2cdb3212`.

SHA-256 `3829ce5d356167a4fe0b3ef22df1b53eb7245705ba3710135ec808a4a74239d2`

```lean
namespace FrontierResearch.Pinch
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Body f fill Stream streamStep Checks beginStream beginFill beginAt noTallLam word)
open CurryRow (Chooses Tall)
open Nest (CoveredBy lid Tied)
open Arc (Before After give mark)
open Injective (box project)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {h g u v x y a b r z t s : Closed} {m n l p q : Body}
  {D : Closed → Prop} {j0 : Bool} {z0 : Closed}

def Packet (D : Closed → Prop) (s y : Closed) :=
  ∃ h z, D z ∧ D (word h z y) ∧ y = give false z h s

def Region (s : Closed) (D : Closed → Prop) :=
  ∀ y, D y → CoveredBy D y ∨ Packet D s y

theorem reach (h z s : Closed) : Beta (give false z h s)
    (layer z (word h z (give false z h s)) (give false z h s)) :=
  (Cloak.goPath false h z (box o s)).red.sound.trans
    (.app (.app (Injective.fstBox _ _) .refl) .refl)

theorem tall (d : Region s D) (k : D y) : Tall y := by
  rcases d _ k with m|⟨h,z,_,_,rfl⟩
  · exact Nest.tall m
  exact ⟨_,_,reach _ _ _⟩

theorem early (d : Region s D) (k : D y) (l : Before x r) (j : Red y r) : Drop x s r := by
  rcases d _ k with m|⟨h,z,_,_,rfl⟩
  · exact (Nest.cannot m l j).elim
  rcases Arc.parts j with f|f
  · exact Arc.tags l f
  exact (Arc.mixed l f).elim

theorem tail (d : Region s D) (k : D y) (j : Red y (o ·ₗ a ·ₗ b)) :
    ∃ z c x : Closed, D z ∧ D c ∧ D x ∧ Red (ring z c x) b := by
  rcases d _ k with m|⟨h,z,v,w,rfl⟩
  · exact Nest.readTail m j
  rcases Arc.parts j with ⟨_,_,e,i,_⟩|⟨_,_,_,e,_,u⟩
  · cases (app.inj e).1
    exact (Cloak.stopId i .refl).elim
  cases (app.inj e).2
  exact ⟨_,_,_,v,w,k,u⟩

theorem split (d : Region s D) (f : D y) (l : Red (give j0 z0 h x) r) (j : Red y r) :
    Drop x s r ∨ ∃ a : Closed, D a ∧ Drop (give j0 z0 h x) a r := by
  rcases Arc.parts l with g|⟨_,_,_,rfl,u,g⟩
  · exact .inl (early d f g j)
  right
  have w := j.trans (Red.app (Red.app (Cloak.toO u) .refl) .refl)
  obtain ⟨_,_,_,v,b,i,k⟩ := tail d f w
  rw [ringClosed] at g k
  obtain ⟨_,_,c,m,n,t⟩ := closedTwoListLook _ _ _ _ _ g k
  rcases c with rfl|a
  · exact ⟨_,i,_,m,n,by simp only [bsize]; omega⟩
  rcases Arc.peelLiteral (tall d v) m (fun e => noTallLam (tall d b) e.symm) a n with q|q
  · exact ⟨_,b,_,m,q,by simp only [bsize]; omega⟩
  exact ⟨_,v,_,m,q,by simp only [bsize]; omega⟩

theorem strict {y r : Closed} (d : Region s D) (f : D y)
    (l : Red (give j0 z0 h x) r) (j : Red y r) : Drop x s r := by
  rcases split d f l j with a|⟨_,i,_,m,n,t⟩
  · exact a
  obtain ⟨_,m',n',t'⟩ := strict d i m n
  exact ⟨_,m',n',Nat.lt_trans t' t⟩
termination_by bsize r
decreasing_by exact t

theorem separate (d : Region s D) (f : D y) (l : Beta (give j0 z0 h x) y) : Beta x s := by
  obtain ⟨_,i,j⟩ := churchRosser.mp l
  obtain ⟨_,e,g,_⟩ := strict d f i j
  exact e.sound.trans g.sound.symm

#print axioms tail
#print axioms strict
#print axioms separate


def raw (h z s : T A) := Cloak.run false h z ·ₗ box o s
def test (h s : Closed) : Closed := lam (raw (ren some h) f (ren some s))

theorem rawSub (h z s : T A) (u : A → T B) :
    sub u (raw h z s) = raw (sub u h) (sub u z) (sub u s) := by
  simp only [raw,Cloak.run,sub,Cloak.goSub,Injective.subBox,o,d,up]

theorem testAt (h s z : Closed) : Beta (test h s ·ₗ z) (give false z h s) := by
  apply Beta.trans Beta.root
  rw [rawSub,cancel,cancel]
  exact .refl

theorem readPacket (s : T A) : Red (Injective.fst (box o s)) o := by
  apply Red.step (.root (.refl _) (.refl _))
  rw [sub,sub,cancel,cancel]
  apply (Red.app (Red.step (.root (.refl _) (.refl _)) .refl) .refl).trans
  change Red (const o ·ₗ s) o
  apply Red.step (.root (.refl _) (.refl _))
  rw [cancel]
  exact .refl

def waiting (h s : Closed) : Body := raw (ren some h) f (ren some s)
def active (h s : Closed) : Body := word (ren some h) f (waiting h s)
def face (h s : Closed) : Closed :=
  lid (active h s) (ring f (active h s) (waiting h s))

theorem expose (h s : Closed) : Red (test h s) (face h s) := by
  apply Red.lam
  apply (Cloak.goPath false (ren some h) f (box o (ren some s))).red.trans
  exact Red.app (Red.app (readPacket _) .refl) .refl

theorem waitingAt (h s z : Closed) : fill z (waiting h s) = give false z h s := by
  rw [fill,waiting,rawSub,cancel,cancel]
  rfl

theorem activeAt (h s z : Closed) :
    fill z (active h s) = word h z (give false z h s) := by
  rw [fill,active,word,sub,wrapSub,cancel,←waitingAt]
  rfl

#print axioms testAt
#print axioms expose
#print axioms activeAt


def out (h s : Closed) (n : Body) := fill (face h s) n
def copy (h s : Closed) (n : Body) := give false (out h s n) h s
def subtask (h s : Closed) (n a : Body) :=
  fill (wrap (out h s n) (copy h s n)) a

inductive Family (h s : Closed) : Closed → Prop where
  | outer {n : Body} : Stream n → Family h s (out h s n)
  | middle {n : Body} : Stream n → Family h s (copy h s n)
  | inner {n a : Body} : Stream n → Stream a → Family h s (subtask h s n a)

theorem wordAt (h s : Closed) (n : Body) :
    subtask h s n (beginAt h) = word h (out h s n) (copy h s n) :=
  beginFill _ _

theorem wordIn (d : Chooses h) (s : Closed) (b : Stream n) :
    Family h s (word h (out h s n) (copy h s n)) := by
  rw [←wordAt]
  exact .inner b (beginStream d)

theorem region (d : Chooses h) (s : Closed) : Region s (Family h s) := by
  intro y u
  cases u with
  | @outer m k =>
    left
    refine ⟨m,active h s,ring f (active h s) (waiting h s),k,.refl,?_⟩
    intro n e
    refine ⟨_,_,_,.outer e,wordIn d s e,.middle e,?_⟩
    change Red _ (sub (plug (out h s n)) (ring f (active h s) (waiting h s)))
    rw [Twin.subR]
    change Red _ (ring (out h s n) (fill (out h s n) (active h s))
      (fill (out h s n) (waiting h s)))
    rw [activeAt,waitingAt]
    exact .refl
  | @middle n k => exact .inr ⟨h,_,.outer k,wordIn d s k,rfl⟩
  | @inner m a k v =>
    left
    refine ⟨a,f,ring (ren some (out h s m)) f (ren some (copy h s m)),v,.refl,?_⟩
    intro b e
    refine ⟨_,_,_,.outer k,.inner k e,.middle k,?_⟩
    unfold fill
    rw [Twin.subR,cancel,cancel]
    exact .refl

def pin (g h s : Closed) := g ·ₗ test h s

theorem represent (k : Chooses g) (h s : Closed) :
    ∃ v, Family h s v ∧ Beta (pin g h s) v := by
  refine ⟨_,.outer (beginStream k),?_⟩
  rw [out,beginFill]
  exact Beta.app .refl (expose h s).sound

theorem reflected (k : Chooses g) (d : Chooses h)
    (l : Beta (give j0 z0 a x) (pin g h s)) : Beta x s := by
  obtain ⟨_,u,v⟩ := represent k h s
  exact separate (region d s) u (l.trans v)

theorem accepts (k : Chooses g) (h s : Closed) :
    Beta (give false (pin g h s) h s) (pin g h s) :=
  (testAt _ _ _).symm.trans (k _)

#print axioms region
#print axioms reflected
#print axioms accepts


theorem anchor (k : Chooses g) (d : Chooses h) (s : Closed) :
    Beta (h ·ₗ fresh (pin g h s)) (pin g h s) := by
  let z := pin g h s
  have v := accepts k h s
  have j := reach h z s
  have p := CurryRow.atPoint d z (give false z h s)
  have f : Beta (wrap z (give false z h s)) (fresh z) :=
    ((wrapKernel _ _ _).mpr v).trans (.lam (.app .refl (link _ _).symm))
  exact (Beta.app .refl f.symm).trans (p.trans (j.symm.trans v))

theorem pinKernel (k : Chooses g) (d : Chooses h) (s t : Closed) :
    Beta (pin g h s) (pin g h t) ↔ Beta s t := by
  constructor
  · intro l
    exact reflected k d ((accepts k h s).trans l)
  · intro e
    exact .app .refl (.lam (.app .refl (Injective.boxCongr .refl (weaken e some))))

theorem rawKernel (k : Chooses g) (d : Chooses h) (a s x y : Closed) (v : Chooses a) :
    Beta (Twin.raw a (pin g h s) x) (Twin.raw a (pin g h s) y) ↔ Beta x y := by
  rw [Twin.exactFibres v]
  refine ⟨?_,Or.inl⟩
  rintro (e|⟨b,c⟩)
  · exact e
  have f (i : Closed) (l : Beta (Twin.raw a (pin g h s) i) (pin g h s)) :
      Beta (box I i) s :=
    reflected (j0 := false) (z0 := pin g h s) (a := a) k d l
  exact (project ((f _ b).trans (f _ c).symm)).2

theorem injection (k : Chooses g) (d : Chooses h) (v : Chooses a) (s x y : Closed) :
    Fixed (CurryRow.sel a (pin g h s)) (Twin.supplier a (pin g h s) ·ₗ x) ∧
    (Beta (Twin.supplier a (pin g h s) ·ₗ x) (Twin.supplier a (pin g h s) ·ₗ y) ↔ Beta x y) :=
  have t := Twin.kernel v (pin g h s) x y
  ⟨t.1,t.2.2.trans ((Twin.exactFibres v _ _ _).symm.trans (rawKernel k d _ _ _ _ v))⟩

theorem many (k : Chooses g) (d : Chooses h) (v : Chooses a) (s : Closed) :
    Infinite (CurryRow.sel a (pin g h s)) :=
  ⟨fun i => Twin.supplier a (pin g h s) ·ₗ witness i,
    fun _ => (injection k d v s _ I).1,
    fun i j l => witnessDistinct i j ((injection k d v s _ _).2.mp l)⟩

def chosen (g h t : Closed) := pin g h (box I t)

theorem single (k : Chooses g) (d : Chooses h) (t x : Closed) :
    Beta (Twin.raw h (chosen g h t) x) (chosen g h t) ↔ Beta x t := by
  have f : Beta (Twin.raw h (chosen g h t) t) (chosen g h t) := accepts k _ _
  exact ⟨fun e => (rawKernel k d _ _ _ _ d).mp (e.trans f.symm),
    fun e => ((rawKernel k d _ _ _ _ d).mpr e).trans f⟩

theorem prescribed (k : Chooses g) (d : Chooses h) (t : Closed) :
    Fixed (Nest.operator h) (chosen g h t) ∧
    (∀ x, Beta (Twin.supplier h (chosen g h t) ·ₗ x) (fresh (chosen g h t)) ↔ Beta x t) ∧
    ∀ a, Chooses a → Infinite (CurryRow.sel a (chosen g h t)) :=
  ⟨(Nest.atOperator _ _).trans (anchor k d _),
    fun x => (Twin.kernel d _ x I).2.1.trans (single k d _ _),fun _ v => many k d v _⟩

#print axioms anchor
#print axioms pinKernel
#print axioms rawKernel
#print axioms injection
#print axioms single
#print axioms prescribed


theorem generic (e : Stream m) (s : Closed) :
    ∃ v, Family h s v ∧ Beta (fill (test h s) m) v := by
  refine ⟨_,.outer e,?_⟩
  have g (a : Closed) : Beta (lam m ·ₗ a) (fill a m) := .root
  exact (g _).symm.trans ((Beta.app .refl (expose h s).sound).trans (g _))

theorem restricted (d : Chooses h) (e : Stream m)
    (u : Beta z (fill (test h s) m)) (l : Beta (give j0 z0 a x) z) : Beta x s := by
  obtain ⟨_,i,j⟩ := generic e s
  exact separate (region d s) i (l.trans (u.trans j))

theorem two (d : Chooses h) (e : Stream m)
    (u : Beta z (fill (test h s) m)) (j : Beta (Twin.raw a z x) z)
    (k : Beta (Twin.raw b z y) z) : Beta x y := by
  have l := restricted (j0 := false) (z0 := z) (x := box I x) (a := a) d e u j
  have r := restricted (j0 := false) (z0 := z) (x := box I y) (a := b) d e u k
  exact (project (l.trans r.symm)).2

theorem finiteObstruction (v : Chooses a) (l : ¬ Infinite (CurryRow.sel a z)) :
    (∀ x, Fixed (test a (box I x)) z) ∧
    (∀ h s m, Chooses h → Stream m → ¬ Beta z (fill (test h s) m)) := by
  have p := Twin.mustCollapse v l
  refine ⟨fun x => (testAt _ _ _).trans (p x),?_⟩
  intro h s m d e u
  exact CurryRow.Iapart (two d e u (p I) (p o))

theorem acceptsIff (d : Chooses h) (z t : Closed) :
    Fixed (test h (box I t)) z ↔
      Beta (Twin.supplier h z ·ₗ t) (fresh z) := by
  rw [(Twin.kernel d z t I).2.1]
  have e : Beta (test h (box I t) ·ₗ z) (Twin.raw h z t) := testAt _ _ _
  exact ⟨fun u => e.symm.trans u,fun u => e.trans u⟩

#print axioms restricted
#print axioms two
#print axioms finiteObstruction
#print axioms acceptsIff

end FrontierResearch.Pinch
```
