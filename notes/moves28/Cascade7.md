# Can an arbitrary finite network of head calculations conceal all packet labels? · Lean input

29 December 2026 · [Reproduction](display-replay.md)

[Proof](display.md). This is the appended fragment. First reconstruct the [Pinch5](Pinch5.md) input. Inspect stays, last, collect, detect, cutoff, uniformMaps, direct, anyTall, unique, follows, finiteBasis, obstruction and realized. Full input SHA-256 `7073d7830169efa6f5dd8251cd5df5b83ddd81b58309c22d845ee2b3ee1d6598`.

SHA-256 `65ddcf858fb9c2c225183b315bdd4c9701696581dc62042fb183326a9a975ba2`

```lean
namespace FrontierResearch.Cascade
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

def Seen (L : List Closed) (x : Closed) := ∃ w ∈ L, Beta w (box o x)

theorem noOneLam {k : Body} (e : Beta (lam k) (o ·ₗ a)) : False := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,v,_⟩ := binder l
  obtain ⟨_,w,_⟩ := Cloak.oneOnly r
  cases v.symm.trans w

theorem stays (d : WeakHead.Path y z) :
    ∀ {k u : Closed}, y = k ·ₗ u → Beta k (o ·ₗ a) → ∃ w, z = w ·ₗ u := by
  induction d with
  | refl => exact fun e _ => ⟨_,e⟩
  | step t _ ih =>
    intro k u e i
    cases e
    cases t with
    | root => exact (noOneLam i).elim
    | left f => exact ih rfl (f.par.sound.symm.trans i)

theorem last (d : WeakHead.Path y z) (j : Red y (o ·ₗ a ·ₗ b))
    (goal : z = o ·ₗ u ·ₗ x) : Red x b := by
  induction d with
  | refl =>
    cases goal
    obtain ⟨_,_,e,_,v⟩ := headOnly _ _ j
    cases (app.inj e).2
    exact v
  | step t d ih =>
    rcases Shorten.expose t j with h|h
    · cases h with
      | app g e =>
        obtain ⟨_,v⟩ := stays (.step t d) rfl g.red.sound
        cases (app.inj (goal.symm.trans v)).2
        exact e
    exact ih h goal

theorem menu (d : WeakHead.Path y z)
    (endCase : ∀ {x r}, Before x r → Red z r → False) :
    ∃ L, ∀ {x r}, Before x r → Red y r → Seen L x := by
  induction d with
  | refl => exact ⟨[],fun e f => (endCase e f).elim⟩
  | @step p q r t d ih =>
    obtain ⟨L,h⟩ := ih endCase
    obtain ⟨k,u,e⟩ : ∃ k u, p = k ·ₗ u := by cases t <;> exact ⟨_,_,rfl⟩
    cases e
    refine ⟨u :: L,?_⟩
    intro x r w j
    rcases Shorten.expose t j with g|g
    · rcases w with ⟨_,_,rfl,_,a⟩
      cases g with
      | app _ v => exact ⟨u,by simp,v.sound.trans a.sound.symm⟩
    obtain ⟨_,l,e⟩ := h w g
    exact ⟨_,List.mem_cons_of_mem u l,e⟩


variable {L S : List Closed}

def Window (L : List Closed) (y : Closed) :=
  ∀ {x r}, Before x r → Red y r → Seen L x

def Safe (L : List Closed) (D : Closed → Prop) (y : Closed) :=
  Tall y ∧ Window L y ∧ ∀ {a b}, Red y (o ·ₗ a ·ₗ b) →
    ∃ z c x : Closed, D z ∧ D c ∧ D x ∧ Red (ring z c x) b

def Control (L : List Closed) (D : Closed → Prop) := ∀ y, D y → Safe L D y

def ShowAt (D : Closed → Prop) (y : Closed) := ∃ a z c x : Closed,
  D z ∧ D c ∧ D x ∧ WeakHead.Path y (o ·ₗ a ·ₗ ring z c x)

theorem exposed (e : ShowAt D y) : ∃ L, Safe L D y := by
  obtain ⟨a,z,c,t,u,v,w,d⟩ := e
  have n : ∀ {x r}, Before x r → Red (o ·ₗ a ·ₗ ring z c t) r → False := by
    rintro x r ⟨_,_,g,i,_⟩ j
    obtain ⟨_,_,h,_,_⟩ := headOnly _ _ j
    cases (app.inj (g.symm.trans h)).1
    exact (Cloak.stopId i .refl).elim
  obtain ⟨L,h⟩ := menu d n
  exact ⟨_,⟨_,_,d.red.sound⟩,h,fun j => ⟨_,_,_,u,v,w,last d j rfl⟩⟩

theorem widen (k : ∀ u, u ∈ L → u ∈ S) (e : Safe L D y) : Safe S D y := by
  refine ⟨e.1,?_,e.2.2⟩
  intro x r i j
  obtain ⟨_,p,q⟩ := e.2.1 i j
  exact ⟨_,k _ p,q⟩

theorem collect (s : List Closed) (e : ∀ y ∈ s, ShowAt D y) :
    ∃ L, ∀ y ∈ s, Safe L D y := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons y s ih =>
    obtain ⟨M,j⟩ := exposed (e y (by simp))
    obtain ⟨N,l⟩ := ih (fun v i => e v (List.mem_cons_of_mem _ i))
    refine ⟨M ++ N,?_⟩
    intro w u
    rcases List.mem_cons.mp u with rfl|a
    · exact widen (fun _ z => List.mem_append.mpr (.inl z)) j
    exact widen (fun _ z => List.mem_append.mpr (.inr z)) (l _ a)

theorem streams (e : CoveredBy D y) (L : List Closed) : Safe L D y :=
  ⟨Nest.tall e,fun i j => (Nest.cannot e i j).elim,fun j => Nest.readTail e j⟩

theorem split (d : Control L D) (f : D y) (l : Red (give j0 z0 h x) r) (j : Red y r) :
    Seen L x ∨ ∃ a : Closed, D a ∧ Drop (give j0 z0 h x) a r := by
  rcases Arc.parts l with g|⟨_,_,_,rfl,u,g⟩
  · exact .inl ((d y f).2.1 g j)
  right
  have w := j.trans (Red.app (Red.app (Cloak.toO u) .refl) .refl)
  obtain ⟨_,_,_,v,b,i,k⟩ := (d y f).2.2 w
  rw [ringClosed] at g k
  obtain ⟨_,_,c,m,n,t⟩ := closedTwoListLook _ _ _ _ _ g k
  rcases c with rfl|a
  · exact ⟨_,i,_,m,n,by simp only [bsize]; omega⟩
  rcases Arc.peelLiteral (d _ v).1 m (fun e => noTallLam (d _ b).1 e.symm) a n with q|q
  · exact ⟨_,b,_,m,q,by simp only [bsize]; omega⟩
  exact ⟨_,v,_,m,q,by simp only [bsize]; omega⟩

theorem strict {y r : Closed} (d : Control L D) (f : D y)
    (l : Red (give j0 z0 h x) r) (j : Red y r) : Seen L x := by
  rcases split d f l j with a|⟨_,i,_,m,n,t⟩
  · exact a
  exact strict d i m n
termination_by bsize r
decreasing_by exact t


theorem detect (d : Control L D) (f : D y) (l : Beta (give j0 z0 h x) y) : Seen L x := by
  obtain ⟨_,i,j⟩ := churchRosser.mp l
  exact strict d f i j

#print axioms last
#print axioms collect
#print axioms detect


open Arc (chooseAt chooseMap)
open CurryRow (sel)

theorem oneBound (w : Closed) :
    ∃ k : Nat, ∀ i ≥ k, ∀ t, ¬ Beta w (box o (Arc.tag (witness i) t)) := by
  by_cases h : ∃ i t, Beta w (box o (Arc.tag (witness i) t))
  · obtain ⟨i,t,e⟩ := h
    refine ⟨i+1,?_⟩
    intro j b u l
    have q := witnessDistinct i j (project (project (project (e.symm.trans l)).2).2).1
    omega
  exact ⟨0,fun j _ t e => h ⟨j,t,e⟩⟩

theorem cutoff (L : List Closed) :
    ∃ k : Nat, ∀ i ≥ k, ∀ t, ¬ Seen L (Arc.tag (witness i) t) := by
  induction L with
  | nil => exact ⟨0,by simp [Seen]⟩
  | cons w _ ih =>
    obtain ⟨i,f⟩ := oneBound w
    obtain ⟨j,g⟩ := ih
    refine ⟨max i j,?_⟩
    rintro n b t ⟨u,k,d⟩
    rcases List.mem_cons.mp k with rfl|a
    · exact f n (by omega) t d
    exact g n (by omega) t ⟨_,a,d⟩

theorem uniformMaps (d : Control L D) (f : D y) (l : Beta z y) :
    ∃ k : Nat, ∀ i ≥ k, ∀ h, Chooses h → ∀ x r,
      Fixed (sel h z) (chooseMap h z (witness i) ·ₗ x) ∧
      ¬ Beta (chooseMap h z (witness i) ·ₗ x) (fresh z) ∧
      (Beta (chooseMap h z (witness i) ·ₗ x) (chooseMap h z (witness i) ·ₗ r) ↔ Beta x r) := by
  obtain ⟨k,e⟩ := cutoff L
  refine ⟨k,?_⟩
  intro i t h c x r
  let u := witness i
  have off : ¬ Beta (Twin.raw h z (box u x)) z :=
    fun a => e i t x (detect (j0 := false) (z0 := z) (h := h) (x := Arc.tag u x) d f (a.trans l))
  have g := chooseAt h z u x
  have v := Twin.kernel c z (box u x) (box u r)
  refine ⟨(Beta.app .refl g).trans (v.1.trans g.symm),?_,?_,Beta.app .refl⟩
  · exact fun a => off (v.2.1.mp (g.symm.trans a))
  intro a
  rcases v.2.2.mp ((g.symm.trans a).trans (chooseAt _ _ _ _)) with j|j
  · exact (project j).2
  exact (off j.1).elim


theorem offers (d : Control L D) (f : D y) (l : Beta z y) (k : Chooses h) :
    Infinite (sel h z) := by
  obtain ⟨i,p⟩ := uniformMaps d f l
  have v := p i (Nat.le_refl _) h k
  exact ⟨fun n => chooseMap h z (witness i) ·ₗ witness n,
    fun _ => (v _ I).1,fun j b e => witnessDistinct j b ((v _ _).2.2.mp e)⟩

def FiniteDisplay (S : List Closed) :=
  ∀ y ∈ S, ShowAt (fun x => x ∈ S) y

theorem board (s : FiniteDisplay S) (f : y ∈ S) (l : Beta z y) (k : Chooses h) :
    Infinite (sel h z) := by
  obtain ⟨L,d⟩ := collect S s
  exact offers (D := fun x => x ∈ S) d f l k

#print axioms cutoff
#print axioms uniformMaps
#print axioms board


theorem first (s a b : Closed) :
    WeakHead.Path (Injective.fst (box o s) ·ₗ a ·ₗ b) (o ·ₗ a ·ₗ b) := by
  apply WeakHead.Path.step (.left (.left .root))
  rw [sub,sub,cancel,cancel]
  apply WeakHead.Path.step (.left (.left (.left .root)))
  change WeakHead.Path (const o ·ₗ s ·ₗ a ·ₗ b) _
  apply WeakHead.Path.step (.left (.left .root))
  rw [cancel]
  exact .refl

theorem dispatch (h z s : Closed) : WeakHead.Path (give false z h s)
    (layer z (word h z (give false z h s)) (give false z h s)) :=
  (Cloak.goPath false h z (box o s)).trans (first _ _ _)

inductive Around (h z s : Closed) : Closed → Prop where
  | start : Around h z s z
  | body : Around h z s (give false z h s)
  | inside {m : Body} : Stream m →
      Around h z s (fill (wrap z (give false z h s)) m)

theorem atWord (d : Chooses h) (z s : Closed) :
    Around h z s (word h z (give false z h s)) := by
  unfold word
  rw [← beginFill]
  exact .inside (beginStream d)

theorem direct (d : Chooses h) (p : WeakHead.Path z (give false z h s)) :
    ∃ L, Control L (Around h z s) := by
  have t := dispatch h z s
  have v := atWord d z s
  have e : ∀ y ∈ [z,give false z h s], ShowAt (Around h z s) y := by
    intro y i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl|rfl
    · exact ⟨_,_,_,_,.start,v,.body,p.trans t⟩
    exact ⟨_,_,_,_,.start,v,.body,t⟩
  obtain ⟨L,u⟩ := collect _ e
  refine ⟨L,?_⟩
  intro y f
  cases f with
  | start => exact u _ (by simp)
  | body => exact u _ (by simp)
  | @inside m g =>
    apply streams
    refine ⟨m,Cloak.f,ring (ren some z) Cloak.f (ren some (give false z h s)),g,.refl,?_⟩
    intro b k
    refine ⟨_,_,_,.start,.inside k,.body,?_⟩
    unfold fill
    rw [Twin.subR,cancel,cancel]
    exact .refl

theorem directMany (d : Chooses h) (p : WeakHead.Path z (give false z h s))
    (l : Beta y z) (v : Chooses g) : Infinite (sel g y) := by
  obtain ⟨_,a⟩ := direct d p
  exact offers a .start l v

#print axioms dispatch
#print axioms direct
#print axioms directMany


theorem activeEnd (d : WeakHead.Path y z) :
    ∀ {k u : Closed}, y = k ·ₗ u → Beta k (o ·ₗ a) →
      ∃ w, z = w ·ₗ u ∧ Beta w (o ·ₗ a) := by
  induction d with
  | refl => exact fun e v => ⟨_,e,v⟩
  | step t _ ih =>
    intro k u e i
    cases e
    cases t with
    | root => exact (noOneLam i).elim
    | left f => exact ih rfl (f.par.sound.symm.trans i)

theorem finalArg (e : Beta u (o ·ₗ a)) (j : Red (u ·ₗ x) (v ·ₗ t)) :
    Beta v (o ·ₗ a) ∧ Red x t := by
  obtain ⟨_,d,i⟩ := WeakHead.factor j
  obtain ⟨_,rfl,p⟩ := activeEnd d rfl e
  cases i with
  | app m n => exact ⟨m.red.sound.symm.trans p,n⟩

theorem principal (d : WeakHead.Path y z) (j : Red y (o ·ₗ a ·ₗ b))
    (goal : z = s ·ₗ x) (e : Beta s (o ·ₗ u)) : Red x b := by
  induction d with
  | refl =>
    cases goal
    exact (finalArg e j).2
  | step t d ih =>
    rcases Shorten.expose t j with h|h
    · cases h with
      | app g q =>
        obtain ⟨_,v⟩ := stays (.step t d) rfl g.red.sound
        cases (app.inj (goal.symm.trans v)).2
        exact q
    exact ih h goal

def Master (y w : Closed) :=
  ∃ k a, WeakHead.Path y (k ·ₗ w) ∧ Beta k (o ·ₗ a)

theorem master (d : Tall y) : ∃ w, Master y w := by
  obtain ⟨a,b,t⟩ := d
  obtain ⟨_,v,u⟩ := churchRosser.mp t
  obtain ⟨_,_,rfl,_,_⟩ := headOnly _ _ u
  obtain ⟨_,p,g⟩ := WeakHead.factor v
  cases g with
  | app k _ => exact ⟨_,_,_,p,k.red.sound⟩

variable {w : Closed}

theorem dataAt (d : Master y w) :
    (∃ L, Window L y) ∧ ∀ {a b}, Red y (o ·ₗ a ·ₗ b) → Red w b := by
  obtain ⟨_,_,t,v⟩ := d
  refine ⟨menu t ?_,fun j => principal t j rfl v⟩
  rintro x r ⟨_,_,rfl,i,_⟩ j
  exact Cloak.stopId i (finalArg v j).1

theorem anyTall (d : Tall y) :
    ∃ L w, Window L y ∧ Master y w ∧ ∀ {a b}, Red y (o ·ₗ a ·ₗ b) → Red w b := by
  obtain ⟨w,e⟩ := master d
  obtain ⟨⟨L,q⟩,i⟩ := dataAt e
  exact ⟨L,w,q,e,i⟩

#print axioms anyTall


theorem comparable (e : WeakHead.Path y z) (v : WeakHead.Path y t) :
    WeakHead.Path z t ∨ WeakHead.Path t z := by
  induction e with
  | refl => exact .inl v
  | step h j ih =>
    cases v with
    | refl => exact .inr (.step h j)
    | step g l =>
      cases h.det g
      exact ih l

theorem unique (e : Master y u) (v : Master y w) : u = w := by
  obtain ⟨_,_,p,i⟩ := e
  obtain ⟨_,_,q,j⟩ := v
  rcases comparable p q with l|l
  · obtain ⟨_,f⟩ := stays l rfl i
    exact (app.inj f).2.symm
  obtain ⟨_,f⟩ := stays l rfl j
  exact (app.inj f).2

theorem projectLast (d : WeakHead.Path y z) (j : Red y (v ·ₗ b))
    (stop : Beta v (o ·ₗ a)) (goal : z = s ·ₗ x) (e : Beta s (o ·ₗ u)) : Red x b := by
  induction d with
  | refl =>
    cases goal
    exact (finalArg e j).2
  | step t d ih =>
    rcases Shorten.expose t j with h|h
    · cases h with
      | app g q =>
        obtain ⟨_,k⟩ := stays (.step t d) rfl (g.red.sound.trans stop)
        cases (app.inj (goal.symm.trans k)).2
        exact q
    exact ih h goal

theorem monotone (e : Master y u) (v : Master z w) (j : Red y z) : Red u w := by
  obtain ⟨_,_,p,i⟩ := e
  obtain ⟨_,_,q,k⟩ := v
  exact projectLast p (j.trans q.red) k rfl i

theorem masterTall (e : Master y w) : Tall y := by
  obtain ⟨_,_,p,i⟩ := e
  exact ⟨_,_,p.red.sound.trans (.app i .refl)⟩

theorem follows (e : Master y u) (j : Red y z) : ∃ w, Master z w ∧ Red u w := by
  obtain ⟨_,_,v⟩ := masterTall e
  obtain ⟨w,d⟩ := master (y := z) ⟨_,_,j.sound.symm.trans v⟩
  exact ⟨_,d,monotone e d j⟩

def Shadow (D : Closed → Prop) (y : Closed) := ∃ w z a x : Closed,
  Master y w ∧ D z ∧ D a ∧ D x ∧ Red (ring z a x) w

theorem shadowSafe (g : Shadow D y) : ∃ L, Safe L D y := by
  obtain ⟨_,_,_,_,e,i,j,k,p⟩ := g
  obtain ⟨⟨L,h⟩,q⟩ := dataAt e
  exact ⟨L,masterTall e,h,fun t => ⟨_,_,_,i,j,k,p.trans (q t)⟩⟩

theorem down (g : Shadow D y) (j : Red y v) : Shadow D v := by
  obtain ⟨_,_,_,_,e,i,t,k,p⟩ := g
  obtain ⟨_,f,q⟩ := follows e j
  exact ⟨_,_,_,_,f,i,t,k,p.trans q⟩

#print axioms unique
#print axioms follows
#print axioms down


theorem collectShadow (s : List Closed) (e : ∀ y ∈ s, Shadow D y) :
    ∃ L, ∀ y ∈ s, Safe L D y := by
  induction s with
  | nil => exact ⟨[],by simp⟩
  | cons y s ih =>
    obtain ⟨M,j⟩ := shadowSafe (e y (by simp))
    obtain ⟨N,l⟩ := ih (fun v i => e v (List.mem_cons_of_mem _ i))
    refine ⟨M ++ N,?_⟩
    intro w u
    rcases List.mem_cons.mp u with rfl|a
    · exact widen (fun _ z => List.mem_append.mpr (.inl z)) j
    exact widen (fun _ z => List.mem_append.mpr (.inr z)) (l _ a)

theorem later (v : Safe L D y) (j : Red y z) : Safe L D z := by
  obtain ⟨⟨a,b,c⟩,f,t⟩ := v
  exact ⟨⟨a,b,j.sound.symm.trans c⟩,fun i k => f i (j.trans k),fun k => t (j.trans k)⟩

def Basis (S : List Closed) (D : Closed → Prop) :=
  (∀ y ∈ S, Shadow D y) ∧ ∀ y, D y → CoveredBy D y ∨ ∃ v ∈ S, Red v y

theorem finiteBasis (v : Basis S D) : ∃ L, Control L D := by
  obtain ⟨L,h⟩ := collectShadow S v.1
  refine ⟨L,?_⟩
  intro t i
  rcases v.2 t i with e|⟨_,m,j⟩
  · exact streams e L
  exact later (h _ m) j

theorem obstruction (d : Chooses h) (e : ¬ Infinite (sel h z))
    (l : Beta z y) (i : D y) : ¬ Basis S D := by
  intro v
  obtain ⟨_,q⟩ := finiteBasis v
  exact e (offers q i l d)

def self (h s : Closed) : Closed :=
  lam (Pinch.raw (ren some h) (f ·ₗ f) (ren some s))

def start (h s : Closed) : Closed := self h s ·ₗ self h s

theorem runSelf (h s : Closed) :
    WeakHead.Path (start h s) (give false (start h s) h s) := by
  apply WeakHead.Path.step .root
  rw [Pinch.rawSub,cancel,cancel]
  exact .refl

theorem realized (d : Chooses h) (s : Closed) (k : Chooses g) :
    Fixed (Pinch.test h s) (start h s) ∧ Infinite (sel g (start h s)) :=
  ⟨(Pinch.testAt _ _ _).trans (runSelf h s).red.sound.symm,
    directMany d (runSelf h s) .refl k⟩

#print axioms finiteBasis
#print axioms obstruction
#print axioms realized

end FrontierResearch.Cascade
```
