# A diagonal injection for every closed choice program · Lean input

29 December 2026 · [Reproduction](veil-replay.md)

[Proof](veil.md). This is the appended fragment. Prepend the Canonical import and the combined [Sail9](Sail9.md) input, including [Fresh12](Fresh12.md). Inspect blocked, opens, streamStep, mustPass, noEarly, noSpread, checkRun, anchorChoice, pieces, compareResidual, uniqueTag and every. Full input SHA-256 `8581eae56eb6ef101f2be67aa8724567c2dbd864039ebf2f9ac7e325d6a2ef32`.

SHA-256 `4c6404a57772be06b76e6d20e8ee648681485689055c88c0ac3ee9e32b58e4db`

```lean
namespace FrontierResearch.Cloak
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Injective (box boxCongr fst fstBox project)
open CurryRow (Chooses sel row Hit)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n p q l t : T A}

inductive Covered : {A : Type} → T A → Prop where
  | wide {A : Type} {a b : T A} : Covered (o ·ₗ a ·ₗ b)
  | abs {A : Type} {a b : T (Option A)} : Covered (lam (o ·ₗ a ·ₗ b))
  | more {A : Type} {a b : T A} : Covered a → Covered (a ·ₗ b)

theorem Covered.rename (a : Covered m) (r : A → B) : Covered (ren r m) := by
  induction a with
  | wide => exact .wide
  | abs => exact .abs
  | more _ ih => exact .more ih

theorem Covered.subst (a : Covered m) (s : A → T B) : Covered (sub s m) := by
  induction a with
  | wide => exact .wide
  | abs => exact .abs
  | more _ ih => exact .more ih

theorem parWide (h : Par (o ·ₗ m ·ₗ n) p) : ∃ a b, p = o ·ₗ a ·ₗ b := by
  cases h with
  | app f _ =>
    cases f with
    | app g _ => rw [rigO g]; exact ⟨_,_,rfl⟩

theorem Covered.step (a : Covered m) (h : Par m n) : Covered n := by
  induction a generalizing n with
  | wide =>
    obtain ⟨_,_,rfl⟩ := parWide h
    exact .wide
  | abs =>
    cases h with
    | lam k =>
      obtain ⟨_,_,rfl⟩ := parWide k
      exact .abs
  | more u ih =>
    cases h with
    | app f _ => exact .more (ih f)
    | root f _ =>
      cases u
      obtain ⟨_,_,rfl⟩ := parWide f
      exact .wide

inductive Keep : {A : Type} → T A → T A → Prop where
  | hide {A : Type} {m n : T A} : Covered n → Keep m n
  | var {A : Type} {x : A} : Keep (var x) (var x)
  | app {A : Type} {f x g y : T A} : Keep f g → Keep x y → Keep (f ·ₗ x) (g ·ₗ y)
  | lam {A : Type} {f g : T (Option A)} : Keep f g → Keep (lam f) (lam g)

theorem Keep.rename (a : Keep m n) (r : A → B) : Keep (ren r m) (ren r n) := by
  induction a generalizing B with
  | hide h => exact .hide (h.rename r)
  | var => exact .var
  | app _ _ l k => exact .app (l _) (k _)
  | lam _ g => exact .lam (g (Option.map r))

theorem Keep.subst (a : Keep m n) {s t : A → T B} (h : ∀ i, Keep (s i) (t i)) :
    Keep (sub s m) (sub t n) := by
  induction a generalizing B with
  | hide u => exact .hide (u.subst _)
  | var => exact h _
  | app _ _ l k => exact .app (l h) (k h)
  | lam _ g =>
    apply Keep.lam
    apply g
    rintro (_|i)
    · exact .var
    · exact (h i).rename some

theorem Keep.id (m : T A) : Keep m m := by
  induction m with
  | var => exact .var
  | app _ _ l k => exact .app l k
  | lam _ g => exact .lam g

theorem Keep.pull (h : Keep m n) (r : Par n p) :
    ∃ q, Par m q ∧ Keep q p := by
  induction r with
  | var => exact ⟨_,.refl _,h⟩
  | lam b ih =>
    cases h with
    | hide u => exact ⟨_,.refl _,.hide (u.step (.lam b))⟩
    | lam a =>
      obtain ⟨_,v,w⟩ := ih a
      exact ⟨_,.lam v,.lam w⟩
  | app f g l k =>
    cases h with
    | hide u => exact ⟨_,.refl _,.hide (u.step (.app f g))⟩
    | app a b =>
      obtain ⟨_,v,w⟩ := l a
      obtain ⟨_,t,u⟩ := k b
      exact ⟨_,.app v t,.app w u⟩
  | root f g l k =>
    cases h with
    | hide u => exact ⟨_,.refl _,.hide (u.step (.root f g))⟩
    | app a b =>
      cases a with
      | hide u => exact ⟨_,.refl _,.hide ((Covered.more u).step (.root f g))⟩
      | lam a =>
        obtain ⟨_,u,v⟩ := l a
        obtain ⟨_,w,z⟩ := k b
        refine ⟨_,.root u w,v.subst ?_⟩
        intro i
        cases i with
        | none => exact z
        | some => exact .var

theorem Keep.liftRed (h : Keep m n) (r : Red n p) : ∃ q, Red m q ∧ Keep q p := by
  induction r generalizing m with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.pull a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step u w,z⟩

#print axioms Keep.liftRed


theorem Covered.noVar {x : A} (h : Covered (var x)) : False := by cases h

theorem Covered.noD (h : Covered (d : T A)) : False := by cases h

theorem Covered.noO (h : Covered (o : T A)) : False := by
  cases h with
  | more d => exact d.noD

theorem Covered.noOne (h : Covered (o ·ₗ t)) : False := by
  cases h with
  | more d => exact d.noO

theorem Covered.noVarOne {x : A} (h : Covered (var x ·ₗ t)) : False := by
  cases h with
  | more d => exact d.noVar

theorem Covered.noVarTwo {x : A} (h : Covered (var x ·ₗ t ·ₗ q)) : False := by
  cases h with
  | more d => exact d.noVarOne

theorem Keep.seeVar {x : A} (h : Keep m (T.var x)) : m = T.var x := by
  cases h with
  | hide a => exact a.noVar.elim
  | var => rfl

theorem Keep.seeD (h : Keep m d) : m = d := by
  cases h with
  | hide a => exact a.noD.elim
  | lam k =>
    cases k with
    | hide u => exact u.noVarOne.elim
    | app a b => rw [a.seeVar,b.seeVar]; rfl

theorem Keep.seeO (h : Keep m o) : m = o := by
  cases h with
  | hide a => exact a.noO.elim
  | app a b => rw [a.seeD,b.seeD]; rfl

theorem Keep.seeOne (h : Keep m (o ·ₗ t)) : ∃ w, m = o ·ₗ w := by
  cases h with
  | hide a => exact a.noOne.elim
  | app a _ => exact ⟨_,congrArg (fun z => z ·ₗ _) a.seeO⟩

def packet (w : T A) (v : T (Option A)) := lam (var none ·ₗ ren some w ·ₗ v)

theorem Keep.seePacket {v : T (Option A)} (h : Keep m (packet o v)) :
    ∃ w, m = packet o w ∧ Keep w v := by
  cases h with
  | hide a => cases a
  | lam k =>
    cases k with
    | hide u => exact u.noVarTwo.elim
    | app u r =>
      cases u with
      | hide a => exact a.noVarOne.elim
      | app a b =>
        rw [a.seeVar]
        have e : Keep _ o := b
        rw [e.seeO]
        exact ⟨_,rfl,r⟩

variable {x y z u v r a b : Closed}
abbrev Body := T (Option Empty)
def f : Body := var none
def fill (x : Closed) (m : Body) := sub (plug x) m

theorem liftFill (x : Closed) (m : Body) (h : Covered x) :
    Keep m (ren some (fill x m)) := by
  rw [fill,renSub]
  have e := (Keep.id m).subst (s := var) (t := fun i => ren some (plug x i))
    (by rintro (_|i); exact .hide (h.rename _); cases i)
  rwa [subId] at e

theorem pullSpecial (h : Covered x) {m : Body} (l : Red (fill x m) r) :
    ∃ q, Red m q ∧ Keep q (ren some r) :=
  (liftFill _ _ h).liftRed (l.map (fun d => d.rename some))

theorem liftOne (h : Covered x) {m : Body} (l : Red (fill x m) (o ·ₗ b)) :
    ∃ q, Red m (o ·ₗ q) := by
  obtain ⟨w,u,g⟩ := pullSpecial h l
  obtain ⟨q,rfl⟩ := Keep.seeOne (t := ren some b) g
  exact ⟨q,u⟩

theorem liftPacket (h : Covered x) {m : Body} (e : Beta (fill x m) (box o y)) :
    ∃ w, Red m (packet o w) := by
  obtain ⟨_,l,u⟩ := churchRosser.mp e
  obtain ⟨w,rfl,d⟩ := binder u
  obtain ⟨_,r,g⟩ := pullSpecial h l
  have s : ∃ t, w = var none ·ₗ o ·ₗ t := by
    change Red (var none ·ₗ o ·ₗ ren some y) w at d
    generalize ey : ren some y = b at d
    clear ey u g l
    generalize e : (var (none : Option Empty) ·ₗ o ·ₗ b) = m' at d
    induction d generalizing b with
    | refl => exact ⟨_,e.symm⟩
    | step a _ ih =>
      cases e
      cases a with
      | app q _ =>
        cases q with
        | app k j =>
          cases k
          cases rigO j
          exact ih _ rfl
  obtain ⟨t,rfl⟩ := s
  obtain ⟨v,rfl,_⟩ := Keep.seePacket (v := ren (Option.map some) t) g
  exact ⟨v,r⟩

#print axioms liftOne
#print axioms liftPacket


theorem plugVar {u : T (Option A)} {x : A} (h : sub (plug o) u = var x) :
    u = var (some x) := by
  cases u with
  | var i =>
    cases i with
    | none => cases h
    | some j => cases h; rfl
  | _ => cases h

theorem widen {u : T (Option A)} {x : A} (h : sub (plug o) u = var x ·ₗ n) :
    ∃ b, u = var (some x) ·ₗ b := by
  cases u with
  | var i => cases i <;> cases h
  | lam => cases h
  | app a b =>
    cases plugVar (app.inj h).1
    exact ⟨_,rfl⟩

theorem signalSwap (k : T A) (w : T (Option A)) (u : T A) {x : A}
    (l : Red (k ·ₗ packet o w) (var x ·ₗ n)) :
    ∃ b, Red (k ·ₗ packet u w) (var x ·ₗ b) := by
  let body := ren some k ·ₗ packet (var none) (ren (Option.map some) w)
  have changeAt (v : T A) : sub (plug v) body = k ·ₗ packet v w := by
    have d : sub (up (plug v)) (ren (Option.map some) w) = w := by
      rw [subRen]
      have h : (fun i : Option A => up (plug v) (Option.map some i)) = var := by
        funext i; cases i <;> rfl
      rw [h,subId]
    simp only [body,packet,sub,cancel,BohmSeed.shift,d,up,plug]
  rw [← changeAt] at l ⊢
  have g : Probes.inert (plug (o : T A)) := by
    rintro (_|i)
    · exact .inr rfl
    · exact .inl ⟨_,rfl⟩
  obtain ⟨p,h,q⟩ := Probes.pullRed g l
  obtain ⟨_,rfl⟩ := widen q
  exact ⟨_,Probes.subRed (plug u) h⟩

theorem varArg {i : A} (d : Red (var i ·ₗ t) m) : ∃ v, m = var i ·ₗ v ∧ Red t v := by
  generalize eq : var i ·ₗ t = k at d
  induction d generalizing t with
  | refl => exact ⟨_,eq.symm,.refl⟩
  | step a _ ih =>
    cases eq
    cases a with
    | app k j =>
      cases k
      obtain ⟨_,e,q⟩ := ih rfl
      exact ⟨_,e,.step j q⟩

def alternative : T A := const (const I)

theorem packetSub (u : T A) (w : T (Option A)) (s : A → T B) :
    sub s (packet u w) = packet (sub s u) (sub (up s) w) := by
  simp only [packet,sub,BohmSeed.shift,up]

def Checks (p : Closed) := ∀ w, Beta (p ·ₗ packet alternative w) I

theorem blocked {m n v : Body} (h : Red (m ·ₗ n) (f ·ₗ v))
    (tag : Beta (fill (wrap z y) n) (box o x))
    (check : Checks (fill (wrap z y) m)) : False := by
  obtain ⟨w,u⟩ := liftPacket (x := wrap z y) .abs tag
  obtain ⟨a,k,b⟩ := Red.confluent (Red.app .refl u) h
  obtain ⟨_,rfl,_⟩ := varArg b
  obtain ⟨_,d⟩ := signalSwap _ _ alternative k
  have r := Probes.subRed (plug (wrap z y)) d
  rw [sub,packetSub,sub] at r
  have q : Beta (layer z _ _) I :=
    (wrapAt _ _ _).symm.trans (r.sound.symm.trans (check _))
  obtain ⟨_,s,l⟩ := churchRosser.mp q
  obtain ⟨_,_,a,_,_⟩ := headOnly _ _ s
  obtain ⟨_,d,_⟩ := binder l
  cases a.symm.trans d

#print axioms signalSwap
#print axioms blocked


def Stream (m : Body) := Fixed o (fill o m) ∧ Fixed (o ·ₗ o) (fill (o ·ₗ o) m)

theorem oneOnly (d : Red (o ·ₗ x) r) : ∃ t, r = o ·ₗ t ∧ Red x t := by
  generalize he : o ·ₗ x = u at d
  induction d generalizing x with
  | refl => exact ⟨_,he.symm,.refl⟩
  | step a _ ih =>
    cases he
    cases a with
    | app k j =>
      cases rigO k
      obtain ⟨_,e,q⟩ := ih rfl
      exact ⟨_,e,.step j q⟩

theorem singleLast (h : Beta (o ·ₗ x) (o ·ₗ y)) : Beta x y := by
  obtain ⟨_,l,s⟩ := churchRosser.mp h
  obtain ⟨_,rfl,u⟩ := oneOnly l
  obtain ⟨_,e,v⟩ := oneOnly s
  cases (app.inj e).2
  exact u.sound.trans v.sound.symm

theorem notSingle (a : CurryRow.Tall x) : ¬ Beta x (o ·ₗ y) := by
  rintro h
  obtain ⟨_,_,p⟩ := a
  obtain ⟨_,l,s⟩ := churchRosser.mp (p.symm.trans h)
  obtain ⟨_,_,rfl,_,_⟩ := headOnly _ _ l
  obtain ⟨_,e,_⟩ := oneOnly s
  cases (app.inj e).1

theorem asSecond {m : Body} (h : fill o m = (Factor.self : Closed)) :
    fill (o ·ₗ o) m = Factor.self := by
  exact (Probes.normalUnchanged (s := plug (o : Closed)) (t := plug (o ·ₗ o : Closed))
    (m := m) (by change normal (fill o m) = true; rw [h]; rfl)
    (by rintro (_|i) q; cases q; cases i)).trans h

theorem opens {m : Body} (h : Stream m) : ∃ n, Red m (f ·ₗ n) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp h.1
  obtain ⟨t,rfl,_⟩ := oneOnly p
  obtain ⟨w,d,e⟩ := Probes.pullRed (s := plug (o : Closed)) (m := m)
    (by rintro (_|i); exact .inr rfl; cases i) q
  cases w with
  | var i =>
    cases i with
    | some i => cases i
    | none => cases e
  | lam => cases e
  | app a b =>
    obtain ⟨g,_⟩ := app.inj e
    cases a with
    | var i =>
      cases i with
      | some i => cases i
      | none => exact ⟨_,d⟩
    | lam => cases g
    | app a c =>
      obtain ⟨u,v⟩ := app.inj g
      have k := Probes.subRed (plug (o ·ₗ o : Closed)) d
      change Red _ ((fill (o ·ₗ o) a ·ₗ fill (o ·ₗ o) c) ·ₗ _) at k
      rw [asSecond u,asSecond v] at k
      exact (notSingle ⟨_,_,h.2.symm⟩ k.sound).elim

#print axioms opens


theorem starts {m n : Body} (path : Red m (f ·ₗ n)) :
    ∃ b, WeakHead.Path m (f ·ₗ b) := by
  obtain ⟨_,u,k⟩ := WeakHead.factor path
  cases k with
  | app a _ =>
    cases a
    exact ⟨_,u⟩

theorem streamStep {m : Body} (h : Stream m) :
    ∃ n, WeakHead.Path m (f ·ₗ n) ∧ Stream n := by
  obtain ⟨_,l⟩ := opens h
  obtain ⟨n,k⟩ := starts l
  have e (x : Closed) : Beta (fill x m) (x ·ₗ fill x n) :=
    (Probes.subRed (plug x) k.red).sound
  refine ⟨_,k,?_,?_⟩
  · have u := singleLast (h.1.trans (e _))
    exact (e _).symm.trans u
  · have u := peelLast (h.2.trans (e _))
    exact (e _).symm.trans u

def beginAt (h : Closed) : Body := ren some h ·ₗ f

theorem beginFill (h a : Closed) : fill a (beginAt h) = h ·ₗ a := by
  rw [fill,beginAt,sub,cancel]
  rfl

theorem beginStream {h : Closed} (k : Chooses h) : Stream (beginAt h) := by
  unfold Stream
  rw [beginFill,beginFill]
  exact ⟨k _,k _⟩

theorem isTall {m : Body} (d : Stream m) (z y : Closed) :
    CurryRow.Tall (fill (wrap z y) m) := by
  obtain ⟨_,p,_⟩ := streamStep d
  exact ⟨_,_,(Probes.subRed (plug (wrap z y)) p.red).sound.trans
    (wrapAt _ _ _)⟩

#print axioms streamStep
#print axioms beginStream
#print axioms isTall


def NoBlock (z y r : Closed) :=
  ∀ {l b n : Body}, Red (l ·ₗ b) (f ·ₗ n) → Below (fill (wrap z y) (l ·ₗ b)) r → False

theorem mustStep {m w n : Body} (path : WeakHead.Path m w) (tail : Red w (f ·ₗ n))
    (safe : NoBlock z y r) (d : Red (fill (wrap z y) m) r) :
    Red (fill (wrap z y) w) r := by
  induction path with
  | refl => exact d
  | step a p ih =>
    rcases Shorten.expose (Canonical.headSub a (plug (wrap z y))) d with u|u
    · have h := Red.step a.par (p.red.trans tail)
      cases a <;> exact (safe h u).elim
    exact ih tail u

theorem layerStep (z y t : Closed) : Head (wrap z y ·ₗ t) (layer z t y) := by
  have d : Head (wrap z y ·ₗ t)
      (sub (plug t) (layer (ren some z) (var none) (ren some y))) := .root
  rw [layerSub,cancel,cancel] at d
  exact d

theorem mustPass {m n : Body} (path : WeakHead.Path m (f ·ₗ n))
    (safe : NoBlock z y r) (d : Red (fill (wrap z y) m) r) :
    Red (layer z (fill (wrap z y) n) y) r := by
  have h := mustStep path .refl safe d
  rcases Shorten.expose (layerStep z y (fill (wrap z y) n)) h with e|e
  · exact (safe (l := f) (b := n) .refl e).elim
  exact e

theorem noEarly (k : Checks u) (tag : Beta v (box o x)) (z y : Closed) :
    NoBlock z y (u ·ₗ v) := by
  intro l b n h d
  change Below (fill (wrap z y) l ·ₗ fill (wrap z y) b) (u ·ₗ v) at d
  cases d with
  | app e g => exact blocked h (g.sound.trans tag) fun w =>
      (Beta.app e.red.sound .refl).trans (k w)

theorem noSpread (z y a b : Closed) : NoBlock z y (o ·ₗ a ·ₗ b) := by
  intro l c n h d
  change Below (fill (wrap z y) l ·ₗ fill (wrap z y) c) (o ·ₗ a ·ₗ b) at d
  cases d with
  | app e _ =>
    obtain ⟨q,g⟩ := liftOne (x := wrap z y) .abs e.red
    have i := (Probes.subRed (plug (o : Closed)) ((Red.app g (Red.refl (m := c))))).sound
    have j := (Probes.subRed (plug (o : Closed)) h).sound
    exact notSingle ⟨_,_,i⟩ j

#print axioms mustPass
#print axioms noEarly
#print axioms noSpread


def word (h z y : T A) := h ·ₗ wrap z y
def ready (h z y w : T A) :=
  fst w ·ₗ word h z y ·ₗ ring z (word h z y) y

def job (c : Bool) (h z l w : T A) :=
  ready h (CurryRow.field c z (l ·ₗ l ·ₗ w)) (l ·ₗ l ·ₗ w) w
def wait (c : Bool) (h z l : T A) :=
  lam (job c (ren some h) (ren some z) (ren some l) (var none))
def go (c : Bool) (h z : T A) :=
  lam (wait c (ren some h) (ren some z) (var none))
def run (c : Bool) (h z : T A) := go c h z ·ₗ go c h z

theorem readySub (h z y w : T A) (s : A → T B) :
    sub s (ready h z y w) = ready (sub s h) (sub s z) (sub s y) (sub s w) := by
  simp only [ready,fst,sub,word,wrapSub,ring,holdSub,Loom.subRow,K,I,up,ren]

theorem jobSub (c : Bool) (h z l w : T A) (s : A → T B) :
    sub s (job c h z l w) = job c (sub s h) (sub s z) (sub s l) (sub s w) := by
  cases c <;> simp only [job,CurryRow.field,Bool.false_eq_true,if_false,if_true,readySub,sub]

theorem waitSub (c : Bool) (h z l : T A) (s : A → T B) :
    sub s (wait c h z l) = wait c (sub s h) (sub s z) (sub s l) := by
  simp only [wait,sub,jobSub,BohmSeed.shift,up]

theorem goSub (c : Bool) (h z : T A) (s : A → T B) :
    sub s (go c h z) = go c (sub s h) (sub s z) := by
  simp only [go,sub,waitSub,BohmSeed.shift,up]

theorem goStep (c : Bool) (h z : T A) :
    Head (run c h z) (wait c h z (go c h z)) := by
  have t : Head (run c h z)
    (sub (plug (go c h z)) (wait c (ren some h) (ren some z) (var none))) := .root
  rw [waitSub,cancel,cancel] at t
  exact t

theorem jobStep (c : Bool) (h z w : T A) :
    Head (wait c h z (go c h z) ·ₗ w)
      (ready h (CurryRow.field c z (run c h z ·ₗ w)) (run c h z ·ₗ w) w) := by
  have t : Head (wait c h z (go c h z) ·ₗ w)
    (sub (plug w) (job c (ren some h) (ren some z) (ren some (go c h z)) (var none))) := .root
  rw [jobSub,cancel,cancel,cancel] at t
  exact t

theorem goPath (c : Bool) (h z w : T A) :
    WeakHead.Path (run c h z ·ₗ w)
      (ready h (CurryRow.field c z (run c h z ·ₗ w)) (run c h z ·ₗ w) w) :=
  .step (.left (goStep _ _ _)) (.step (jobStep _ _ _ _) .refl)

theorem readPacket (u : Closed) (v : Body) : Beta (fst (packet u v)) u := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel]
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem checkRun (c : Bool) (h z : Closed) : Checks (run c h z) := by
  intro w
  apply (goPath _ _ _ _).red.sound.trans
  apply (Beta.app (Beta.app (readPacket _ _) .refl) .refl).trans
  exact (Beta.app (constApply _ _) .refl).trans (constApply _ _)

#print axioms checkRun


variable {h s w : Closed}

def Z (h : Closed) := run true h I ·ₗ box o I
def V (h x : Closed) := run false h (Z h) ·ₗ box o (box I x)
def problem (h : Closed) := sel h (Z h)

inductive Shape (h : Closed) : Closed → Closed → Prop where
  | start : Shape h I (Z h)
  | tagged (x : Closed) : Shape h (box I x) (V h x)

theorem reaches (g : Shape h s y) :
    WeakHead.Path y (ready h (Z h) y (box o s)) := by
  cases g with
  | start => exact goPath true h I _
  | tagged x => exact goPath false h (Z h) _

theorem goes (g : Shape h s y) :
    Beta y (layer (Z h) (word h (Z h) y) y) :=
  (reaches g).red.sound.trans (.app (.app (fstBox _ _) .refl) .refl)

theorem isHit (d : Chooses h) (g : Shape h s y) : Hit h (Z h) y :=
  (CurryRow.atPoint d _ _).trans (goes g).symm

theorem anchorChoice (d : Chooses h) : Beta (h ·ₗ fresh (Z h)) (Z h) := by
  have b : Beta (wrap (Z h) (Z h)) (fresh (Z h)) := .lam (.app .refl (link _ _).symm)
  exact (Beta.app .refl b.symm).trans (isHit d .start)

theorem anchorFixed (d : Chooses h) : Fixed (problem h) (fresh (Z h)) :=
  CurryRow.special (anchorChoice d)

theorem witnessFixed (d : Chooses h) (x : Closed) : Fixed (problem h) (wrap (Z h) (V h x)) :=
  CurryRow.pull (isHit d (.tagged x))

theorem vTall (h x : Closed) : CurryRow.Tall (V h x) := ⟨_,_,goes (.tagged x)⟩
theorem zTall (h : Closed) : CurryRow.Tall (Z h) := ⟨_,_,goes .start⟩

theorem noTallLam {b : Body} (g : CurryRow.Tall x) : ¬ Beta x (lam b) := by
  intro u
  obtain ⟨_,_,e⟩ := g
  obtain ⟨_,a,l⟩ := churchRosser.mp (e.symm.trans u)
  obtain ⟨_,_,d,_,_⟩ := headOnly _ _ a
  obtain ⟨_,v,_⟩ := binder l
  cases d.symm.trans v

theorem stopId (g : Checks u) (l : Beta u (o ·ₗ a)) : False :=
  noTallLam ⟨_,_,Beta.app l .refl⟩ (g (var none))

theorem switchCheck (d : Beta u v) (g : Checks v) : Checks u :=
  fun w => (Beta.app d .refl).trans (g w)

#print axioms anchorChoice
#print axioms anchorFixed
#print axioms witnessFixed
#print axioms stopId


theorem toO (d : Beta x o) : Red x o := by
  obtain ⟨_,u,v⟩ := churchRosser.mp d
  rwa [Rigid.eq rigO v] at u

theorem appShape (d : Beta u o) (l : Red (u ·ₗ a ·ₗ b) r) :
    ∃ v w t, r = v ·ₗ w ·ₗ t ∧ Beta v o ∧ Red b t := by
  generalize he : u ·ₗ a ·ₗ b = z at l
  induction l generalizing u a b with
  | refl => exact ⟨_,_,_,he.symm,d,.refl⟩
  | step q _ ih =>
    cases he
    cases q with
    | app k j =>
      cases k with
      | app m _ =>
        obtain ⟨_,_,_,e,f,g⟩ := ih (m.sound.symm.trans d) rfl
        exact ⟨_,_,_,e,f,.step j g⟩
      | root =>
        obtain ⟨_,e,_⟩ := binder (toO d)
        cases e

def Early (t r : Closed) :=
  ∃ k w, r = k ·ₗ w ∧ Checks k ∧ Beta w (box o t)
def Late (h y r : Closed) :=
  ∃ u a p, r = u ·ₗ a ·ₗ p ∧ Beta u o ∧ Red (ring (Z h) (word h (Z h) y) y) p

theorem goCases (c : Bool) (h z s : Closed) (v : Red (run c h z ·ₗ box o s) r) :
    Early s r ∨ Red (ready h (CurryRow.field c z (run c h z ·ₗ box o s))
      (run c h z ·ₗ box o s) (box o s)) r := by
  rcases beforeRoot (.step (goStep c h z) .refl)
      (jobStep c h z (box o s)) v with ⟨_,_,u,k,d⟩|u
  · exact .inl ⟨_,_,u,switchCheck k (checkRun _ _ _),d.sound.symm⟩
  exact .inr u

theorem pieces (g : Shape h s y) (l : Red y r) : Early s r ∨ Late h y r := by
  have v : Early s r ∨ Red (ready h (Z h) y (box o s)) r := by
    cases g with
    | start => exact goCases true h I I l
    | tagged k => exact goCases false h (Z h) (box I k) l
  rcases v with v|v
  · exact .inl v
  exact .inr (appShape (fstBox _ _) v)

theorem earlyOnly (d : Early s r) (g : Early w r) : Beta s w := by
  obtain ⟨_,_,rfl,_,a⟩ := d
  obtain ⟨_,_,e,_,b⟩ := g
  cases (app.inj e).2
  exact (project (a.symm.trans b)).2

theorem mixed (d : Early s r) (g : Late h y r) : False := by
  obtain ⟨_,_,rfl,a,_⟩ := d
  obtain ⟨_,_,_,e,p,_⟩ := g
  cases (app.inj e).1
  exact stopId a (.app p .refl)

#print axioms pieces
#print axioms earlyOnly
#print axioms mixed


open CurryRow (badId badHold atIndex Clear clearVia headClear)

theorem clearEndpoint (l : Red (V h x) r) {k a : Closed} (e : r = k ·ₗ a) :
    Clear k ∨ Beta a (box o (box I x)) := by
  cases e
  rcases pieces (.tagged x) l with ⟨_,_,u,_,d⟩|⟨_,_,_,u,v,_⟩
  · cases (app.inj u).2
    exact .inr d
  cases (app.inj u).1
  exact .inl (clearVia (.app v .refl) (headClear _))

variable {t : Closed}

theorem clean (e0 : Red (V h x) r) (d : ¬ Beta (box o (box I x)) t) (u : Red (I ·ₗ t) r) :
    Red t r := by
  have a : Head (I ·ₗ t) t := .root
  rcases Shorten.expose a u with k|k
  · cases k with
    | app f g =>
      rcases clearEndpoint e0 rfl with e|e
      · exact (badId e f.red.sound.symm).elim
      exact (d (e.symm.trans g.sound.symm)).elim
  exact k

theorem cleanHold (e0 : Red (V h x) r) (d : ¬ Beta (box o (box I x)) t)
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

theorem peelLiteral (e0 : Red (V h x) r) (d : ¬ Beta (box o (box I x)) a)
    (l : Select.Literal (paper (Z h) a) v) (g : Red v r) :
    Red a r ∨ Red (Z h) r := by
  obtain ⟨k,rfl|rfl⟩ := l
  · left
    rw [Stage.entry,Select.indexLift] at g
    change Red (closedIn I ·ₗ closedIn (Stages.index (paper (Z h) a) k)) r at g
    rw [closedSelf,closedSelf] at g
    have e := clean e0 (fun u => d (u.trans (atIndex (Z h) a k))) g
    clear g
    induction k with
    | zero => exact e
    | succ k ih => exact ih (clean e0 (fun u => d (u.trans (atIndex (Z h) a k))) e)
  · right
    rw [Stage.twice,Select.indexLift] at g
    change Red (closedIn I ·ₗ (closedIn (hold (Z h)) ·ₗ
      closedIn (Stages.index (paper (Z h) a) k))) r at g
    rw [closedSelf,closedSelf,closedSelf] at g
    have s := clean e0 (fun u => noTallLam (zTall h) (u.trans (constApply _ _)).symm) g
    exact cleanHold e0 (fun u => d (u.trans (atIndex _ _ _))) s


#print axioms clearEndpoint
#print axioms peelLiteral


inductive Source (h s : Closed) : Closed → Prop where
  | raw {y : Closed} : Shape h s y → Source h s y
  | residual {y : Closed} {m : Body} :
      Shape h s y → Stream m → Source h s (fill (wrap (Z h) y) m)

def Falls (h s x r : Closed) :=
  (∃ t, Source h s t ∧ Drop (V h x) t r) ∨ Drop (V h x) (Z h) r

theorem readRows (g : Shape h s y) {p : Closed} {m : Body} (d : Stream m)
    (l : Red (ring (Z h) a (V h x)) p)
    (j : Red (ring (Z h) (fill (wrap (Z h) y) m) y) p)
    (sm : bsize p < bsize r) : Falls h s x r := by
  rw [ringClosed] at l j
  obtain ⟨_,_,k,u,v,lt⟩ := closedTwoListLook _ _ _ _ _ l j
  have t := Nat.lt_trans lt sm
  rcases k with rfl|b
  · exact .inl ⟨_,.raw g,_,u,v,t⟩
  rcases peelLiteral u (fun e => noTallLam (isTall d _ _) e.symm) b v with z|z
  · exact .inl ⟨_,.residual g d,_,u,z,t⟩
  exact .inr ⟨_,u,z,t⟩

theorem compareLate (k : Chooses h) (g : Shape h s y)
    (l : Late h (V h x) r) (j : Late h y r) : Falls h s x r := by
  obtain ⟨_,_,_,rfl,_,a⟩ := l
  obtain ⟨_,_,_,e,_,b⟩ := j
  cases (app.inj e).2
  apply readRows g (beginStream k) a _ (by rw [bsize]; omega)
  rw [beginFill]
  exact b

theorem denyEarly {m : Body} (d : Stream m) (l : Early s r)
    (j : Red (fill (wrap z y) m) r) : False := by
  obtain ⟨_,_,rfl,k,p⟩ := l
  obtain ⟨_,u,_⟩ := streamStep d
  have v := mustPass u (noEarly k p _ _) j
  obtain ⟨_,_,e,_,_⟩ := headOnly _ _ v
  cases (app.inj e).1
  exact stopId k .refl

theorem compareResidual {m : Body} (g : Shape h s y) (d : Stream m)
    (l : Late h (V h x) r)
    (j : Red (fill (wrap (Z h) y) m) r) : Falls h s x r := by
  obtain ⟨_,_,_,rfl,v,l⟩ := l
  obtain ⟨_,p,n⟩ := streamStep d
  have w := j.trans (Red.app (Red.app (toO v) .refl) .refl)
  have e := mustPass p (noSpread _ _ _ _) w
  obtain ⟨_,_,q,_,u⟩ := headOnly _ _ e
  cases (app.inj q).2
  exact readRows g n l u (by rw [bsize]; omega)

#print axioms readRows
#print axioms compareLate
#print axioms denyEarly
#print axioms compareResidual


theorem split (d : Chooses h) (g : Source h s y) (l : Red (V h x) r) (j : Red y r) :
    Beta (box I x) s ∨ Falls h s x r := by
  cases g with
  | raw a =>
    rcases pieces (.tagged x) l with u|u <;> rcases pieces a j with v|v
    · exact .inl (earlyOnly u v)
    · exact (mixed u v).elim
    · exact (mixed v u).elim
    exact .inr (compareLate d a u v)
  | residual a b =>
    rcases pieces (.tagged x) l with u|u
    · exact (denyEarly b u j).elim
    exact .inr (compareResidual a b u j)

theorem uniqueTag (d : Chooses h) {s y r : Closed}
    (g : Source h s y) (l : Red (V h x) r) (j : Red y r) :
    Beta (box I x) s := by
  rcases split d g l j with a|⟨_,q,_,u,v,lt⟩|⟨_,u,v,lt⟩
  · exact a
  · exact uniqueTag d q u v
  exact (CurryRow.pairNeI _ (uniqueTag d (.raw .start) u v)).elim
termination_by bsize r
decreasing_by all_goals exact lt

theorem away (d : Chooses h) (x : Closed) : ¬ Beta (V h x) (Z h) := by
  intro e
  obtain ⟨_,l,j⟩ := churchRosser.mp e
  exact CurryRow.pairNeI _ (uniqueTag d (.raw .start) l j)

theorem different (d : Chooses h) (x y : Closed) (e : Beta (V h x) (V h y)) :
    Beta x y := by
  obtain ⟨_,l,j⟩ := churchRosser.mp e
  exact (project (uniqueTag d (.raw (.tagged y)) l j)).2

#print axioms split
#print axioms uniqueTag
#print axioms away
#print axioms different


def courier (h : Closed) : Closed :=
  lam (wrap (ren some (Z h)) (ren some (run false h (Z h)) ·ₗ box o (box I (var none))))

theorem courierAt (h x : Closed) : Beta (courier h ·ₗ x) (wrap (Z h) (V h x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,cancel,sub,cancel,Injective.subBox,Injective.subBox]
  exact .refl

theorem couriers (d : Chooses h) (x y : Closed) :
    Fixed (problem h) (courier h ·ₗ x) ∧ ¬ Beta (courier h ·ₗ x) (fresh (Z h)) ∧
    (Beta (courier h ·ₗ x) (courier h ·ₗ y) ↔ Beta x y) := by
  constructor
  · have u := courierAt h x
    exact (Beta.app .refl u).trans ((witnessFixed d x).trans u.symm)
  constructor
  · intro l
    have e : Beta (wrap (Z h) (Z h)) (fresh (Z h)) := .lam (.app .refl (link _ _).symm)
    exact away d x ((wrapKernel _ _ _).mp (((courierAt h x).symm.trans l).trans e.symm))
  constructor
  · intro u
    exact different d x y ((wrapKernel _ _ _).mp
      (((courierAt h x).symm.trans u).trans (courierAt h y)))
  · exact Beta.app .refl

theorem many (d : Chooses h) : Infinite (problem h) :=
  ⟨fun i => courier h ·ₗ witness i,
    fun _ => (couriers d _ I).1,
    fun i j l => witnessDistinct i j ((couriers d _ _).2.2.mp l)⟩

theorem every (h : Closed) (d : Chooses h) :
    ∃ z p : Closed, Beta (h ·ₗ fresh z) z ∧ Fixed (sel h z) (fresh z) ∧
      (∀ x y, Fixed (sel h z) (p ·ₗ x) ∧ ¬ Beta (p ·ₗ x) (fresh z) ∧
        (Beta (p ·ₗ x) (p ·ₗ y) ↔ Beta x y)) ∧ Infinite (sel h z) :=
  ⟨Z h,courier h,anchorChoice d,anchorFixed d,couriers d,many d⟩

#print axioms courierAt
#print axioms couriers
#print axioms many
#print axioms every

end FrontierResearch.Cloak
```
