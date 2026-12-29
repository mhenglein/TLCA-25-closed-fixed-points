# When can two labels have the same fixed value? · Lean input

29 December 2026 · [Reproduction](twin-replay.md)

[Proof](twin.md). This is the appended fragment. Prepend the Flexible import and the combined [Veil20](Veil20.md) input. Inspect disjoint, Paint.lift, fully, meet, subjoin, shrink, exactFibres, kernel, nonAnchor, mustCollapse and otherwiseInfinite. Full input SHA-256 `739332f55d202f219776e5f59ebd3e59a20aa0ec4c9b44d30fcfb0750720f78a`.

SHA-256 `828ab05719fa828a7c4c300ca43710b50a7addca90621d6a23efbe64edf80fdd`

```lean
namespace FrontierResearch.Twin
open T Factor Recurrence FixedTraces Shorten WeakHead Bohm FreshLink
open Cloak (Stream streamStep Body beginStream)
open CurryRow (Chooses)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {m n p q l t : T A} {f i : A} {u v : T B} {z x y : Closed}


inductive Can (f : A) : Nat → T A → Prop where
  | zero {m : T A} : Can f 0 m
  | step {n : Nat} {a b : T A} : WeakHead.Path a (var f ·ₗ b) →
      Can f n b → Can f (n+1) a

def Live (f : A) (m : T A) := ∀ n : Nat, Can f n m

theorem canStream {a : Body} (d : Stream a) : Live none a := by
  intro n
  induction n generalizing a with
  | zero => exact .zero
  | succ n ih =>
    obtain ⟨_,u,v⟩ := streamStep d
    exact .step u (ih v)

theorem varFactor (d : Red m (var f ·ₗ p)) :
    ∃ b, WeakHead.Path m (var f ·ₗ b) ∧ Red b p := by
  obtain ⟨_,u,k⟩ := WeakHead.factor d
  cases k with
  | app a j =>
    cases a
    exact ⟨_,u,j⟩


theorem Can.move {k : Nat} (a : Can f k m) (e : Beta m n) : Can f k n := by
  induction a generalizing n with
  | zero => exact .zero
  | step p _ ih =>
    obtain ⟨_,u,v⟩ := churchRosser.mp (e.symm.trans p.red.sound)
    obtain ⟨_,rfl,h⟩ := Cloak.varArg v
    obtain ⟨_,w,t⟩ := varFactor u
    exact .step w (ih (h.sound.trans t.sound.symm))

theorem Live.move (a : Live f m) (e : Beta m n) : Live f n :=
  fun k => (a k).move e

theorem Live.tail (a : Live f (var f ·ₗ m)) : Live f m := by
  intro k
  cases a (k+1) with
  | step p j =>
    obtain ⟨_,e,q⟩ := Cloak.varArg p.red
    cases (app.inj e).2
    exact j.move q.sound.symm

theorem Can.subst {k : Nat} (a : Can f k m) {g : B} (s : A → T B) (h : s f = var g) :
    Can g k (sub s m) := by
  induction a with
  | zero => exact .zero
  | step p _ ih =>
    have u := Canonical.pathSub p s
    rw [sub,sub,h] at u
    exact .step u ih

def Possible (f : A) (m : T A) :=
  ∃ s : A → Body, s f = Cloak.f ∧ Live none (sub s m)

theorem Living (a : Live f m) : Possible f m :=
  ⟨fun _ => Cloak.f,rfl,fun k => (a k).subst _ rfl⟩

theorem Possible.back {g : B} {s : A → T B} (h : s f = var g)
    (u : Possible g (sub s m)) : Possible f m := by
  obtain ⟨t,d,l⟩ := u
  rw [subSub] at l
  exact ⟨_,by rw [h]; exact d,l⟩

theorem Possible.renBack {g : B} {s : A → B} (h : s f = g)
    (u : Possible g (ren s m)) : Possible f m := by
  obtain ⟨t,d,l⟩ := u
  rw [subRen] at l
  exact ⟨_,by rw [h]; exact d,l⟩

#print axioms Can.move
#print axioms Possible.back


inductive Clash : {A : Type} → A → T A → T A → Prop where
  | free {A : Type} {f i : A} : i ≠ f → Clash f (var i) (var i)
  | lam {A : Type} {f : A} {a b : T (Option A)} :
      Clash (some f) a b → Clash f (lam a) (lam b)
  | app {A : Type} {f : A} {a b c d : T A} :
      Clash f a b → Clash f c d → Clash f (a ·ₗ c) (b ·ₗ d)
  | onlyL {A : Type} {f : A} {a b c : T A} :
      Clash f (var f ·ₗ a) (o ·ₗ b ·ₗ c)
  | onlyR {A : Type} {f : A} {a b c : T A} :
      Clash f (o ·ₗ b ·ₗ c) (var f ·ₗ a)
  | both {A : Type} {f : A} {a b : T A} :
      (Possible f a → Possible f b → False) → Clash f (var f ·ₗ a) (var f ·ₗ b)

theorem Clash.rename (d : Clash f m n) {g : B} (s : A → B)
    (e : s f = g) (k : ∀ i, i ≠ f → s i ≠ g) : Clash g (ren s m) (ren s n) := by
  induction d generalizing B with
  | free u => exact .free (k _ u)
  | app _ _ a b => exact .app (a _ e k) (b _ e k)
  | lam _ ih =>
    refine .lam (ih (Option.map s) (by simp [e]) ?_)
    rintro (_|i) u
    · simp
    simpa using k i (by simpa using u)
  | onlyL => cases e; exact .onlyL
  | onlyR => cases e; exact .onlyR
  | both j =>
    cases e
    exact .both fun a b => j (Possible.renBack rfl a) (Possible.renBack rfl b)

theorem Clash.subst (d : Clash f m n) {g : B} {s t : A → T B}
    (e : s f = var g) (v : t f = var g)
    (k : ∀ i, i ≠ f → Clash g (s i) (t i)) : Clash g (sub s m) (sub t n) := by
  induction d generalizing B with
  | free u => exact k _ u
  | app _ _ a b => exact .app (a e v k) (b e v k)
  | lam _ ih =>
    refine .lam (ih (s := up s) (t := up t) (by simp [up,e,ren]) (by simp [up,v,ren]) ?_)
    rintro (_|i) u
    · exact .free (by simp)
    exact (k i (by simpa using u)).rename some rfl fun _ h => by simpa using h
  | onlyL => rw [sub,sub,e]; exact .onlyL
  | onlyR => simp only [sub,v]; exact .onlyR
  | both j =>
    simp only [sub,e,v]
    exact .both fun a b => j (Possible.back e a) (Possible.back v b)

#print axioms Clash.subst


theorem Clash.root {a b : T (Option A)} (l : Clash (some f) a b)
    (j : Clash f m n) : Clash f (sub (plug m) a) (sub (plug n) b) := by
  apply l.subst (s := plug m) (t := plug n) (g := f) rfl rfl
  rintro (_|i) d
  · exact j
  exact .free (by simpa using d)

theorem inertHead (x y : T A) : Head (o ·ₗ x ·ₗ y) (o ·ₗ x ·ₗ y) :=
  .left (.left .root)

theorem Clash.head (d : Clash f m n) (h : Head m p) : ∃ t, Red n t ∧ Clash f p t := by
  induction d with
  | free => cases h
  | lam => cases h
  | both | onlyL => cases h with | left k => cases k
  | onlyR =>
    cases h.det (inertHead _ _)
    exact ⟨_,.refl,.onlyR⟩
  | app a b ih _ =>
    cases h with
    | left k =>
      obtain ⟨_,l,q⟩ := ih k
      exact ⟨_,Red.app l .refl,.app q b⟩
    | root =>
      cases a with
      | lam u => exact ⟨_,.step (.root (.refl _) (.refl _)) .refl,.root u b⟩

theorem Clash.trace (d : Clash f m n) (h : WeakHead.Path m p) :
    ∃ t, Red n t ∧ Clash f p t := by
  induction h generalizing n with
  | refl => exact ⟨_,.refl,d⟩
  | step k _ ih =>
    obtain ⟨_,l,g⟩ := d.head k
    obtain ⟨_,u,v⟩ := ih g
    exact ⟨_,l.trans u,v⟩

theorem noLive (f : A) (a b : T A) : ¬ Live f (o ·ₗ a ·ₗ b) := by
  intro u
  cases u 1 with
  | step p _ =>
    have t : ∀ {m n : T A}, WeakHead.Path m n → Head m m → n = m := by
      intro m n h u
      induction h with
      | refl => rfl
      | step k _ ih =>
        cases k.det u
        exact ih u
    cases t p (inertHead _ _)

theorem disjoint (d : Clash f m n) (x : Live f m) (y : Live f n) : False := by
  cases x 1 with
  | step p _ =>
    obtain ⟨_,l,g⟩ := d.trace p
    have u := (x.move p.red.sound).tail
    have v := y.move l.sound
    cases g with
    | app a _ => cases a with | free e => exact e rfl
    | onlyL => exact noLive _ _ _ v
    | both a => exact a (Living u) (Living v.tail)

#print axioms disjoint


theorem betaSub (s : A → T B) (d : Beta m n) : Beta (sub s m) (sub s n) := by
  obtain ⟨_,u,v⟩ := churchRosser.mp d
  exact (Probes.subRed s u).sound.trans (Probes.subRed s v).sound.symm

theorem closedRen (x : Closed) (r : A → B) :
    ren r (closedIn x) = closedIn x := by
  rw [closedIn,renRen,closedIn]
  have e : (fun i : Empty => r (Empty.elim i)) = (@Empty.elim B) := by
    funext i; cases i
  rw [e]

def Rung (z x : Closed) (a l : T A) :=
  ∃ b, Beta b a ∧ Red (ring (closedIn z) b (closedIn x)) l

inductive Paint (z x : Closed) : {A : Type} → A → T A → T A → Prop where
  | free {A : Type} {f i : A} : i ≠ f → Paint z x f (var i) (var i)
  | lam {A : Type} {f : A} {a b : T (Option A)} :
      Paint z x (some f) a b → Paint z x f (lam a) (lam b)
  | app {A : Type} {f : A} {a b c d : T A} :
      Paint z x f a b → Paint z x f c d → Paint z x f (a ·ₗ c) (b ·ₗ d)
  | see {A : Type} {f : A} {p a l : T A} :
      Paint z x f p a → Rung z x a l → Paint z x f (var f ·ₗ p) (o ·ₗ a ·ₗ l)

theorem subR (z b x : T A) (s : A → T B) :
    sub s (ring z b x) = ring (sub s z) (sub s b) (sub s x) := by
  simp only [ring,I,sub,up,Loom.subRow,holdSub]

theorem Rung.subst (a : Rung z x m l) (s : A → T B) :
    Rung z x (sub s m) (sub s l) := by
  obtain ⟨_,e,q⟩ := a
  refine ⟨_,betaSub s e,?_⟩
  have t := Probes.subRed s q
  rwa [subR,closedSub,closedSub] at t

theorem Rung.rename (a : Rung z x m l) (s : A → B) :
    Rung z x (ren s m) (ren s l) := by
  rw [BohmSeed.renAsSub,BohmSeed.renAsSub]
  exact a.subst _

theorem Paint.rename (d : Paint z x f m n) {g : B} (s : A → B)
    (e : s f = g) (k : ∀ i, i ≠ f → s i ≠ g) : Paint z x g (ren s m) (ren s n) := by
  induction d generalizing B with
  | free u => exact .free (k _ u)
  | app _ _ a b => exact .app (a _ e k) (b _ e k)
  | lam _ ih =>
    refine .lam (ih (Option.map s) (by simp [e]) ?_)
    rintro (_|i) u
    · simp
    simpa using k i (by simpa using u)
  | see _ h ih =>
    cases e
    exact .see (ih _ rfl k) (h.rename _)

theorem Paint.subst (d : Paint z x f m n) {g : B} {s t : A → T B}
    (e : s f = var g) (k : ∀ i, i ≠ f → Paint z x g (s i) (t i)) :
    Paint z x g (sub s m) (sub t n) := by
  induction d generalizing B with
  | free u => exact k _ u
  | app _ _ a b => exact .app (a e k) (b e k)
  | lam _ ih =>
    refine .lam (ih (s := up s) (t := up t) (by simp [up,e,ren]) ?_)
    rintro (_|i) u
    · exact .free (by simp)
    exact (k i (by simpa using u)).rename some rfl fun _ h => by simpa using h
  | see _ h ih =>
    rw [sub,sub,e]
    exact .see (ih e k) (h.subst _)

#print axioms Paint.subst


theorem Paint.root {a b : T (Option A)} (l : Paint z x (some f) a b)
    (j : Paint z x f m n) : Paint z x f (sub (plug m) a) (sub (plug n) b) := by
  apply l.subst (s := plug m) (t := plug n) (g := f) rfl
  rintro (_|i) d
  · exact j
  exact .free (by simpa using d)

theorem Paint.pull (a : Paint z x f m n) (u : Par n t) :
    ∃ b, Par m b ∧ Paint z x f b t := by
  induction a with
  | free e =>
    cases u
    exact ⟨_,.var _,.free e⟩
  | lam _ ih =>
    cases u with
    | lam j =>
      obtain ⟨_,k,d⟩ := ih j
      exact ⟨_,.lam k,.lam d⟩
  | app a _ ih jh =>
    cases u with
    | app p q =>
      obtain ⟨_,h,e⟩ := ih p
      obtain ⟨_,k,d⟩ := jh q
      exact ⟨_,.app h k,.app e d⟩
    | root p q =>
      obtain ⟨_,h,e⟩ := ih (.lam p)
      obtain ⟨_,k,d⟩ := jh q
      cases a with
      | lam =>
        cases h with
        | lam v =>
          cases e with
          | lam w => exact ⟨_,.root v k,.root w d⟩
  | see j h ih =>
    cases u with
    | app r s =>
      cases r with
      | app o0 u =>
        cases rigO o0
        obtain ⟨_,p,q⟩ := ih u
        obtain ⟨_,e,t⟩ := h
        exact ⟨_,.app (.refl _) p,.see q ⟨_,e.trans u.sound,t.trans (.step s .refl)⟩⟩

theorem Paint.lift (a : Paint z x f m n) (u : Red n t) :
    ∃ b, Red m b ∧ Paint z x f b t := by
  induction u generalizing m with
  | refl => exact ⟨_,.refl,a⟩
  | step k _ ih =>
    obtain ⟨_,p,q⟩ := a.pull k
    obtain ⟨_,l,h⟩ := ih q
    exact ⟨_,.step p l,h⟩

theorem unD (a : Paint z x f m d) : m = d := by
  cases a with
  | lam g =>
    cases g with
    | app k j =>
      cases k
      cases j
      rfl

theorem unO (a : Paint z x f m o) : m = o := by
  cases a with
  | app k j => rw [unD k,unD j,o]

theorem unOne (a : Paint z x f m (o ·ₗ n)) : ∃ t, m = o ·ₗ t := by
  cases a with
  | app k _ => rw [unO k]; exact ⟨_,rfl⟩

#print axioms Paint.lift
#print axioms unOne


inductive Spine (i : A) : T A → Prop where
  | start : Spine i (var i)
  | next {m n : T A} : Spine i m → Spine i (m ·ₗ n)

def Local (f : A) (m : T A) := ∃ i, i ≠ f ∧ Spine i m

theorem Local.app (h : Local f m) (n : T A) : Local f (m ·ₗ n) := by
  obtain ⟨_,q,e⟩ := h
  exact ⟨_,q,.next e⟩

theorem Paint.local (a : Paint z x f m n) (l : Local f m) : Local f n := by
  obtain ⟨i,u,l⟩ := l
  induction l generalizing n with
  | start =>
    cases a
    exact ⟨_,u,.start⟩
  | next g ih =>
    cases a with
    | app j _ => exact (ih j).app _
    | see =>
      cases g
      exact (u rfl).elim

theorem Paint.head (a : Paint z x f m n) (h : Head m p) :
    ∃ t, Red n t ∧ Paint z x f p t := by
  induction a with
  | free | lam => cases h
  | see => cases h with | left k => cases k
  | app a j ih _ =>
    cases h with
    | left k =>
      obtain ⟨_,l,q⟩ := ih k
      exact ⟨_,Red.app l .refl,.app q j⟩
    | root =>
      cases a with
      | lam u => exact ⟨_,.step (.root (.refl _) (.refl _)) .refl,.root u j⟩

theorem Paint.trace (a : Paint z x f m n) (h : WeakHead.Path m p) :
    ∃ t, Red n t ∧ Paint z x f p t := by
  induction h generalizing n with
  | refl => exact ⟨_,.refl,a⟩
  | step k _ ih =>
    obtain ⟨_,l,g⟩ := a.head k
    obtain ⟨_,u,v⟩ := ih g
    exact ⟨_,l.trans u,v⟩

theorem liftHead {s : A → T B} {g : B} (e : s f = var g) (d : Head (sub s m) u) :
    (∃ n, Head m n ∧ sub s n = u) ∨ Local f m := by
  generalize eq : sub s m = w at d
  induction d generalizing m with
  | root =>
    cases m with
    | var i =>
      exact .inr ⟨i,(fun k => by cases k; cases e.symm.trans eq),.start⟩
    | lam => cases eq
    | app l a =>
      obtain ⟨t,rfl⟩ := app.inj eq
      cases l with
      | var i =>
        exact .inr ⟨i,(fun k => by cases k; cases e.symm.trans t),.next .start⟩
      | app => cases t
      | lam =>
        cases lam.inj t
        exact .inl ⟨_,.root,by rw [contractSub]⟩
  | left h ih =>
    cases m with
    | var i =>
      exact .inr ⟨i,(fun k => by cases k; cases e.symm.trans eq),.start⟩
    | lam => cases eq
    | app l a =>
      obtain ⟨t,rfl⟩ := app.inj eq
      rcases ih t with ⟨_,q,j⟩|q
      · exact .inl ⟨_,.left q,by rw [sub,j]⟩
      exact .inr (q.app _)

#print axioms Paint.trace
#print axioms liftHead


theorem liftPath {s : A → T B} {g : B} (e : s f = var g)
    (d : WeakHead.Path (sub s m) u) :
    (∃ n, WeakHead.Path m n ∧ sub s n = u) ∨
    (∃ n, WeakHead.Path m n ∧ Local f n) := by
  generalize eq : sub s m = w at d
  induction d generalizing m with
  | refl => exact .inl ⟨_,.refl,eq⟩
  | step a _ ih =>
    cases eq
    rcases liftHead e a with ⟨_,p,j⟩|q
    · rcases ih j with ⟨_,k,v⟩|⟨_,k,v⟩
      · exact .inl ⟨_,.step p k,v⟩
      exact .inr ⟨_,.step p k,v⟩
    exact .inr ⟨_,.refl,q⟩

theorem liftReady {s : A → T B} {g : B} (e : s f = var g)
    (d : sub s m = var g ·ₗ u) :
    (∃ t, m = var f ·ₗ t ∧ sub s t = u) ∨ Local f m := by
  cases m with
  | var i =>
    exact .inr ⟨i,(fun k => by cases k; cases e.symm.trans d),.start⟩
  | lam => cases d
  | app l a =>
    obtain ⟨t,rfl⟩ := app.inj d
    cases l with
    | var i =>
      by_cases q : i = f
      · cases q; exact .inl ⟨_,rfl,rfl⟩
      exact .inr ⟨i,q,.next .start⟩
    | app | lam => cases t

theorem nextCall (u : Possible f m) :
    (∃ n, WeakHead.Path m (var f ·ₗ n) ∧ Possible f n) ∨
    (∃ n, WeakHead.Path m n ∧ Local f n) := by
  obtain ⟨s,e,l⟩ := u
  cases l 1 with
  | step p _ =>
    rcases liftPath (g := none) e p with ⟨n,k,t⟩|c
    · rcases liftReady (g := none) e t with ⟨_,rfl,rfl⟩|v
      · exact .inl ⟨_,k,s,e,(l.move p.red.sound).tail⟩
      exact .inr ⟨_,k,v⟩
    exact .inr c

def Deep : Nat → Closed → Prop
  | 0,_ => True
  | k+1,t => ∃ a b, Beta t (o ·ₗ a ·ₗ b) ∧ Deep k a

def Always (v : Closed) := ∀ n : Nat, Deep n v

theorem Always.move (d : Always x) (e : Beta x y) : Always y := by
  intro k
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨_,_,p,r⟩ := d (k+1)
    exact ⟨_,_,e.symm.trans p,r⟩

theorem Always.tail {a b : Closed} (d : Always (o ·ₗ a ·ₗ b)) : Always a := by
  intro k
  obtain ⟨_,_,p,q⟩ := d (k+1)
  have e := CurryRow.peelMark p
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨_,_,u,v⟩ := q
    exact ⟨_,_,e.trans u,v⟩

theorem fromStream {a : Body} (d : Stream a) (z x : Closed) :
    Always (Cloak.fill (wrap z x) a) := by
  intro k
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    obtain ⟨_,p,h⟩ := streamStep d
    exact ⟨_,_,(Probes.subRed (plug (wrap z x)) p.red).sound.trans
      (wrapAt _ _ _),ih h⟩

#print axioms nextCall
#print axioms fromStream


def Every (m : T A) := ∀ d : Closed, bsize d = 0 → Always (sub (fun _ => d) m)

theorem Every.post (a : Every m) (l : Red m t) : Every t :=
  fun _ d => (a _ d).move (Probes.subRed _ l).sound

theorem Every.tail (a : Every (o ·ₗ m ·ₗ n)) : Every m :=
  fun d e => Always.tail (b := sub (fun _ => d) n) (a _ e)

theorem Spine.pick (l : Spine i m) (a : Closed) (v : bsize a = 0) :
    ∃ d : Closed, bsize d = 0 ∧ Beta (sub (fun _ => d) m) a := by
  induction l generalizing a with
  | start => exact ⟨_,v,.refl⟩
  | next _ ih =>
    obtain ⟨d,k,q⟩ := ih (const a) (by change bsize (ren some a) = 0; rw [bsizeRen,v])
    exact ⟨d,k,(Beta.app q .refl).trans (constApply _ _)⟩

theorem notLocal (a : Every m) (l : Local f m) : False := by
  obtain ⟨_,_,p⟩ := l
  obtain ⟨_,d,q⟩ := p.pick I rfl
  obtain ⟨_,_,u,_⟩ := a _ d 1
  exact Cloak.noTallLam ⟨_,_,u⟩ q

theorem fully (a : Paint z x f m n) (g : Every n) (b : Possible f m) : Live f m := by
  intro k
  induction k generalizing m n with
  | zero => exact .zero
  | succ k ih =>
    rcases nextCall b with ⟨_,l,j⟩|⟨_,l,j⟩
    · obtain ⟨_,u,v⟩ := a.trace l
      cases v with
      | app q _ => cases q with | free e => exact (e rfl).elim
      | see v' _ => exact .step l (ih v' (g.post u).tail j)
    obtain ⟨_,u,v⟩ := a.trace l
    exact (notLocal (g.post u) (v.local j)).elim

#print axioms fully


def Sync (z x y : Closed) :=
  ∀ {b c l : Closed}, (¬ Beta b y) → (¬ Beta c x) →
    Red (ring z b x) l → Red (ring z c y) l → Drop x y l

def Bound (x y : Closed) (k : Nat) :=
  ∀ {w}, Red x w → Red y w → k ≤ bsize w

theorem locked (h : Sync z x y) (a : Always x) (b : Always y)
    {k : Nat} (e : Bound x y k)
    (u : Rung z x m l) (v : Rung z y m l) (lt : bsize l ≤ k) : Every m := by
  intro d i
  let s : A → Closed := fun _ => d
  obtain ⟨_,p,t⟩ := u.subst s
  obtain ⟨_,q,g⟩ := v.subst s
  rw [closedSelf,closedSelf] at t g
  apply Classical.byContradiction
  intro miss
  obtain ⟨_,j,r,f⟩ := h (fun u' => miss (b.move (u'.symm.trans p)))
    (fun v' => miss (a.move (v'.symm.trans q))) t g
  rw [bsizeSub _ _ (fun _ => i)] at f
  exact Nat.not_lt_of_ge ((Nat.le_trans lt (e j r))) f

theorem meet (h : Sync z x y) (a : Always x) (b : Always y)
    {k : Nat} (e : Bound x y k) (u : Paint z x f m t) (v : Paint z y f n t)
    (lt : bsize t ≤ k) : Clash f m n := by
  induction u with
  | free j =>
    cases v
    exact .free j
  | lam _ ih =>
    cases v with
    | lam j => exact .lam (ih j lt)
  | app j _ ih jh =>
    cases v with
    | app v w =>
      rw [bsize] at lt
      exact .app (ih v (by omega)) (jh w (by omega))
    | see =>
      obtain ⟨_,rfl⟩ := unOne j
      exact .onlyR
  | see j w ih =>
    cases v with
    | app v _ =>
      obtain ⟨_,rfl⟩ := unOne v
      exact .onlyL
    | see v q =>
      simp only [bsize] at lt
      have z := locked h a b e w q (by omega)
      exact .both fun j' v' => disjoint (ih v (by omega)) (fully j z j') (fully v z v')

theorem subjoin (h : Sync z x y) (a : Always x) (b : Always y)
    (u : Paint z x f m t) (v : Paint z y f n t) (l : Live f m) (r : Live f n) :
    ∃ w, Red x w ∧ Red y w ∧ bsize w < bsize t := by
  apply Classical.byContradiction
  intro c
  have e : Bound x y (bsize t) := fun j q => Nat.le_of_not_gt fun lt => c ⟨_,j,q,lt⟩
  exact disjoint (meet h a b e u v (Nat.le_refl _)) l r

#print axioms locked
#print axioms meet
#print axioms subjoin


def eta (f : A) := lam (var (some f) ·ₗ var none)

theorem etaCall (f : A) (m : T A) : Head (eta f ·ₗ m) (var f ·ₗ m) := .root

theorem Can.expand {k : Nat} (a : Can f k m) {g : B} (s : A → T B) (h : s f = eta g) :
    Can g k (sub s m) := by
  induction a with
  | zero => exact .zero
  | step p _ ih =>
    have u := Canonical.pathSub p s
    rw [sub,sub,h] at u
    exact .step (u.trans (.step (etaCall _ _) .refl)) ih

theorem blank (z x : Closed) (f : B) (m : T A) (r : A → B) (u : ∀ i, r i ≠ f) :
    Paint z x f (ren r m) (ren r m) := by
  induction m generalizing B with
  | var i => exact .free (u _)
  | app _ _ a b => exact .app (a _ _ u) (b _ _ u)
  | lam _ ih =>
    refine .lam (ih _ (Option.map r) ?_)
    rintro (_|i)
    · simp
    simpa using u i

theorem closedBlank (z x y : Closed) (f : A) : Paint z x f (closedIn y) (closedIn y) :=
  blank z x f y _ (fun i => nomatch i)

theorem atWrap (z x : Closed) (f : A) : Paint z x f (eta f) (closedIn (wrap z x)) := by
  have e : (closedIn (wrap z x) : T A) = wrap (closedIn z) (closedIn x) := by
    unfold closedIn
    rw [BohmSeed.renAsSub,wrapSub,BohmSeed.renAsSub,BohmSeed.renAsSub]
  rw [e,wrap,layer,closedRen,closedRen]
  exact .lam (.see (.free (by simp)) ⟨_,.refl,.refl⟩)

def shade (h : Closed) : Body := closedIn h ·ₗ eta none

theorem shadeLive {h : Closed} (d : Chooses h) : Live none (shade h) := by
  intro k
  let s : Option Empty → Body := fun _ => eta none
  have a := (canStream (beginStream d) k).expand (g := none) s rfl
  change Can none k (sub s (ren some h) ·ₗ eta none) at a
  have e : sub s (ren some h) = (closedIn h : Body) := by
    rw [subRen,closedIn,BohmSeed.renAsSub]
    apply congrArg (fun t => sub t h)
    funext x; cases x
  rwa [e] at a

theorem shadePaint (z x h : Closed) : Paint z x none (shade h) (closedIn (Cloak.word h z x)) :=
  .app (closedBlank _ _ _ _) (atWrap _ _ _)

theorem shadeRed {h r : Closed} (d : Chooses h) (g : Red (Cloak.word h z x) r) :
    ∃ b, Live none b ∧ Paint z x none b (closedIn r : Body) := by
  obtain ⟨_,u,k⟩ := (shadePaint z x h).lift (g.map (fun v => v.rename Empty.elim))
  exact ⟨_,(shadeLive d).move u.sound,k⟩

theorem shrink {h r : Closed} (d : Chooses h) (j : Sync z x y) (a : Always x) (b : Always y)
    (l : Red (Cloak.word h z x) r) (g : Red (Cloak.word h z y) r) : Drop x y r := by
  obtain ⟨_,p,q⟩ := shadeRed d l
  obtain ⟨_,u,v⟩ := shadeRed d g
  obtain ⟨_,m,n,e⟩ := subjoin j a b q v p u
  rw [closedIn,bsizeRen] at e
  exact ⟨_,m,n,e⟩

#print axioms shadeLive
#print axioms shadePaint
#print axioms shrink


theorem leftOff (d : ¬ Beta x z) : Sync z x y := by
  intro b c l _ g u v
  rw [ringClosed] at u v
  obtain ⟨_,_,p,r,s,t⟩ := closedTwoListLook _ _ _ _ _ u v
  rcases p with rfl|a
  · exact ⟨_,r,s,t⟩
  have e := r.sound.trans s.sound.symm
  rcases listed _ _ _ a with f|f
  · exact (g (e.trans f).symm).elim
  exact (d (e.trans f)).elim

theorem rightOff (d : ¬ Beta y z) : Sync z x y := by
  intro b c l f g u v
  obtain ⟨_,a,b,t⟩ := leftOff d g f v u
  exact ⟨_,b,a,t⟩

open Injective (box project)

def msg (x : Closed) := box o (box I x)
def raw (h z x : Closed) := Cloak.run false h z ·ₗ msg x

variable {h r s w : Closed}

theorem firstPath (h z x : Closed) :
    WeakHead.Path (raw h z x) (Cloak.ready h z (raw h z x) (msg x)) :=
  Cloak.goPath false h z _

theorem rawHit (d : Chooses h) (z x : Closed) : CurryRow.Hit h z (raw h z x) := by
  apply (CurryRow.atPoint d _ _).trans
  apply Beta.symm
  exact (firstPath _ _ _).red.sound.trans
    (.app (.app (Injective.fstBox _ _) .refl) .refl)

theorem deepWord (d : Chooses h) (z x : Closed) : Always (Cloak.word h z x) := by
  have v := fromStream (beginStream d) z x
  rwa [Cloak.beginFill] at v

theorem deepRaw (d : Chooses h) (z x : Closed) : Always (raw h z x) :=
  (deepWord d _ _).move (rawHit d z x)

theorem rawFixed (d : Chooses h) (z x : Closed) : Fixed (CurryRow.sel h z) (wrap z (raw h z x)) :=
  CurryRow.pull (rawHit d z x)

theorem firstShape {u a b : Closed} (d : Beta u o) (l : Red (u ·ₗ a ·ₗ b) r) :
    ∃ v w t, r = v ·ₗ w ·ₗ t ∧ Beta v o ∧ Red a w := by
  generalize he : u ·ₗ a ·ₗ b = z at l
  induction l generalizing u a b with
  | refl => exact ⟨_,_,_,he.symm,d,.refl⟩
  | step q _ ih =>
    cases he
    cases q with
    | app k _ =>
      cases k with
      | app m j =>
        obtain ⟨_,_,_,e,f,g⟩ := ih (m.sound.symm.trans d) rfl
        exact ⟨_,_,_,e,f,.step j g⟩
      | root =>
        obtain ⟨_,e,_⟩ := binder (Cloak.toO d)
        cases e

def Exposed (h z x r : Closed) :=
  ∃ u a p, r = u ·ₗ a ·ₗ p ∧ Beta u o ∧ Red (Cloak.word h z (raw h z x)) a

theorem cuts (l : Red (raw h z x) r) :
    Cloak.Early (box I x) r ∨ Exposed h z x r := by
  rcases Cloak.goCases false h z (box I x) l with p|p
  · exact .inl p
  exact .inr (firstShape (Injective.fstBox _ _) p)

theorem mixed (d : Cloak.Early s r) (g : Exposed h z x r) : False := by
  obtain ⟨_,_,rfl,a,_⟩ := d
  obtain ⟨_,_,_,e,p,_⟩ := g
  cases (app.inj e).1
  exact Cloak.stopId a (.app p .refl)

#print axioms leftOff
#print axioms rawFixed
#print axioms cuts


theorem compare (d : Chooses h) (j : Sync z (raw h z x) (raw h z y))
    (l : Red (raw h z x) r) (g : Red (raw h z y) r) :
    Beta x y ∨ Drop (raw h z x) (raw h z y) r := by
  rcases cuts l with u|u <;> rcases cuts g with v|v
  · exact .inl (project (Cloak.earlyOnly u v)).2
  · exact (mixed u v).elim
  · exact (mixed v u).elim
  obtain ⟨_,_,_,rfl,_,a⟩ := u
  obtain ⟨_,_,_,e,_,b⟩ := v
  cases (app.inj (app.inj e).1).2
  obtain ⟨_,s,t,lt⟩ := shrink d j (deepRaw d _ _) (deepRaw d _ _) a b
  exact .inr ⟨_,s,t,by simp only [bsize]; omega⟩

theorem sameLabel (d : Chooses h) (j : Sync z (raw h z x) (raw h z y)) {r : Closed}
    (l : Red (raw h z x) r) (g : Red (raw h z y) r) : Beta x y := by
  rcases compare d j l g with u|⟨_,s,t,lt⟩
  · exact u
  exact sameLabel d j s t
termination_by bsize r
decreasing_by exact lt

theorem exactFibres (d : Chooses h) (z x y : Closed) :
    Beta (raw h z x) (raw h z y) ↔
      Beta x y ∨ (Beta (raw h z x) z ∧ Beta (raw h z y) z) := by
  constructor
  · intro l
    by_cases q : Beta (raw h z x) z
    · exact .inr ⟨q,l.symm.trans q⟩
    obtain ⟨_,j,k⟩ := churchRosser.mp l
    exact .inl (sameLabel d (leftOff q) j k)
  · rintro (a|⟨q,v⟩)
    · exact Beta.app .refl (Injective.boxCongr .refl (Injective.boxCongr .refl a))
    exact q.trans v.symm

def supplier (h z : Closed) : Closed :=
  lam (wrap (ren some z)
    (ren some (Cloak.run false h z) ·ₗ box o (box I (var none))))

theorem atSupplier (h z x : Closed) :
    Beta (supplier h z ·ₗ x) (wrap z (raw h z x)) := by
  apply Beta.trans Beta.root
  rw [wrapSub,cancel,sub,cancel,Injective.subBox,Injective.subBox]
  exact .refl

theorem kernel (d : Chooses h) (z x y : Closed) :
    Fixed (CurryRow.sel h z) (supplier h z ·ₗ x) ∧
    (Beta (supplier h z ·ₗ x) (fresh z) ↔ Beta (raw h z x) z) ∧
    (Beta (supplier h z ·ₗ x) (supplier h z ·ₗ y) ↔
      Beta x y ∨ (Beta (raw h z x) z ∧ Beta (raw h z y) z)) := by
  have q := atSupplier h z x
  have e : Beta (wrap z z) (fresh z) := .lam (.app .refl (link _ _).symm)
  refine ⟨(Beta.app .refl q).trans ((rawFixed d z x).trans q.symm),?_,?_⟩
  · exact ⟨fun u => (wrapKernel _ _ _).mp ((q.symm.trans u).trans e.symm),
      fun u => q.trans (((wrapKernel _ _ _).mpr u).trans e)⟩
  rw [← exactFibres d]
  exact ⟨fun u => (wrapKernel _ _ _).mp ((q.symm.trans u).trans (atSupplier _ _ _)),
    fun u => q.trans (((wrapKernel _ _ _).mpr u).trans (atSupplier _ _ _).symm)⟩

theorem nonAnchor (d : Chooses h) (u : ¬ Beta (h ·ₗ fresh z) z) :
    Infinite (CurryRow.sel h z) := by
  have e (x : Closed) : ¬ Beta (raw h z x) z := by
    intro j
    have g : Beta (wrap z z) (fresh z) := .lam (.app .refl (link _ _).symm)
    exact u ((Beta.app .refl (((wrapKernel _ _ _).mpr j).trans g).symm).trans
      ((rawHit d _ _).trans j))
  refine ⟨fun i => supplier h z ·ₗ witness i,fun _ => (kernel d _ _ I).1,?_⟩
  intro i j k
  rcases (kernel d _ _ _).2.2.mp k with a|a
  · exact witnessDistinct _ _ a
  exact (e _ a.1).elim

#print axioms sameLabel
#print axioms exactFibres
#print axioms kernel
#print axioms nonAnchor


theorem mustCollapse (d : Chooses h) (e : ¬ Infinite (CurryRow.sel h z)) (x : Closed) :
    Beta (raw h z x) z := by
  obtain ⟨k,c⟩ := Flexible.finite e
  have b (x y : Closed) : Beta (supplier h z ·ₗ x) (supplier h z ·ₗ y) :=
    (c _ _ (kernel d _ _ I).1 (kernel d _ _ I).1).symm.trans
      (c _ _ (kernel d _ _ I).1 (kernel d _ _ I).1)
  have f : Beta (raw h z I) z := by
    rcases (kernel d z I o).2.2.mp (b _ _) with q|q
    · exact (CurryRow.Iapart q).elim
    exact q.1
  exact (kernel d z x I).2.1.mp
    ((b x I).trans ((kernel d z I I).2.1.mpr f))

theorem otherwiseInfinite (d : Chooses h) (j : ¬ Beta (raw h z x) z) :
    Infinite (CurryRow.sel h z) :=
  Classical.byContradiction fun e => j (mustCollapse d e x)

#print axioms mustCollapse
#print axioms otherwiseInfinite

end FrontierResearch.Twin
```
