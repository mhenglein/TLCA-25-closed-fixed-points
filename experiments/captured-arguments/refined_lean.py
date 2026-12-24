"""Do actual refinements compose? Can countable choices force a finite certificate?"""
print(r"""import FrontierResearch.OpenLabels.Fill
open FrontierResearch FrontierResearch.T FrontierResearch.Bohm
open FrontierResearch.OpenLabels.Fill FrontierResearch.OpenLabels.Wait
set_option autoImplicit false
namespace Overlay
variable {V W : Type} {m n q : T V} {s : V → Option Closed}

-- A diagonal renaming cannot conceal a free name inside a closed filling.
theorem rigid {m : T V} {y : T W} {f : V → V} {g : W → V}
    (apart : ∀ v w, f v = g w → v = g w) (e : ren f m = ren g y) :
    m = ren g y := by
  induction m generalizing W with
  | var v =>
    cases y with
    | var w =>
      simp only [ren,T.var.injEq] at e ⊢
      exact apart v w e
    | _ => contradiction
  | app _ _ ih jh =>
    cases y with
    | app a b =>
      simp only [ren,T.app.injEq] at e ⊢
      exact ⟨ih apart e.1,jh apart e.2⟩
    | _ => contradiction
  | lam a ih =>
    cases y with
    | lam b =>
      simp only [ren,T.lam.injEq] at e ⊢
      refine ih ?_ e
      intro v w h
      cases v <;> cases w
      · rfl
      · contradiction
      · contradiction
      · simp only [Option.map,Option.some.injEq] at h ⊢
        exact apart _ _ h
    | _ => contradiction

theorem stack {f : V → V} {k : V → T V} (h : Fills s m n)
    (plain : ∀ a, s a = none → f a = a)
    (set : ∀ a X, s a = some X → k a = closedIn X)
    (e : n = ren f q) : ∃ r, ren f r = ren f m ∧ Beta (sub k r) (sub k q) := by
  induction h with
  | @v V s a t =>
    refine ⟨q,?_,.refl⟩
    rw [←e,ren,plain a t]
  | @atZero V s a X Y t _ v =>
    have z : q = closedIn Y :=
      rigid (g := Empty.elim) (fun _ w => nomatch w) e.symm
    refine ⟨var a,rfl,?_⟩
    rw [z,closedSub,sub,set a X t]
    exact (v.map (f := ren Empty.elim) (fun d => d.rename Empty.elim)).sound
  | ap _ _ ih jh =>
    cases q with
    | app a b =>
      simp only [ren,T.app.injEq] at e
      obtain ⟨l,r,h⟩ := ih plain set e.1
      obtain ⟨u,v,w⟩ := jh plain set e.2
      exact ⟨app l u,by rw [ren,ren,r,v],.app h w⟩
    | _ => contradiction
  | abs _ ih =>
    cases q with
    | lam b =>
      simp only [ren,T.lam.injEq] at e
      obtain ⟨l,r,h⟩ := ih (f := Option.map f) (k := up k)
        (fun a t => by
          cases a with
          | none => rfl
          | some x => exact congrArg some (plain x t))
        (fun a X t => by
          cases a with
          | none => contradiction
          | some x => rw [up,set x X t,renClosed]) e
      exact ⟨lam l,by rw [ren,ren,r],.lam h⟩
    | _ => contradiction

def env (s : V → Option Closed) (x : V) : T V :=
  match s x with
  | none => var x
  | some X => closedIn X

theorem start (m : T V) (ok : ∀ v X, s v = some X → Zero X) :
    Fills s m (sub (env s) m) := by
  induction m with
  | var x =>
    rw [sub,env]
    cases h : s x with
    | none => exact .v h
    | some u => exact .atZero h (ok _ _ h) .refl
  | app _ _ ih jh => exact .ap (ih ok) (jh ok)
  | lam a ih =>
    have l : up (env s) = env (lift s) := by
      funext x
      cases x with
      | none => rfl
      | some x =>
        rw [up,env,env,lift]
        cases s x with
        | none => rfl
        | some u => exact renClosed u _
    rw [sub,l]
    exact .abs (ih (fun x X t => by
      cases x with
      | none => contradiction
      | some y => exact ok y _ t))

def mark (X : Closed) (v : Bool) : Option Closed := if v then some X else none
def diag (_v : Bool) := false
def Refines (X : Closed) (a b : T Bool) :=
  ∃ p, Beta (ren diag p) b ∧ Beta (sub (env (mark X)) p) a

theorem trans {X : Closed} {a b c : T Bool} (z : Zero X)
    (h : Refines X a b) (g : Refines X b c) : Refines X a c := by
  obtain ⟨p,bp,ap⟩ := h
  obtain ⟨r,cr,br⟩ := g
  obtain ⟨t,u,v⟩ := churchRosser.mp (br.trans bp.symm)
  have h₀ : Fills (mark X) r (sub (env (mark X)) r) := start r (by
    intro w Y d
    cases w with
    | false => contradiction
    | true =>
      simp [mark] at d
      rw [←d]
      exact z)
  obtain ⟨w,l,f⟩ := pull h₀ u
  obtain ⟨b',d,e⟩ := Recurrence.unrename p v
  obtain ⟨m,k,j⟩ := stack (k := env (mark X)) f
    (fun x q => by cases x <;> first | rfl | contradiction)
    (fun x Y q => by rw [env,q]) e
  refine ⟨m,?_,?_⟩
  · rw [k]
    exact (l.map (f := ren diag) (fun y => y.rename diag)).sound.symm.trans cr
  · exact j.trans (((d.map (f := sub (env (mark X)))
      (fun y => y.subst (fun _ => .refl _))).sound.symm).trans ap)

#print axioms rigid
#print axioms stack
#print axioms trans
end Overlay

-- Finite refinements, all on ONE OPEN presentation, before filling any input.
namespace Geometry
open Overlay

abbrev O := T Bool
variable {V W : Type} {X Y : Closed} {c d t : O}

def AtTerm (X : Closed) (t d : O) :=
  ∃ p, ren diag p = d ∧ Beta (sub (env (mark X)) p) t

theorem forward (a : AtTerm X t c) (r : Red c d) : AtTerm X t d := by
  obtain ⟨p,rfl,h⟩ := a
  obtain ⟨u,g,e⟩ := Recurrence.unrename p r
  exact ⟨u,e.symm,
    (g.map (f := sub (env (mark X))) (fun v => v.subst (fun _ => .refl _))).sound.symm.trans h⟩

theorem joint {k} (x : Fin k → O) (a : ∀ i, Refines X (x i) c) :
    ∃ u, Red c u ∧ ∀ i, AtTerm X (x i) u := by
  induction k with
  | zero => exact ⟨_,.refl,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨p,h,b⟩ := a 0
    obtain ⟨r,f,g⟩ := churchRosser.mp h
    obtain ⟨v,l,w⟩ := ih (fun i => x i.succ) (fun i => a _)
    obtain ⟨u,d,e⟩ := g.confluent l
    refine ⟨u,g.trans d,fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact forward ⟨p,rfl,b⟩ (f.trans d)
    | succ j => exact forward (w j) e

-- An address includes binders. A free leaf and a filled subterm share an address.
abbrev Path := List Nat
inductive At : {V : Type} → T V → Path → T V → Prop where
  | here {V : Type} (t : T V) : At t [] t
  | left {V : Type} {a b t : T V} {p : Path} : At a p t → At (app a b) (0::p) t
  | right {V : Type} {a b t : T V} {p : Path} : At b p t → At (app a b) (1::p) t
  | body {V : Type} {a : T (Option V)} {t : T V} {p : Path} :
      At a p (ren some t) → At (lam a) (2::p) t

variable {m : T V} {v w : V} {p q : Path}

theorem subst {z : T V} (h : At m p z) (r : V → T W) :
    At (sub r m) p (sub r z) := by
  induction h generalizing W with
  | here => exact .here _
  | left _ ih => exact .left (ih r)
  | right _ ih => exact .right (ih r)
  | body _ ih =>
    apply At.body
    have d := ih (up r)
    rw [subRen] at d
    rw [renSub]
    exact d

theorem changed (h : At m p (var v)) (r : V → T W) :
    At (sub r m) p (r v) := subst h r

theorem rename {z : T V} (h : At m p z) (r : V → W) :
    At (ren r m) p (ren r z) := by
  induction h generalizing W with
  | here => exact .here _
  | left _ ih => exact .left (ih r)
  | right _ ih => exact .right (ih r)
  | body _ ih =>
    apply At.body
    have d := ih (Option.map r)
    rw [renRen] at d
    rw [renRen]
    exact d

theorem source {z : T V} {r : V → W} {x : W} (h : At (ren r z) p (var x)) :
    ∃ v, r v = x ∧ At z p (var v) := by
  induction z generalizing W p with
  | var a => rw [ren] at h; cases h; exact ⟨a,rfl,.here _⟩
  | app _ _ ih jh =>
    rw [ren] at h
    cases h with
    | left t =>
      obtain ⟨b,e,s⟩ := ih t
      exact ⟨b,e,.left s⟩
    | right t =>
      obtain ⟨b,e,s⟩ := jh t
      exact ⟨b,e,.right s⟩
  | lam _ ih =>
    rw [ren] at h
    cases h with
    | body t =>
      obtain ⟨b,e,s⟩ := ih (x := some x) t
      cases b with
      | none => contradiction
      | some b =>
        simp only [Option.map,Option.some.injEq] at e
        exact ⟨b,e,.body s⟩

theorem original {s : V → Option Closed} {m n : T V} (a : Fills s m n)
    (h : At n p (var v)) : At m p (var v) := by
  induction a generalizing p with
  | v => exact h
  | atZero =>
    obtain ⟨i,_,_⟩ := source (r := Empty.elim) h
    cases i
  | ap _ _ ih jh =>
    cases h with
    | left t => exact .left (ih t)
    | right t => exact .right (jh t)
  | abs _ ih =>
    cases h with
    | body t => exact .body (ih t)

theorem liftSite {a : O} (z : Zero X)
    (h : At (sub (env (mark X)) a) p (var false)) : At a p (var false) := by
  apply original (start a (s := mark X) ?_) h
  intro x Y d
  cases x with
  | false => contradiction
  | true =>
    simp [mark] at d
    rw [←d]
    exact z

def Apart (p q : Path) := ∀ i j : Path, p ++ i ≠ q ++ j

theorem leaves (h : At m p (var v)) (k : At m q (var w)) (ne : p ≠ q) : Apart p q := by
  induction m generalizing p q with
  | var => cases h; cases k; exact (ne rfl).elim
  | lam _ ih =>
    cases h with
    | body a =>
      cases k with
      | body b =>
        have t := ih (v := some v) (w := some w) a b (by intro e; exact ne (by rw [e]))
        intro i j d
        exact t i j (List.cons.inj d).2
  | app _ _ ih jh =>
    cases h with
    | left a =>
      cases k with
      | left b =>
        have t := ih a b (by intro e; exact ne (by rw [e]))
        intro i j d
        exact t i j (List.cons.inj d).2
      | right => intro i j d; cases d
    | right a =>
      cases k with
      | right b =>
        have t := jh a b (by intro e; exact ne (by rw [e]))
        intro i j d
        exact t i j (List.cons.inj d).2
      | left => intro i j d; cases d

-- Two possibly different label assignments on the common diagonal. Disjoint
-- subtrees remain disjoint even for a further cut inside a restored copy.
theorem copies {a b : O} (z : Zero X) (ha : ren diag a = c) (hb : ren diag b = c)
    (sa : At (sub (env (mark X)) a) p (var false))
    (sb : At (sub (env (mark X)) b) q (var false)) (ne : p ≠ q)
    (x : Closed) :
    At (sub (fun _ => x) c) p x ∧ At (sub (fun _ => x) c) q x ∧ Apart p q := by
  have l := rename (liftSite z sa) diag
  have r := rename (liftSite z sb) diag
  rw [ha] at l
  rw [hb] at r
  exact ⟨changed l _,changed r _,leaves l r ne⟩

#print axioms joint
#print axioms copies
end Geometry

set_option autoImplicit false
namespace Refined

-- Meet every countably scheduled requirement after every prefix.
theorem schedule {X : Type} (r : X → X → Prop) (q : Nat → X → X → Prop)
    (refl : ∀ x, r x x) (tr : ∀ {a b c}, r a b → r b c → r a c)
    (strong : ∀ {a b c d n}, r b a → q n b c → r d c → q n a d)
    (next : ∀ a n, ∃ b, r b a ∧ q n a b) (a : X) :
    ∃ u : Nat → X, u 0 = a ∧ (∀ i j, i ≤ j → r (u j) (u i)) ∧
      ∀ i n, ∃ j, q n (u i) (u j) := by
  have batch : ∀ (b : X) (n : Nat), ∃ c, r c b ∧ ∀ i, i ≤ n → q i b c := by
    intro b n
    induction n with
    | zero =>
      obtain ⟨c,h,w⟩ := next b 0
      exact ⟨c,h,fun i e => by rw [Nat.eq_zero_of_le_zero e]; exact w⟩
    | succ n ih =>
      obtain ⟨c,h,w⟩ := ih
      obtain ⟨d,f,v⟩ := next c (n+1)
      refine ⟨d,tr f h,fun i e => ?_⟩
      by_cases t : i = n+1
      · subst i
        exact strong h v (refl d)
      · exact strong (refl b) (w i (by omega)) f
  let u : Nat → X := Nat.rec a (fun n b => Classical.choose (batch b n))
  have st : ∀ i, r (u (i+1)) (u i) ∧ ∀ n, n ≤ i → q n (u i) (u (i+1)) :=
    fun i => Classical.choose_spec (batch (u i) i)
  have anti : ∀ i j, i ≤ j → r (u j) (u i) := by
    intro i j e
    induction e with
    | refl => exact refl _
    | @step n _ ih => exact tr (st n).1 ih
  refine ⟨u,rfl,anti,fun i n => ⟨i+n+1,?_⟩⟩
  exact strong (anti i (i+n) (by omega)) ((st (i+n)).2 n (by omega)) (refl _)

-- The leaves of a presentation are the classes of its individual live openings.
structure System (S : Type) where
  le : S → S → Prop
  mul : S → S → S
  id : ∀ a, le a a
  tr : ∀ {a b c}, le a b → le b c → le a c
  mono : ∀ {a b c d}, le a b → le c d → le (mul a c) (mul b d)
  val : Nat → S
  leaf : Nat → S → Prop
  sur : ∀ a, ∃ i, val i = a
  child : ∀ {i a}, leaf i a → le a (val i)

namespace System
variable {S : Type} (s : System S)
local infix:50 " ⊑ " => s.le
local infixl:70 " ⋄ " => s.mul

def desc (i : Nat) (a : S) := ∃ b, s.leaf i b ∧ a ⊑ b

theorem lower {i a b} (u : a ⊑ b) (h : s.desc i b) : s.desc i a := by
  obtain ⟨c,w,r⟩ := h
  exact ⟨c,w,s.tr u r⟩

-- Finite alignment properties at arbitrary presentations, with no point chosen yet.
structure Syntax : Prop where
  align : ∀ {a i}, a ⊑ s.val i →
    ∃ t, s.val t = a ∧ ∀ b, s.leaf t b → s.desc i b
  decomp : ∀ {a i j}, a ⊑ s.val i ⋄ s.val j →
    ∃ t, s.val t = a ∧ ∀ b, s.leaf t b →
      ∃ c d, s.desc i c ∧ s.desc j d ∧ b = c ⋄ d
  locate : ∀ {a b i}, a ⋄ b ⊑ s.val i → ∃ t, s.val t = a ∧
    ∀ c, s.leaf t c → ∃ u, s.val u = b ∧ ∀ d, s.leaf u d → s.desc i (c ⋄ d)

structure Point (H : S → Prop) : Prop where
  some : ∃ x, H x
  up : ∀ {a b}, H a → a ⊑ b → H b
  down : ∀ {a b}, H a → H b → ∃ c, H c ∧ c ⊑ a ∧ c ⊑ b
  pick : ∀ i, H (s.val i) → ∃ b, s.leaf i b ∧ H b

def cone (u : Nat → S) (a : S) := ∃ i, u i ⊑ a
def prod (U V : S → Prop) (a : S) := ∃ c d, U c ∧ V d ∧ c ⋄ d ⊑ a

variable {s} {U V H : S → Prop}

theorem descend {i a} (h : s.desc i a) : a ⊑ s.val i := by
  obtain ⟨b,v,r⟩ := h
  exact s.tr r (s.child v)

theorem conePoint (u : Nat → S) (dec : ∀ i j, i ≤ j → u j ⊑ u i)
    (meet : ∀ i n, u i ⊑ s.val n → ∃ j, s.desc n (u j)) : s.Point (s.cone u) := by
  constructor
  · exact ⟨_,0,s.id _⟩
  · rintro _ _ ⟨i,h⟩ b
    exact ⟨i,s.tr h b⟩
  · rintro _ _ ⟨i,h⟩ ⟨j,g⟩
    exact ⟨_,⟨i+j,s.id _⟩, s.tr (dec i (i+j) (by omega)) h,
             s.tr (dec j (i+j) (by omega)) g⟩
  · rintro n ⟨i,h⟩
    obtain ⟨j,b,l,d⟩ := meet i n h
    exact ⟨b,l,j,d⟩

theorem choose (cal : s.Syntax) (B : S → Prop)
    (up : ∀ {a b}, B a → a ⊑ b → B b)
    (ok : ∀ n, B (s.val n) → ∃ b, s.leaf n b ∧ B b)
    (a : S) (beg : B a) : ∃ H, s.Point H ∧ H a ∧ ∀ x, H x → B x := by
  let X := {x // B x}
  let r := fun b c : X => b.val ⊑ c.val
  let q := fun n (c b : X) => c.val ⊑ s.val n → s.desc n b.val
  have st : ∀ (c : X) n, ∃ b, r b c ∧ q n c b := by
    intro c n
    by_cases l : c.val ⊑ s.val n
    · obtain ⟨i,e,d⟩ := cal.align l
      have h : B (s.val i) := e.symm ▸ c.property
      obtain ⟨z,g,t⟩ := ok i h
      have k := s.child g
      rw [e] at k
      exact ⟨⟨z,t⟩,k,fun _ => d _ g⟩
    · exact ⟨c,s.id _,fun f => (l f).elim⟩
  obtain ⟨u,e,dec,meet⟩ := schedule r q (fun _ => s.id _) (fun h d => s.tr h d)
    (fun h g d k => s.lower d (g (s.tr h k))) st ⟨a,beg⟩
  refine ⟨_,conePoint (s:=s) (fun i => (u i).val) dec ?_,?_,?_⟩
  · intro i n h
    obtain ⟨j,f⟩ := meet i n
    exact ⟨j,f h⟩
  · exact ⟨0,by dsimp; rw [e]; exact s.id _⟩
  · rintro _ ⟨i,h⟩
    exact up (u i).property h

theorem product (cal : s.Syntax) (h : s.Point U) (g : s.Point V) :
    s.Point (s.prod U V) := by
  constructor
  · obtain ⟨c,t⟩ := h.some
    obtain ⟨d,v⟩ := g.some
    exact ⟨_,_,_,t,v,s.id _⟩
  · rintro _ _ ⟨c,d,x,y,k⟩ l
    exact ⟨c,d,x,y,s.tr k l⟩
  · rintro _ _ ⟨c,d,x,y,k⟩ ⟨b,f,m,n,l⟩
    obtain ⟨a,w,r,t⟩ := h.down x m
    obtain ⟨e,z,j,u⟩ := g.down y n
    exact ⟨a ⋄ e,⟨_,_,w,z,s.id _⟩,s.tr (s.mono r j) k,s.tr (s.mono t u) l⟩
  · rintro i ⟨c,d,x,y,l⟩
    obtain ⟨t,e,f⟩ := cal.locate l
    obtain ⟨b,w,r⟩ := h.pick t (by rw [e]; exact x)
    obtain ⟨u,p,j⟩ := f b w
    obtain ⟨a,v,z⟩ := g.pick u (by rw [p]; exact y)
    obtain ⟨b,k,d⟩ := j a v
    exact ⟨b,k,_,_,r,z,d⟩

-- Choose a factor presentation whose single openings address the request if due.
theorem prepare (cal : s.Syntax) (a : S) (n : Nat) :
    ∃ i, s.val i = a ∧ ∀ b, s.desc i b → a ⊑ s.val n → s.desc n b := by
  by_cases l : a ⊑ s.val n
  · obtain ⟨i,e,f⟩ := cal.align l
    refine ⟨i,e,?_⟩
    rintro b ⟨d,x,y⟩ _
    exact s.lower y (f d x)
  · obtain ⟨i,e⟩ := s.sur a
    exact ⟨i,e,fun _ _ k => (l k).elim⟩

theorem factor (cal : s.Syntax) (h : s.Point H) {c d} (beg : H (c ⋄ d)) :
    ∃ U V, s.Point U ∧ s.Point V ∧ U c ∧ V d ∧ H = s.prod U V := by
  let X := {v : S × S // H (v.1 ⋄ v.2)}
  let l := fun a : X => a.val.1
  let r := fun a : X => a.val.2
  let p := fun a => l a ⋄ r a
  let rel := fun a b => l a ⊑ l b ∧ r a ⊑ r b
  let q := fun n a b =>
    (l a ⊑ s.val n → s.desc n (l b)) ∧
    (r a ⊑ s.val n → s.desc n (r b)) ∧
    (H (s.val n) → p b ⊑ s.val n)
  have st : ∀ a n, ∃ b, rel b a ∧ q n a b := by
    intro a n
    have t : ∃ b, H b ∧ b ⊑ p a ∧ (H (s.val n) → b ⊑ s.val n) := by
      by_cases w : H (s.val n)
      · obtain ⟨b,f,u,v⟩ := h.down a.property w
        exact ⟨b,f,u,fun _ => v⟩
      · exact ⟨_,a.property,s.id _,fun m => (w m).elim⟩
    obtain ⟨b,f,u,v⟩ := t
    obtain ⟨i,e,li⟩ := prepare cal (l a) n
    obtain ⟨j,g,rj⟩ := prepare cal (r a) n
    have w : b ⊑ s.val i ⋄ s.val j := by rw [e,g]; exact u
    obtain ⟨k,o,t⟩ := cal.decomp w
    obtain ⟨y,dv,m⟩ := h.pick k (by rw [o]; exact f)
    obtain ⟨a',b',l',r',rfl⟩ := t y dv
    have cl := descend l'
    have cr := descend r'
    rw [e] at cl
    rw [g] at cr
    have d' := s.child dv
    rw [o] at d'
    exact ⟨⟨(a',b'),m⟩,⟨cl,cr⟩,li _ l',rj _ r',fun z => s.tr d' (v z)⟩
  have strong : ∀ {a b c d n}, rel b a → q n b c → rel d c → q n a d :=
    fun w u v =>
      ⟨fun t => s.lower v.1 (u.1 (s.tr w.1 t)),
       fun t => s.lower v.2 (u.2.1 (s.tr w.2 t)),
       fun t => s.tr (s.mono v.1 v.2) (u.2.2 t)⟩
  obtain ⟨u,e,dec,meet⟩ := schedule rel q (fun _ => ⟨s.id _,s.id _⟩)
    (fun w t => ⟨s.tr w.1 t.1,s.tr w.2 t.2⟩) strong st ⟨(c,d),beg⟩
  let left := fun i => l (u i)
  let right := fun i => r (u i)
  have lu : s.Point (s.cone left) := by
    apply conePoint left (fun i j w => (dec i j w).1)
    intro i n v
    obtain ⟨j,t⟩ := meet i n
    exact ⟨j,t.1 v⟩
  have ru : s.Point (s.cone right) := by
    apply conePoint right (fun i j w => (dec i j w).2)
    intro i n v
    obtain ⟨j,t⟩ := meet i n
    exact ⟨j,t.2.1 v⟩
  refine ⟨_,_,lu,ru,⟨0,?_⟩,⟨0,?_⟩,?_⟩
  · unfold left
    rw [e]
    exact s.id _
  · unfold right
    rw [e]
    exact s.id _
  · funext x
    apply propext
    constructor
    · intro f
      obtain ⟨n,rfl⟩ := s.sur x
      obtain ⟨j,t⟩ := meet 0 n
      exact ⟨left j,right j,⟨j,s.id _⟩,⟨j,s.id _⟩,t.2.2 f⟩
    · rintro ⟨a,b,⟨i,w⟩,⟨j,t⟩,v⟩
      have g := s.tr (dec i (i+j) (by omega)).1 w
      have k := s.tr (dec j (i+j) (by omega)).2 t
      exact h.up (u (i+j)).property (s.tr (s.mono g k) v)


-- Move a finite list of requirements below a single member.
theorem below (u : s.Point U) (xs : List S) (h : ∀ x, x ∈ xs → U x) :
    ∃ a, U a ∧ ∀ x, x ∈ xs → a ⊑ x := by
  induction xs with
  | nil =>
    obtain ⟨a,r⟩ := u.some
    exact ⟨a,r,by simp⟩
  | cons b t ih =>
    obtain ⟨a,r,f⟩ := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    obtain ⟨c,v,k,w⟩ := u.down (h b (by simp)) r
    refine ⟨c,v,?_⟩
    intro x m
    rcases List.mem_cons.mp m with e|y
    · rw [e]; exact k
    · exact s.tr w (f _ y)

def avoid (U : S → Prop) (vs : List (S → Prop)) (a : S) : Prop :=
  U a ∧ ∀ V, V ∈ vs → V a → ∀ x, U x → V x

theorem witness (u : s.Point U) {c} (hc : U c) (vs : List (S → Prop))
    (all : ∀ V, V ∈ vs → s.Point V) :
    ∃ a, a ⊑ c ∧ avoid U vs a := by
  induction vs with
  | nil => exact ⟨c,s.id _,hc,by simp⟩
  | cons V t ih =>
    obtain ⟨b,f,g,h⟩ := ih (fun v m => all v (List.mem_cons_of_mem _ m))
    have z : ∃ a, U a ∧ a ⊑ b ∧ (V a → ∀ x, U x → V x) := by
      by_cases e : ∃ x, U x ∧ ¬V x
      · obtain ⟨x,m,l⟩ := e
        obtain ⟨a,d,r,k⟩ := u.down g m
        exact ⟨a,d,r,fun y => (l ((all V (by simp)).up y k)).elim⟩
      · exact ⟨b,g,s.id _,fun _ x m =>
            Classical.byContradiction (fun v => e ⟨x,m,v⟩)⟩
    obtain ⟨a,w,r,z⟩ := z
    refine ⟨a,s.tr r f,w,?_⟩
    intro W j d
    rcases List.mem_cons.mp j with i|k
    · subst W; exact z d
    · exact h W k ((all W (List.mem_cons_of_mem _ k)).up d r)

theorem separate {vs : List (S → Prop)} (u : s.Point U) (v : s.Point V)
    (iu : U ∈ vs) (iv : V ∈ vs) {a b x}
    (sa : avoid U vs a) (sb : avoid V vs b)
    (k : x ⊑ a) (m : x ⊑ b) (p : U x) (q : V x) : U = V := by
  funext y
  exact propext ⟨sa.2 V iv (v.up q k) y,sb.2 U iu (u.up p m) y⟩

-- Products of n factors in one filter can be refined by one n-fold power.
def word (s : System S) (x : S) : Nat → S
  | 0 => x
  | n+1 => s.mul x (word s x n)

def words (s : System S) (U : S → Prop) : Nat → S → Prop
  | 0 => U
  | n+1 => s.prod U (words s U n)

theorem shrink {x y} (e : x ⊑ y) (n : Nat) :
    s.word x n ⊑ s.word y n := by
  induction n with
  | zero => exact e
  | succ n ih => exact s.mono e ih

theorem wordsPoint (cal : s.Syntax) (u : s.Point U) (n : Nat) :
    s.Point (s.words U n) := by
  induction n with
  | zero => exact u
  | succ n ih => exact product cal u ih

theorem repeatBelow (u : s.Point U) (n : Nat) {y} (e : s.words U n y) :
    ∃ x, U x ∧ s.word x n ⊑ y := by
  induction n generalizing y with
  | zero => exact ⟨_,e,s.id _⟩
  | succ n ih =>
    obtain ⟨a,b,d,f,r⟩ := e
    obtain ⟨x,z,k⟩ := ih f
    obtain ⟨t,v,w,h⟩ := u.down d z
    exact ⟨t,v,s.tr (s.mono w (s.tr (shrink h n) k)) r⟩

theorem freeze (cal : s.Syntax) (u : s.Point U) (n : Nat) (xs : List S)
    (h : ∀ x, x ∈ xs → s.words U n x) :
    ∃ a, U a ∧ ∀ x, x ∈ xs → s.word a n ⊑ x := by
  obtain ⟨b,e,f⟩ := below (wordsPoint cal u n) xs h
  obtain ⟨a,v,w⟩ := repeatBelow u n e
  exact ⟨a,v,fun x m => s.tr w (f x m)⟩

def good (s : System S) (R : S → Prop) (x : S) : Prop :=
  ∃ i, s.val i = x ∧ ∀ a, s.leaf i a → R a

-- Every individual opening in a presentation is given one target presentation.
-- The final locations must come from one such branch and refine a target leaf.
def Simultaneous (s : System S) := ∀ i (target : S → Nat),
  (∀ a, s.leaf i a → s.val (target a) = a) →
  ∃ t, s.val t = s.val i ∧ ∀ b, s.leaf t b →
    ∃ a, s.leaf i a ∧ s.desc (target a) b

theorem allLeaves (cal : s.Syntax) (sim : s.Simultaneous)
    (R : S → Prop) (hered : ∀ {a b}, a ⊑ b → R b → R a)
    (f : S) (hit : ∀ W, s.Point W → W f → ∃ a, W a ∧ R a) :
    s.good R f := by
  classical
  let B := fun a => ¬s.good R a
  have up : ∀ {a b}, B a → a ⊑ b → B b := by
    rintro a b x h ⟨i,rfl,y⟩
    obtain ⟨t,v,w⟩ := cal.align h
    apply x
    refine ⟨t,v,fun d l => ?_⟩
    obtain ⟨c,g,r⟩ := w d l
    exact hered r (y _ g)
  have ok : ∀ n, B (s.val n) → ∃ b, s.leaf n b ∧ B b := by
    intro n b
    apply Classical.byContradiction
    intro no
    have get : ∀ d, ∃ j, s.val j = d ∧ (s.leaf n d → ∀ e, s.leaf j e → R e) := by
      intro d
      by_cases t : s.leaf n d
      · have g : s.good R d := Classical.byContradiction (fun v => no ⟨d,t,v⟩)
        obtain ⟨j,h,w⟩ := g
        exact ⟨j,h,fun _ => w⟩
      · obtain ⟨j,r⟩ := s.sur d
        exact ⟨j,r,fun m => (t m).elim⟩
    obtain ⟨t,v,w⟩ := sim n (fun d => Classical.choose (get d))
      (fun a _ => (Classical.choose_spec (get a)).1)
    apply b
    refine ⟨_,v,fun a m => ?_⟩
    obtain ⟨d,g,e,l,r⟩ := w a m
    exact hered r ((Classical.choose_spec (get d)).2 g e l)
  apply Classical.byContradiction
  intro bad
  obtain ⟨W,u,v,t⟩ := choose cal B up ok f bad
  obtain ⟨a,x,y⟩ := hit W u v
  obtain ⟨i,e⟩ := s.sur a
  apply t _ x
  exact ⟨i,e,fun d z => hered (by rw [←e]; exact s.child z) y⟩

#print axioms schedule
#print axioms choose
#print axioms product
#print axioms factor
#print axioms witness
#print axioms separate
#print axioms freeze
#print axioms allLeaves
end System
end Refined""")
