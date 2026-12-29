# Do genuine readings on separate branches from one source have to agree? · Lean input

29 December 2026 · [Reproduction](branches-replay.md)

[Proof](branches.md). This is the appended fragment. First reconstruct the [Fork7](Fork7.md) input. Inspect Sig, look, bridge, mateLiteral, Lit.pass, Lit.notWord, sides, late, descend, agreement and unique. Full input SHA-256 `4855a973fc87b5c6edb6c800c65feeef0feb15e29f9b151e9aead651a12cc2eb`.

SHA-256 `217e8bd9afa7d4e5db9143031d9a64ca540b3337a719d74face2bd51feae6722`

```lean
namespace FrontierResearch.Streak
open T WeakHead Recurrence
open Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A : Type}

/- The stage, tracking and endpoint arguments are adapted from
   FixedTraces/{Stage,Track,Select}. Here all four data fields can use A. -/
structure Table (A : Type) where
  e : T A
  s : T A
  d : T A
  t : T A

def free : T (Option A) := var none

def wA (m : T A) : T (Option A) := ren some m

def index (c : Table A) : Nat → T A
  | 0 => c.t
  | k+1 => c.s ·ₗ index c k

def entry (c : Table A) (k : Nat) : T A := c.e ·ₗ index c k

def twice (c : Table A) (k : Nat) : T A :=
  c.e ·ₗ (c.d ·ₗ index c k)

def fstAux (c : Table A) : T (Option A) :=
  auxA free (wA (c.e)) (wA (c.s))

def sndAux (c : Table A) : T (Option A) :=
  auxB free (wA (c.e)) (wA (c.s)) (wA (c.d))

def G (c : Table A) : T (Option A) := fixG (fstAux c) (sndAux c)

def F (c : Table A) : T (Option A) := fixF (fstAux c) (G c)

def gAt (c : Table A) (k : Nat) : T (Option A) := G c ·ₗ wA (index c k)

def fAt (c : Table A) (k : Nat) : T (Option A) := F c ·ₗ wA (index c k)

def op (c : Table A) (k : Nat) (M : T A) : T (Option A) :=
  fAt c k ·ₗ (free ·ₗ wA M)

def stage (c : Table A) (k : Nat) (M : T A) (R : T (Option A)) : T (Option A) :=
  op c k M ·ₗ R

def item (c : Table A) (k : Nat) (M : T A) : T (Option A) :=
  stage c k M (gAt c k)

def row (c : Table A) (k : Nat) (M : T A) : T (Option (Option A)) :=
  w (op c k (entry c k)) ·ₗ (w (item c (k+1) M) ·ₗ var none)

theorem fill (c : Table A) (k : Nat) (M : T A) (R : T (Option A)) :
    sub (plug R) (row c k M) =
      stage c k (entry c k) (item c (k+1) M ·ₗ R) := by
  simp only [row,stage,w,op,fAt,wA,sub,plug,cancel]

def closeName : Option (Option A) → Option A := fun x => x.getD none

theorem closeWA (m : T (Option A)) : ren closeName (w m) = m := by
  rw [w,renRen]
  have e : (fun x : Option A => closeName (some x)) = id := by
    funext x
    cases x <;> rfl
  rw [e]
  have mapId : ∀ {B : Type}, Option.map (fun x : B => x) =
      (id : Option B → Option B) := by
    intro B
    funext x
    cases x <;> rfl
  have renId : ∀ {B : Type} (n : T B), ren (fun x : B => x) n = n := by
    intro B n
    induction n with
    | var => rfl
    | app _ _ ih jh => simp only [ren,ih,jh]
    | lam _ ih =>
      simp only [ren]
      rw [mapId]
      exact congrArg lam ih
  exact renId m

theorem openRow (c : Table A) (k : Nat) (M : T A) :
    ren closeName (row c k M) =
      stage c k (entry c k) (item c (k+1) M ·ₗ free) := by
  simp only [row,stage,ren]
  rw [closeWA,closeWA]
  rfl

theorem reachRow (c : Table A) (k : Nat) (M : T A) :
    Path (op c k M) (lam (row c k M)) := by
  have e := (left (pathF (fstAux (A := A) c) (G (A := A) c))
      (wA (index (A := A) c k))).trans
      (pathA (free (A := A)) (wA (c.e))
        (wA (c.s)) (F (A := A) c) (G (A := A) c)
        (wA (index (A := A) c k)))
  refine (left e (free ·ₗ wA M)).trans (.step (fire ?_) .refl)
  simp only [w,wA,sub,BohmSeed.shift,plug,up,cancel,ren]
  rfl

def beforeG (c : Table A) : T (Option A) :=
  b2 free (wA (c.e)) (wA (c.s)) (wA (c.d))
    (F c) (G c)

theorem reachG (c : Table A) :
    Path (G (A := A) c) (beforeG (A := A) c) :=
  (pathG (fstAux (A := A) c) (sndAux (A := A) c)).trans
    (pathB (free (A := A)) (wA (c.e))
      (wA (c.s)) (wA (c.d))
      (F (A := A) c) (G (A := A) c))

theorem finalG (c : Table A) (k : Nat) :
    WeakHead.Head (beforeG (A := A) c ·ₗ wA (index (A := A) c k))
      (item (A := A) c (k+1) (twice (A := A) c k) ·ₗ
        gAt (A := A) c k) := by
  unfold beforeG b2
  apply fire
  simp only [w,wA,sub,cancel,plug]
  rfl

variable {c : Table A} {k i : Nat} {M N : T A}
  {R U V Z : T (Option A)}

theorem already {b : T (Option (Option A))} (h : Path (lam b) Z) :
    lam b = Z := by
  cases h with
  | refl => rfl
  | step a => cases a

theorem block (r : Trace i (stage c k M R) Z) :
    (∃ v, Z = v ·ₗ (free ·ₗ wA M) ·ₗ R) ∨
      Z = lam (row c k M) ·ₗ R ∨
      ∃ j, j < i ∧
        Trace j (stage c k (entry c k) (item c (k+1) M ·ₗ R)) Z := by
  rcases cut (reachRow c k M) r with ⟨u,rfl,h,t⟩ | ⟨j,l,f⟩
  · have e := (left (pathF (fstAux (A := A) c) (G (A := A) c))
      (wA (index (A := A) c k))).trans
      (pathA (free (A := A)) (wA (c.e))
        (wA (c.s)) (F (A := A) c) (G (A := A) c)
        (wA (index (A := A) c k)))
    rcases cut e h with ⟨v,rfl,_⟩ | ⟨_,_,k⟩
    · exact .inl ⟨_,rfl⟩
    · have g := stop k
      rw [g] at t
      exact .inr (.inl (congrArg (fun f => f ·ₗ R) (g.trans (already t))))
  · rw [fill] at f
    exact .inr (.inr ⟨j,l,f⟩)

inductive Travel (c : Table A) (k : Nat) :
    T A → T (Option A) → T A → T (Option A) → Prop where
  | refl {M : T A} {R : T (Option A)} : Travel c k M R M R
  | more {M N : T A} {R U : T (Option A)} :
      Travel c k (entry c k) (item c (k+1) M ·ₗ R) N U →
      Travel c k M R N U

theorem stopped {i : Nat} {M : T A} {R : T (Option A)}
    (r : Trace i (stage c k M R) Z) :
    ∃ N U, Travel c k M R N U ∧
      ((∃ v, Z = v ·ₗ (free ·ₗ wA N) ·ₗ U) ∨
        Z = lam (row c k N) ·ₗ U) := by
  rcases block r with h | h | ⟨j,l,e⟩
  · exact ⟨_,_,.refl,.inl h⟩
  · exact ⟨_,_,.refl,.inr h⟩
  · obtain ⟨_,_,t,p⟩ := stopped e
    exact ⟨_,_,.more t,p⟩
termination_by i

inductive View (c : Table A) (k : Nat) (M : T A) : T (Option A) → Prop where
  | visible {v : T (Option A)} {N : T A} :
      Red M N → View c k M (v ·ₗ (free ·ₗ wA N))
  | pending {b : T (Option (Option A))} :
      Red (stage c k (entry c k) (item c (k+1) M ·ₗ free))
        (ren closeName b) → View c k M (lam b)

theorem visible {v : T (Option A)}
    (d : Below (v ·ₗ (free ·ₗ wA M)) U) : View c k M U := by
  cases d with
  | app _ h =>
    obtain ⟨_,r,s⟩ := factor h
    cases r with
    | step j => cases j with | left j => cases j
    | refl =>
      cases s with
      | app e t =>
        cases e
        obtain ⟨_,k,rfl⟩ := unrename _ t
        exact .visible k

theorem stageCases (h : Red (stage c k M R) Z) :
    ∃ N U v t, Travel c k M R N U ∧ Z = v ·ₗ t ∧
      View c k N v ∧ Red U t := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  obtain ⟨_,_,t,u⟩ := stopped d
  rcases u with ⟨v,rfl⟩ | rfl
  · cases r with
    | app l g => exact ⟨_,_,_,_,t,rfl,visible l,g⟩
  · cases r with
    | app l g =>
      cases l with
      | lam z =>
        refine ⟨_,_,_,_,t,rfl,.pending ?_,g⟩
        rw [←openRow]
        exact z.map (fun e => e.rename closeName)

theorem noLam {b : T (Option (Option A))}
    (h : Red (stage c k M R) (lam b)) : False := by
  obtain ⟨_,_,_,_,_,e,_⟩ := stageCases h
  cases e

theorem nonempty (h : Red (item c (k+1) M ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Red (item c (k+1) M) v ∧ Red R t := by
  generalize e : item c (k+1) M = u at h
  have inert : ∀ b, ¬ Red u (lam b) := by
    rw [←e]
    exact fun _ g => noLam g
  clear e
  generalize eq : u ·ₗ R = x at h
  induction h generalizing u R with
  | refl => exact ⟨_,_,eq.symm,.refl,.refl⟩
  | step g _ ih =>
    cases eq
    cases g with
    | root => exact (inert _ .refl).elim
    | app l r =>
      obtain ⟨_,_,w,j,k⟩ := ih _ (fun _ t => inert _ (.step l t)) rfl
      exact ⟨_,_,w,.step l j,.step r k⟩

theorem gCases (h : Red (gAt c k) Z) :
    (∃ v t b, Z = v ·ₗ t ∧ Red v (lam b)) ∨
      Red (item c (k+1) (twice c k) ·ₗ gAt c k) Z := by
  obtain ⟨_,p,r⟩ := factor h
  obtain ⟨_,d⟩ := count p
  rcases cut (reachG (A := A) c) d with ⟨u,rfl,_,l⟩ | ⟨_,_,t⟩
  · cases r with
    | app j _ =>
      obtain ⟨_,x,y⟩ := j.red.confluent l.red
      obtain ⟨_,rfl,_⟩ := Shorten.binder y
      exact .inl ⟨_,_,_,rfl,x⟩
  · right
    have eq := (WeakHead.Head.root (x := wA (index (A := A) c k))).det
      (finalG (A := A) c k)
    rw [eq] at t
    have z : ∀ {B : Type} {m n : T B} {i}, Trace i m n → Red m n := by
      intro _ _ _ _ tr
      induction tr with
      | refl => exact .refl
      | step a _ ih => exact .step a.par ih
    exact (z t).trans r.red

variable {A : Type} {c : Table A} {k : Nat} {X M N : T A} {D : T A → Prop}
  {R S U V Z W : T (Option A)}

def Ends (c : Table A) (D : T A → Prop) :=
  ∀ k, D (entry c k) ∧ D (twice c k)

inductive Has (c : Table A) (X : T A) : Nat → T (Option A) → Prop where
  | first {k : Nat} {R U : T (Option A)} : Has c X k (stage c (k+1) X U ·ₗ R)
  | deep {k : Nat} {M : T A} {R U : T (Option A)} : Has c X (k+1) U → Has c X k (stage c (k+1) M U ·ₗ R)
  | later {k : Nat} {M : T A} {R U : T (Option A)} : Has c X k R → Has c X k (stage c (k+1) M U ·ₗ R)

inductive Tail (c : Table A) (D : T A → Prop) : Nat → T (Option A) → Prop where
  | nil {k : Nat} : Tail c D k (gAt c k)
  | name {k : Nat} : Tail c D k free
  | cons {k : Nat} {M : T A} {R U : T (Option A)} : D M → Tail c D (k+1) U → Tail c D k R →
      Tail c D k (stage c (k+1) M U ·ₗ R)

theorem onLeft (t : Travel c k M R N S) (h : M = X ∨ Has c X k R) :
    N = X ∨ Has c X k S := by
  induction t with
  | refl => exact h
  | more _ ih =>
    apply ih
    right
    rcases h with rfl | d
    · exact .first
    · exact .later d

theorem onRight (e : Ends c D) (t : Travel c k M R N S) (h : D M) (d : Tail c D k R) :
    D N ∧ Tail c D k S := by
  induction t with
  | refl => exact ⟨h,d⟩
  | more _ ih => exact ih (e _).1 (.cons h .nil d)

theorem parts (h : Red (stage c k M U ·ₗ R) Z) :
    ∃ v t, Z = v ·ₗ t ∧ Red (stage c k M U) v ∧ Red R t := by
  obtain ⟨_,p⟩ := Directed.Budget.count h
  obtain ⟨_,_,e,l,r⟩ := Directed.Budget.inertApp p noLam
  exact ⟨_,_,e,Directed.Budget.erase l,Directed.Budget.erase r⟩

def Literal (c : Table A) (x : T A) := ∃ k, x = entry c k ∨ x = twice c k

theorem ends (c : Table A) : Ends c (Literal (A := A) c) :=
  fun k => ⟨⟨k,.inl rfl⟩,⟨k,.inr rfl⟩⟩

def table (z a : T A) : Table A := ⟨Factor.I, Factor.I, FreshLink.hold z, a⟩
def listAt (c : Table A) (x : T A) : T A := lam (item c 0 x)
theorem listEq (z a x : T A) : FreshLink.ring z a x = listAt (table z a) x := rfl
#print axioms stageCases
#print axioms parts
#print axioms listEq


open FreshLink (o rigO bsize bsizeRen)
variable {B : Type} {i : A} {j : B} {P Q : T A}

/-- The right term may replace literal loops by the distinguished free name. -/
inductive Sig : {A : Type} → A → T A → T A → Prop where
  | spot {A : Type} {i : A} : Sig i o (var i)
  | var {A : Type} {i x : A} : Sig i (var x) (var x)
  | app {A : Type} {i : A} {a b d e : T A} :
      Sig i a d → Sig i b e → Sig i (a ·ₗ b) (d ·ₗ e)
  | lam {A : Type} {i : A} {a b : T (Option A)} :
      Sig (some i) a b → Sig i (lam a) (lam b)

theorem Sig.rename (a : Sig i M N) (r : A → B) : Sig (r i) (ren r M) (ren r N) := by
  induction a generalizing B with
  | spot => exact .spot
  | var => exact .var
  | app _ _ l k => exact .app (l _) (k _)
  | lam _ g => exact .lam (g (Option.map r))

theorem Sig.subst (a : Sig i M N) {s t : A → T B} (d : t i = T.var j)
    (h : ∀ i, Sig j (s i) (t i)) : Sig j (sub s M) (sub t N) := by
  induction a generalizing B with
  | spot =>
    rw [sub,d]
    exact .spot
  | var => exact h _
  | app _ _ l k => exact .app (l d h) (k d h)
  | lam _ g =>
    apply Sig.lam
    apply g
    · rw [up,d]; rfl
    rintro (_|i)
    · exact .var
    · exact (h i).rename some

theorem Sig.id (M : T A) : Sig i M M := by
  induction M with
  | var => exact .var
  | app _ _ l k => exact .app l k
  | lam _ g => exact .lam g

theorem Sig.back (a : Sig i M N) (s : A → T B) (h : s i = o) : sub s M = sub s N := by
  induction a generalizing B with
  | spot => rw [sub,h];rfl
  | var => rfl
  | app _ _ l k => rw [sub,sub,l _ h,k _ h]
  | lam _ g =>
    rw [sub,sub,g]
    rw [up,h]
    rfl
theorem Sig.pull (h : Sig i M N) (r : Par N P) :
    ∃ q, Par M q ∧ Sig i q P := by
  induction r with
  | var => exact ⟨_,.refl _,h⟩
  | lam b ih =>
    cases h with
    | lam a =>
      obtain ⟨_,v,w⟩ := ih a
      exact ⟨_,.lam v,.lam w⟩
  | app f g l k =>
    cases h with
    | app a b =>
      obtain ⟨_,v,w⟩ := l a
      obtain ⟨_,t,u⟩ := k b
      exact ⟨_,.app v t,.app w u⟩
  | root f g l k =>
    cases h with
    | app a b =>
      cases a with
      | lam a =>
        obtain ⟨_,u,v⟩ := l a
        obtain ⟨_,w,z⟩ := k b
        refine ⟨_,.root u w,v.subst (by rfl) ?_⟩
        intro i
        cases i with
        | none => exact z
        | some => exact .var

theorem Sig.liftRed (h : Sig i M N) (r : Red N P) : ∃ q, Red M q ∧ Sig i q P := by
  induction r generalizing M with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.pull a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step u w,z⟩

theorem Sig.push (h : Sig i N M) (r : Par N P) :
    ∃ q, Par M q ∧ Sig i P q := by
  induction r with
  | var => exact ⟨_,.refl _,h⟩
  | lam b ih =>
    cases h with
    | lam a =>
      obtain ⟨_,v,w⟩ := ih a
      exact ⟨_,.lam v,.lam w⟩
  | app f g l k =>
    cases h with
    | spot =>
      have q := rigO (.app f g)
      rw [q]
      exact ⟨_,.refl _,.spot⟩
    | app a b =>
      obtain ⟨_,v,w⟩ := l a
      obtain ⟨_,t,u⟩ := k b
      exact ⟨_,.app v t,.app w u⟩
  | root f g l k =>
    cases h with
    | spot =>
      have q := rigO (.root f g)
      rw [q]
      exact ⟨_,.refl _,.spot⟩
    | app a b =>
      cases a with
      | lam a =>
        obtain ⟨_,u,v⟩ := l a
        obtain ⟨_,w,z⟩ := k b
        refine ⟨_,.root u w,v.subst (by rfl) ?_⟩
        intro i
        cases i with
        | none => exact z
        | some => exact .var

theorem Sig.move (h : Sig i N M) (r : Red N P) : ∃ q, Red M q ∧ Sig i P q := by
  induction r generalizing M with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,u,v⟩ := h.push a
    obtain ⟨_,w,z⟩ := ih v
    exact ⟨_,.step u w,z⟩


#print axioms Sig.move
#print axioms Sig.liftRed


variable {e : Table A}

theorem Sig.pair {x y a b : T A} (h : Sig i (x ·ₗ y) (a ·ₗ b)) :
    Sig i x a ∧ Sig i y b := by
  cases h with
  | app k l => exact ⟨k,l⟩

theorem Sig.body {x y : T (Option A)} (h : Sig i (T.lam x) (T.lam y)) :
    Sig (some i) x y := by
  cases h with
  | lam k => exact k

theorem Sig.strip {x y : T A} (h : Sig (some i) (wA x) (wA y)) :
    Sig i x y := by
  have g : ∀ a, Sig i (plug x a) (plug x a) := fun _ => .id _
  have j := h.subst (j := i) rfl g
  unfold wA at j
  rw [cancel,cancel] at j
  exact j

def Found (i : A) (X : T A) (D : T A → Prop) (Z : T (Option A)) : Prop :=
  ∃ Y P Q, D Y ∧ Red X P ∧ Red Y Q ∧ Sig i P Q ∧ bsize P < bsize Z

theorem larger (w : Found i X D U) (l : bsize U < bsize Z) : Found i X D Z := by
  obtain ⟨_,_,_,a,b,h,s,d⟩ := w
  exact ⟨_,_,_,a,b,h,s,Nat.lt_trans d l⟩

def StagesAgree (i : A) (c e : Table A) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k M R N S W}, (M = X ∨ Has c X k R) → D N → Tail e D k S →
    Red (stage c k M R) Z → Red (stage e k N S) W → Sig (some i) Z W → Found i X D Z

def TailsAgree (i : A) (c e : Table A) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ {k R S W}, Has c X k R → Tail e D k S →
    Red R Z → Red S W → Sig (some i) Z W → Found i X D Z

def Smaller (i : A) (c e : Table A) (X : T A) (D : T A → Prop)
    (Z : T (Option A)) :=
  ∀ z, bsize z < bsize Z → StagesAgree i c e X D z ∧ TailsAgree i c e X D z

theorem readOp (a : Ends e D) (ih : Smaller i c e X D (V ·ₗ U)) (d : D N)
    (l : View c k X V) (r : View e k N W) (s : Sig (some i) V W) :
    Found i X D (V ·ₗ U) := by
  cases l with
  | @visible f m p =>
    cases r with
    | @visible g n q =>
      exact ⟨_,_,_,d,p,q,s.pair.2.pair.2.strip,by simp only [bsize,wA,bsizeRen]; omega⟩
    | pending => cases s
  | @pending b p =>
    cases r with
    | visible => cases s
    | pending q =>
      have lt : bsize (ren closeName b) < bsize (lam b ·ₗ U) := by
        simp only [bsizeRen,bsize]; omega
      exact larger ((ih _ lt).1 (.inr .first) (a _).1
        (.cons d .nil .name) p q (s.body.rename closeName)) lt

theorem stages (a : Ends e D) (ih : Smaller i c e X D Z) : StagesAgree i c e X D Z := by
  intro k M R N S W h g t r s w
  obtain ⟨_,_,v,u,f,rfl,l,a1⟩ := stageCases r
  obtain ⟨_,_,_,_,b,rfl,d,a2⟩ := stageCases s
  obtain ⟨n,w'⟩ := onRight a b g t
  rcases onLeft f h with rfl | z
  · exact readOp a ih n l d w.pair.1
  · have lt : bsize u < bsize (v ·ₗ u) := by rw [bsize]; omega
    exact larger ((ih _ lt).2 z w' a1 a2 w.pair.2) lt

theorem rightItem (a : Ends e D)
    (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (d : Tail e D k S) (r : Red S W) (s : Sig (some i) Z W) :
    ∃ N V W', D N ∧ Tail e D (k+1) V ∧ Tail e D k W' ∧
      Red (stage e (k+1) N V ·ₗ W') W := by
  obtain ⟨_,_,rfl,h,_⟩ := parts l
  cases d with
  | name =>
    have er : Rigid (free : T (Option A)) := by intro _ g; cases g; rfl
    cases er.eq r
    cases s
  | cons n t u => exact ⟨_,_,_,n,t,u,r⟩
  | nil =>
    rcases gCases r with ⟨_,_,_,rfl,f⟩ | later
    · obtain ⟨_,v,g⟩ := s.pair.1.liftRed f
      cases g
      exact (noLam (h.trans v)).elim
    · exact ⟨_,_,_,(a _).2,.nil,.nil,later⟩

theorem items (a : Ends e D) (ih : Smaller i c e X D Z)
    (h : (M = X ∨ Has c X (k+1) U) ∨ Has c X k R)
    (d : Tail e D k S) (l : Red (stage c (k+1) M U ·ₗ R) Z)
    (r : Red S W) (s : Sig (some i) Z W) : Found i X D Z := by
  obtain ⟨_,_,_,g,t,u,b⟩ := rightItem a l d r s
  obtain ⟨v,w,rfl,p,q⟩ := parts l
  obtain ⟨_,_,rfl,f,j⟩ := parts b
  rcases h with i | i
  · have lt : bsize v < bsize (v ·ₗ w) := by rw [bsize]; omega
    exact larger ((ih _ lt).1 i g t p f s.pair.1) lt
  · have lt : bsize w < bsize (v ·ₗ w) := by rw [bsize]; omega
    exact larger ((ih _ lt).2 i u q j s.pair.2) lt

theorem tails (a : Ends e D) (ih : Smaller i c e X D Z) :
    TailsAgree i c e X D Z := by
  intro k R S W h d l r s
  cases h with
  | first => exact items a ih (.inl (.inl rfl)) d l r s
  | deep t => exact items a ih (.inl (.inr t)) d l r s
  | later t => exact items a ih (.inr t) d l r s

theorem compare (i : A) (a : Ends e D) (X : T A) (Z : T (Option A)) :
    StagesAgree i c e X D Z ∧ TailsAgree i c e X D Z := by
  have ih : Smaller i c e X D Z := by
    intro z lt
    exact compare i a X z
  exact ⟨stages a ih,tails a ih⟩
termination_by bsize Z

theorem look (c e : Table A) (x y r s : T A)
    (l : Red (listAt c x) r) (h : Red (listAt e y) s) (d : Sig i r s) :
    ∃ t v w, (t = y ∨ Literal e t) ∧ Red x v ∧ Red t w ∧ Sig i v w ∧ bsize v < bsize r := by
  obtain ⟨u,rfl,p⟩ := Shorten.binder l
  obtain ⟨v,rfl,q⟩ := Shorten.binder h
  have j : Ends e (fun t => t = y ∨ Literal e t) :=
    fun k => ⟨.inr ((ends e k).1),.inr ((ends e k).2)⟩
  exact (compare (c := c) i j x u).1 (k := 0) (.inl rfl) (.inl rfl) .nil p q d.body

#print axioms look


theorem coupled (d : Sig i M N) (l : Beta X M) (r : Beta P N) :
    ∃ b c, Red X b ∧ Red P c ∧ Sig i b c := by
  obtain ⟨_,u,v⟩ := churchRosser.mp l
  obtain ⟨_,a,b⟩ := d.move v
  obtain ⟨_,j,k⟩ := churchRosser.mp (r.trans a.sound)
  obtain ⟨_,m,n⟩ := b.liftRed k
  exact ⟨_,_,u.trans m,j,n⟩

open Factor (I K weaken)
open Cloak (f run word)
open Injective (box fst)
open FreshLink (ring)
variable {h z g a s t : Closed} {p q m n r l v w : Cloak.Body} {b j0 : Bool}

def bag (s : Closed) : Cloak.Body := box f (ren some s)
def enter (s : Closed) (q : Cloak.Body) := sub (Fork.value (bag s)) q
def right (b : Bool) (h z s : Closed) := run b (ren some h) (ren some z) ·ₗ bag s
def leftCall (b : Bool) (h z s : Closed) (q : Cloak.Body) :=
  run b (ren some h) (ren some z) ·ₗ enter s q

theorem putBag (s : Closed) : Cloak.fill o (bag s) = box o s := by
  rw [Cloak.fill,bag,Injective.subBox,cancel]
  rfl

theorem putOld (s : Closed) (q : Cloak.Body) :
    Cloak.fill o (enter s q) = Cloak.fill (box o s) q := by
  rw [Cloak.fill,enter,subSub,Cloak.fill]
  congr 1
  funext i
  cases i with
  | none => exact putBag s
  | some i => cases i

theorem sigBag (s : Closed) : Sig none (ren some (box o s)) (bag s) := by
  unfold bag box
  rw [ren,ren,ren,renRen,renRen,renRen]
  exact .lam (.app (.app .var .spot) (.id _))

theorem diagonalize (x : T Bool) (s : Closed) :
    sub (Fork.hand (bag s) (bag s)) x = enter s (ren Fork.joinVar x) := by
  rw [enter,subRen]
  congr 1
  funext i;cases i <;> rfl

theorem insert {B : Type} {j : B} (m : T A) (σ τ : A → T B)
    (d : ∀ i, Sig j (σ i) (τ i)) : Sig j (sub σ m) (sub τ m) := by
  induction m generalizing B with
  | var i => exact d i
  | app _ _ l r => exact .app (l _ _ d) (r _ _ d)
  | lam _ g =>
    apply Sig.lam
    apply g
    rintro (_|i)
    · exact .var
    · exact (d i).rename some

theorem unequal (x : T Bool) (s : Closed) :
    Sig none (sub (Fork.hand (ren some (box o s)) (bag s)) x)
      (sub (Fork.hand (bag s) (bag s)) x) := by
  apply insert
  intro i
  cases i
  · exact sigBag s
  · exact .id _

theorem bridge (d : Beta (p ·ₗ q) (Relay.gate b z h))
    (l : Beta (Cloak.fill (box o s) p) (run j0 g a))
    (e : Beta (Cloak.fill (box o s) q) (box o t)) :
    ∃ c v, Red (leftCall j0 g a s q) c ∧ Red (right b h z s) v ∧ Sig none c v := by
  obtain ⟨_,_,u,v⟩ := Fork.emerge d (Cloak.switchCheck l (Cloak.checkRun _ _ _)) e
  apply coupled (unequal _ s)
  · have r := Probes.subRed (Fork.hand (ren some (box o s)) (bag s)) u
    rw [Fork.two,sub,Fork.feed,Fork.feed,Fork.hand,Fork.hand] at r
    have l' := weaken l some
    rw [Relay.renRun,Cloak.fill,renSub] at l'
    have i : (fun i => ren some (plug (box o s) i)) = Fork.value (ren some (box o s)) := by
      funext i;cases i with
      | none => rfl
      | some i => cases i
    rw [i] at l'
    exact (Beta.app l'.symm .refl).trans r.sound
  · rw [diagonalize,enter]
    have r := Probes.subRed (Fork.value (bag s)) v
    rw [Relay.gate,← Relay.renRun,sub,subRen] at r
    have l : (fun i : Empty => Fork.value (bag s) (some i)) = fun i => var (some i) := by
      funext i;cases i
    rw [l,←BohmSeed.renAsSub,Relay.renRun] at r
    exact r.sound

#print axioms bridge


theorem Sig.kept (h : Sig i M N) (s t : A → T B) (e : sub s N = sub t N) :
    sub s M = sub t M := by
  induction h generalizing B with
  | spot => rfl
  | var => exact e
  | app _ _ l r =>
    obtain ⟨u,v⟩ := T.app.inj e
    rw [sub,sub,l _ _ u,r _ _ v]
  | lam _ g => exact congrArg T.lam (g _ _ (T.lam.inj e))

theorem Sig.ident (h : Sig i M I) : M = I := by
  cases h with
  | lam u => cases u; rfl

theorem Sig.fireHold {x y : T A} {d : T (Option A)}
    (h : Sig i (T.lam d) (FreshLink.hold x)) :
    ∃ r, Red (T.lam d ·ₗ y) r ∧ Sig i r x ∧ bsize r < bsize (T.lam d ·ₗ y) := by
  have v := h.body
  change Sig (some i) d (ren some x) at v
  have e := v.kept (plug y) (plug I) (by rw [cancel,cancel])
  have g : ∀ a, Sig i (plug I a) (plug I a) := fun _ => .id _
  have j := v.subst (j := i) rfl g
  rw [cancel] at j
  refine ⟨_,?_,j,?_⟩
  · rw [←e]
    exact .step (.root (.refl _) (.refl _)) .refl
  · have a : ∀ l, bsize (plug (I : T A) l) = 0 := by
      rintro (_|i) <;> rfl
    rw [FreshLink.bsizeSub d _ a]
    simp only [bsize]; omega

def Mate (i : A) (X Y : T A) (n : Nat) :=
  ∃ P Q, Red X P ∧ Red Y Q ∧ Sig i P Q ∧ bsize P < n

theorem mateI {x y : T A} {n : Nat} (h : Mate i x (I ·ₗ y) n) : Mate i x y n := by
  obtain ⟨u,v,r,s,d,k⟩ := h
  have a : WeakHead.Head (I ·ₗ y) y := .root
  rcases Shorten.expose a s with l|l
  · cases l with
    | app f g =>
      have t : Rigid (I : T A) := Factor.normalRigid rfl
      cases t.eq f.red
      cases d with
      | @app _ _ _ a _ _ p q =>
        cases p.ident
        have red : WeakHead.Head (I ·ₗ a) a := .root
        exact ⟨_,_,r.trans (.step red.par .refl),g,q,
          by simp only [bsize] at k; omega⟩
  exact ⟨_,_,r,l,d,k⟩

theorem mateHold {x y z : T A} {n : Nat}
    (h : Mate i x (FreshLink.hold z ·ₗ y) n) : Mate i x z n := by
  obtain ⟨u,v,r,s,d,k⟩ := h
  have a : WeakHead.Head (FreshLink.hold z ·ₗ y) (sub (plug y) (ren some z)) := .root
  rw [cancel] at a
  rcases Shorten.expose a s with l|l
  · cases l with
    | app f g =>
      obtain ⟨_,rfl,u⟩ := Shorten.binder f.red
      obtain ⟨_,j,rfl⟩ := unrename _ u
      cases d with
      | @app _ _ _ a _ _ p q =>
        cases p with
        | lam v =>
          obtain ⟨_,b,c,e⟩ := Sig.fireHold (y := a) (.lam v)
          exact ⟨_,_,r.trans b,j,c,Nat.lt_trans e k⟩
  exact ⟨_,_,r,l,d,k⟩

theorem mateIndex {x a z : T A} {n : Nat} {k : Nat}
    (h : Mate i x (index (table z a) k) n) : Mate i x a n := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (mateI h)

theorem mateLiteral {x a z v : T A} {n : Nat}
    (d : Literal (table z a) v) (h : Mate i x v n) :
    Mate i x a n ∨ Mate i x z n := by
  obtain ⟨k,rfl|rfl⟩ := d
  · exact .inl (mateIndex (z := z) (k := k) (mateI h))
  exact .inr (mateHold (mateI h))

#print axioms mateLiteral


open FreshLink (wrap wrapAt)
open CurryRow (Chooses Tall)
open Cloak (alternative noTallLam)

def Lit (m : Cloak.Body) := ∃ a b, Beta m (f ·ₗ a ·ₗ b)

theorem varTwo (d : Red (f ·ₗ m ·ₗ n) r) : ∃ a b, r = f ·ₗ a ·ₗ b := by
  generalize he : f ·ₗ m ·ₗ n = x at d
  induction d generalizing m n with
  | refl => exact ⟨_,_,he.symm⟩
  | step t _ ih =>
    cases he
    cases t with
    | app j _ =>
      cases j with
      | app a _ => cases a; exact ih rfl

theorem Lit.pass {k : Nat} (u : Lit m) (d : Mate none m n k) : Lit n := by
  obtain ⟨_,_,p⟩ := u
  obtain ⟨_,_,r,s,g,_⟩ := d
  obtain ⟨_,v,w⟩ := churchRosser.mp (r.sound.symm.trans p)
  obtain ⟨_,_,rfl⟩ := varTwo w
  obtain ⟨_,c,h⟩ := g.move v
  cases h with
  | app a _ =>
    cases a with
    | app b _ =>
      cases b
      exact ⟨_,_,(s.trans c).sound⟩

theorem Lit.atO (u : Lit m) : Tall (Cloak.fill o m) := by
  obtain ⟨_,_,v⟩ := u
  exact ⟨_,_,Twin.betaSub (plug o) v⟩

theorem Lit.atAlt (u : Lit m) : Beta (Cloak.fill alternative m) I := by
  obtain ⟨a,b,v⟩ := u
  have g : Beta (Cloak.fill alternative m)
      (alternative ·ₗ Cloak.fill alternative a ·ₗ Cloak.fill alternative b) :=
    Twin.betaSub (plug alternative) v
  exact g.trans ((Beta.app (constApply _ _) .refl).trans (constApply _ _))

theorem Lit.notClosed (u : Lit (ren some z)) : False := by
  have k := u.atO
  have l := u.atAlt
  rw [Cloak.fill,cancel] at k l
  exact noTallLam k l

theorem Lit.notLow (u : Lit m) (e : Beta m (o ·ₗ n ·ₗ p)) : False := by
  have k : Tall (Cloak.fill alternative m) := ⟨_,_,Twin.betaSub (plug alternative) e⟩
  exact noTallLam k u.atAlt

theorem Lit.notWord (u : Lit (word (ren some h) m n)) (e : Chooses h) : False := by
  obtain ⟨k,d,_⟩ := Cloak.streamStep (Cloak.beginStream e)
  have l := Probes.subRed (Fork.value (wrap m n)) d.red
  have q : (fun i : Empty => Fork.value (wrap m n) (some i)) = fun i => var (some i) := by
    funext i;cases i
  rw [Cloak.beginAt,sub,subRen,q,←BohmSeed.renAsSub] at l
  exact u.notLow (l.sound.trans (wrapAt _ _ _))

theorem readBag (s : Closed) : Beta (fst (bag s)) f := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  exact (Beta.app Beta.root .refl).trans (constApply _ _)

theorem carried (d : Red (fst q) (fst f)) (s : Closed) : Beta (fst (enter s q)) f := by
  have k : Red (fst (enter s q)) (fst (bag s)) := Probes.subRed (Fork.value (bag s)) d
  exact k.sound.trans (readBag s)

theorem litCall (u : Beta (fst m) f) (j : Bool) (p l : Cloak.Body) :
    Lit (run j p l ·ₗ m) :=
  ⟨_,_,(Cloak.goPath j p l m).red.sound.trans (.app (.app u .refl) .refl)⟩

#print axioms Lit.pass
#print axioms Lit.notWord
#print axioms carried


theorem width {m v w r : Cloak.Body} (g : Beta m f) (l : Red (m ·ₗ v ·ₗ w) r) :
    ∃ k x y, r = k ·ₗ x ·ₗ y ∧ Beta k f ∧ Red w y := by
  generalize he : m ·ₗ v ·ₗ w = z at l
  induction l generalizing m v w with
  | refl => exact ⟨_,_,_,he.symm,g,.refl⟩
  | step q _ ih =>
    cases he
    cases q with
    | app k j =>
      cases k with
      | app a _ =>
        obtain ⟨_,_,_,e,f,h⟩ := ih (a.sound.symm.trans g) rfl
        exact ⟨_,_,_,e,f,.step j h⟩
      | root =>
        obtain ⟨_,l,u⟩ := churchRosser.mp g
        obtain ⟨_,rfl,_⟩ := Shorten.binder l
        cases Rigid.eq (rigidSpine none 0) u

def Here (m r : Cloak.Body) :=
  ∃ k w, r = k ·ₗ w ∧ Cloak.Checks (Cloak.fill o k) ∧ Red m w

def There (x z h r : Cloak.Body) :=
  ∃ k t y, r = k ·ₗ t ·ₗ y ∧ Beta k f ∧ Red (ring z (word h z x) x) y

def action (j : Bool) (g a : Closed) (v : Cloak.Body) :=
  run j (ren some g) (ren some a) ·ₗ v

theorem sides (j : Bool) (g a : Closed) (u : Beta (fst v) f)
    (l : Red (action j g a v) r) :
    Here v r ∨ There (action j g a v) (CurryRow.field j (ren some a) (action j g a v))
      (ren some g) r := by
  have early {k w : Cloak.Body} (d : r = k ·ₗ w)
      (e : Red (run j (ren some g) (ren some a)) k) (p : Red v w) : Here v r := by
    refine ⟨_,_,d,?_,p⟩
    rw [←Relay.renRun] at e
    have q := Probes.subRed (plug o) e
    rw [cancel] at q
    exact Cloak.switchCheck q.sound.symm (Cloak.checkRun j g a)
  have st := Cloak.goStep j (ren some g) (ren some a)
  rcases Shorten.expose (.left st) l with k|k
  · cases k with
    | app e p => exact .inl (early rfl e.red p)
  rcases Shorten.expose (Cloak.jobStep _ _ _ _) k with w|w
  · cases w with
    | app e p => exact .inl (early rfl (.step st.par e.red) p)
  exact .inr (width u w)

theorem mixed (u : Here v r) (d : There m n p w)
    (k : Cloak.fill o r = Cloak.fill o w) : False := by
  obtain ⟨_,_,rfl,h,_⟩ := u
  obtain ⟨_,_,_,rfl,g,_⟩ := d
  have t := (app.inj k).1
  unfold Cloak.fill at h
  rw [t] at h
  exact Cloak.stopId h (.app (Twin.betaSub (plug o) g) .refl)

theorem paired (u : Here v r) (d : Here w l) (k : Sig none r l) :
    Beta (Cloak.fill o v) (Cloak.fill o w) := by
  obtain ⟨_,_,rfl,_,a⟩ := u
  obtain ⟨_,_,rfl,_,b⟩ := d
  have e := k.pair.2.back (plug o) rfl
  have t := Probes.subRed (plug o) a
  rw [e] at t
  exact t.sound.trans (Probes.subRed (plug o) b).sound.symm

#print axioms sides
#print axioms paired
#print axioms mixed


theorem late {x y z' h' : Cloak.Body} (e : Chooses h) (d : Lit x)
    (u : There x z' h' r)
    (v : There y (CurryRow.field b (ren some z) y) (ren some h) w)
    (k : Sig none r w) : Mate none x y (bsize r) := by
  obtain ⟨iL,tL,yL,rfl,_,a⟩ := u
  obtain ⟨_,_,_,rfl,_,c⟩ := v
  rw [listEq] at a c
  obtain ⟨t,_,_,it,p,q,rel,lt⟩ := look _ _ _ _ _ _ a c k.pair.2
  have step : Mate none x t (bsize (iL ·ₗ tL ·ₗ yL)) := by
    exact ⟨_,_,p,q,rel,by simp only [bsize]; omega⟩
  rcases it with rfl|it
  · exact step
  rcases mateLiteral it step with first|second
  · exact ((d.pass first).notWord e).elim
  cases b with
  | false => exact (Lit.notClosed (z := z) (d.pass second)).elim
  | true => exact second

theorem descend {r l : Cloak.Body} (e : Chooses h) (u : Beta (fst v) f) (j : Beta (fst w) f)
    (p : Red (action j0 g a v) r) (q : Red (action b h z w) l) (d : Sig none r l) :
    Beta (Cloak.fill o v) (Cloak.fill o w) := by
  rcases sides _ _ _ u p with x|x
  · rcases sides _ _ _ j q with y|y
    · exact paired x y d
    exact (mixed x y (d.back (plug o) rfl)).elim
  rcases sides _ _ _ j q with y|y
  · exact (mixed y x (d.back (plug o) rfl).symm).elim
  obtain ⟨_,_,p',q',d',lt⟩ := late e (litCall u _ _ _) x y d
  exact descend e u j p' q' d'
termination_by bsize r
decreasing_by exact lt

theorem agreement (c : Chooses h) (d : Beta (p ·ₗ q) (Relay.gate b z h))
    (l : Beta (Cloak.fill (box o s) p) (run j0 g a))
    (e : Beta (Cloak.fill (box o s) q) (box o t)) : Beta s t := by
  obtain ⟨_,_,x,y,k⟩ := bridge d l e
  have z := descend c (carried (Fork.first d l e) s) (readBag s) x y k
  rw [putOld,putBag] at z
  exact (Injective.project (z.symm.trans e)).2

theorem unique {m' : Closed} (c : Chooses h) (d : Chooses g)
    (v : Relay.Meets b z h s m') (w : Relay.Meets j0 a g t m') : Beta s t := by
  rcases Relay.peak.mp ⟨_,v,w⟩ with ⟨_,_,p,l,e⟩|⟨_,_,p,l,e⟩
  · exact agreement c p l e
  exact (agreement d p l e).symm

#print axioms late
#print axioms descend
#print axioms agreement
#print axioms unique

end FrontierResearch.Streak
```
