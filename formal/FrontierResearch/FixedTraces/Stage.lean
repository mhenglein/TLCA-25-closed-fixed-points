import FrontierResearch.Links

/-! The literal stage calculations with an arbitrary open payload.

    `Stages` uses one free name over `Empty` and closed payloads.  This file
    repeats the description after replacing the closed payload by a term over
    an arbitrary type `A`.  The closed parameters are lifted with
    `Empty.elim`; the one stage name remains the distinguished `none` name.
-/
namespace FrontierResearch.FixedTraces.Stage
open T WeakHead Recurrence
open Stages
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A : Type}

def liftClosed (m : Closed) : T A := ren Empty.elim m

def free : T (Option A) := var none

def wA (m : T A) : T (Option A) := ren some m

def index (c : Data) : Nat → T A
  | 0 => liftClosed c.t
  | k+1 => liftClosed c.s ·ₗ index c k

def entry (c : Data) (k : Nat) : T A := liftClosed c.e ·ₗ index c k

def twice (c : Data) (k : Nat) : T A :=
  liftClosed c.e ·ₗ (liftClosed c.d ·ₗ index c k)

def fstAux (c : Data) : T (Option A) :=
  auxA free (wA (liftClosed c.e)) (wA (liftClosed c.s))

def sndAux (c : Data) : T (Option A) :=
  auxB free (wA (liftClosed c.e)) (wA (liftClosed c.s)) (wA (liftClosed c.d))

def G (c : Data) : T (Option A) := fixG (fstAux c) (sndAux c)

def F (c : Data) : T (Option A) := fixF (fstAux c) (G c)

def gAt (c : Data) (k : Nat) : T (Option A) := G c ·ₗ wA (index c k)

def fAt (c : Data) (k : Nat) : T (Option A) := F c ·ₗ wA (index c k)

def op (c : Data) (k : Nat) (M : T A) : T (Option A) :=
  fAt c k ·ₗ (free ·ₗ wA M)

def stage (c : Data) (k : Nat) (M : T A) (R : T (Option A)) : T (Option A) :=
  op c k M ·ₗ R

def item (c : Data) (k : Nat) (M : T A) : T (Option A) :=
  stage c k M (gAt c k)

def row (c : Data) (k : Nat) (M : T A) : T (Option (Option A)) :=
  w (op c k (entry c k)) ·ₗ (w (item c (k+1) M) ·ₗ var none)

theorem fill (c : Data) (k : Nat) (M : T A) (R : T (Option A)) :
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

theorem openRow (c : Data) (k : Nat) (M : T A) :
    ren closeName (row c k M) =
      stage c k (entry c k) (item c (k+1) M ·ₗ free) := by
  simp only [row,stage,ren]
  rw [closeWA,closeWA]
  rfl

theorem reachRow (c : Data) (k : Nat) (M : T A) :
    Path (op c k M) (lam (row c k M)) := by
  have e := (left (pathF (fstAux (A := A) c) (G (A := A) c))
      (wA (index (A := A) c k))).trans
      (pathA (free (A := A)) (wA (liftClosed (A := A) c.e))
        (wA (liftClosed (A := A) c.s)) (F (A := A) c) (G (A := A) c)
        (wA (index (A := A) c k)))
  refine (left e (free ·ₗ wA M)).trans (.step (fire ?_) .refl)
  simp only [w,wA,sub,BohmSeed.shift,plug,up,cancel,ren]
  rfl

def beforeG (c : Data) : T (Option A) :=
  b2 free (wA (liftClosed c.e)) (wA (liftClosed c.s)) (wA (liftClosed c.d))
    (F c) (G c)

theorem reachG (c : Data) :
    Path (G (A := A) c) (beforeG (A := A) c) :=
  (pathG (fstAux (A := A) c) (sndAux (A := A) c)).trans
    (pathB (free (A := A)) (wA (liftClosed (A := A) c.e))
      (wA (liftClosed (A := A) c.s)) (wA (liftClosed (A := A) c.d))
      (F (A := A) c) (G (A := A) c))

theorem finalG (c : Data) (k : Nat) :
    WeakHead.Head (beforeG (A := A) c ·ₗ wA (index (A := A) c k))
      (item (A := A) c (k+1) (twice (A := A) c k) ·ₗ
        gAt (A := A) c k) := by
  unfold beforeG b2
  apply fire
  simp only [w,wA,sub,cancel,plug]
  rfl

variable {c : Data} {k i : Nat} {M N : T A}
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
      (pathA (free (A := A)) (wA (liftClosed (A := A) c.e))
        (wA (liftClosed (A := A) c.s)) (F (A := A) c) (G (A := A) c)
        (wA (index (A := A) c k)))
    rcases cut e h with ⟨v,rfl,_⟩ | ⟨_,_,k⟩
    · exact .inl ⟨_,rfl⟩
    · have g := stop k
      rw [g] at t
      exact .inr (.inl (congrArg (fun f => f ·ₗ R) (g.trans (already t))))
  · rw [fill] at f
    exact .inr (.inr ⟨j,l,f⟩)

inductive Travel (c : Data) (k : Nat) :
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

inductive View (c : Data) (k : Nat) (M : T A) : T (Option A) → Prop where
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

theorem advance (c : Data) (k : Nat) (M : T A) :
    Red (item c k M)
      (stage c k (entry c k) (item c (k+1) M ·ₗ gAt c k)) := by
  have f := (left (reachRow c k M) (gAt c k)).red
  exact f.trans (.step (fire (fill c k _ _)).par .refl)

end FrontierResearch.FixedTraces.Stage
