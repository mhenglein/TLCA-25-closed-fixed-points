import FrontierResearch.OpenFixedEquations.Choices

/-! A spare occurrence in a discarded argument disappears. Read the
whole packet from its two closed fields, even after independent reductions. -/
namespace FrontierResearch.OpenFixedEquations.Parse
open T Factor BohmSeed Bohm Recurrence Probes Engine OpenFixedEquations.Choices
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {a b c d : T A} {z : A} {e : Reading}

inductive Read (e : Reading) : {A : Type} → A → T A → T A → Prop where
  | raw {A : Type} {z i : A} : i ≠ z → Read e z (var i) (var i)
  | token {A : Type} {z : A} {p q : Key} :
      Read e z (packet p q (var z)) (mark e p q (var z))
  | discard {A : Type} {z : A} {a b : T A} :
      Read e z a b → Read e z (const a ·ₗ var z) b
  | ap {A : Type} {z : A} {a b c d : T A} :
      Read e z a c → Read e z b d → Read e z (a ·ₗ b) (c ·ₗ d)
  | bind {A : Type} {z : A} {a b : T (Option A)} :
      Read e (some z) a b → Read e z (lam a) (lam b)

theorem never (h : Read e z (var z) b) : False := by
  cases h with
  | raw n => exact n rfl

theorem halfInj {p q : Key} (v : halfOf p (var z) = halfOf q (var z)) : p = q := by
  rw [spread,spread] at v
  simp only [T.app.injEq,T.lam.injEq,true_and] at v
  exact Prod.ext (Generator.renInj _ (fun i => nomatch i) v.1)
    (Generator.renInj _ (fun i => nomatch i) v.2)

theorem unique (h : Read e z a b) (k : Read e z a c) : b = c := by
  induction h with
  | raw _ => cases k; rfl
  | @token _ z p q =>
    generalize v : packet p q (var z) = t at k
    cases k with
    | token =>
      have f := T.app.inj (T.app.inj v).1
      cases halfInj f.1
      cases halfInj f.2
      rfl
    | ap _ r =>
      have d := (T.app.inj v).2
      exact (never (d.symm ▸ r)).elim
    | _ => cases v
  | @discard _ _ a _ _ ih =>
    generalize q : const a = m at k
    cases k with
    | token => contradiction
    | discard t =>
      have u := Generator.renInj _ (fun _ _ => Option.some.inj) (T.lam.inj q)
      exact ih (u.symm ▸ t)
    | ap _ r => exact (never r).elim
  | ap _ r u v =>
    cases k with
    | ap p q => rw [u p,v q]
    | token => exact (never r).elim
    | discard => exact (never r).elim
  | bind _ ih => cases k with | bind t => rw [ih t]

theorem rename (h : Read e z a b) {u : A → B} (k : ∀ x, x ≠ z → u x ≠ u z) :
    Read e (u z) (ren u a) (ren u b) := by
  induction h generalizing B with
  | raw d => exact .raw (k _ d)
  | token =>
    simp only [renAsSub,packSubst,markSub,sub]
    exact .token
  | discard _ ih =>
    rw [renAsSub]; simp only [sub,const,shift]; rw [← renAsSub]
    exact .discard (ih k)
  | ap _ _ l r => exact .ap (l k) (r k)
  | bind _ ih =>
    apply Read.bind
    apply ih (u := Option.map u)
    rintro (_|x) d
    · simp
    exact fun t => k x (fun v => d (congrArg some v)) (Option.some.inj t)

theorem assign (h : Read e z a b) {s t : A → T B} {y : B} (d : s z = var y)
    (f : t z = var y) (k : ∀ x, x ≠ z → Read e y (s x) (t x)) :
    Read e y (sub s a) (sub t b) := by
  induction h generalizing B with
  | raw n => exact k _ n
  | token => simp only [packSubst,markSub,sub,d,f]; exact .token
  | discard _ ih =>
    simp only [sub,const,shift,d]
    exact .discard (ih d f k)
  | ap _ _ l r => exact .ap (l d f k) (r d f k)
  | bind _ ih =>
    apply Read.bind
    apply ih (s := up s) (t := up t)
    · rw [up,d]; rfl
    · rw [up,f]; rfl
    rintro (_|x) n
    · exact .raw (by simp)
    exact rename (k x (fun v => n (congrArg some v))) (u := some)
      (fun _ w u => w (Option.some.inj u))

theorem contract {m n : T (Option A)} (h : Read e (some z) m n) (g : Read e z a b) :
    Read e z (sub (plug a) m) (sub (plug b) n) := by
  apply assign (s := plug a) (t := plug b) h rfl rfl
  rintro (_|x) d
  · exact g
  exact .raw (fun p => d (congrArg some p))

theorem lift (m : T B) {s t : B → T A} (k : ∀ x, Read e z (s x) (t x)) :
    Read e z (sub s m) (sub t m) := by
  induction m generalizing A with
  | var x => exact k x
  | app _ _ l r => exact .ap (l k) (r k)
  | lam _ ih =>
    apply Read.bind
    apply ih
    rintro (_|x)
    · exact .raw (by simp)
    exact rename (k x) (u := some) (fun _ w v => w (Option.some.inj v))

theorem closed (W : Closed) : Read e z (closedIn W) (closedIn W) := by
  simp only [closedIn,renAsSub]
  exact lift _ (fun x => nomatch x)

theorem printed (p : Key) (h : Read e z a b) : Read e z (offers p a) (offers p b) :=
  .bind (.ap (.raw (by simp)) (rename ((h.ap (closed _)).ap (closed _)) (u := some)
    (fun _ w t => w (Option.some.inj t))))

theorem solver (e : Reading) (p : Key) (z : A) :
    Read e z (solve p (var z)) (out p (mark e p p (var z))) :=
  .ap (.ap .token (closed _)) (closed _)

end FrontierResearch.OpenFixedEquations.Parse
