import FrontierResearch.FiniteSections.Tag

/-! Track whole packets in the open term. After the first contraction
the old outer tag lies in a syntactically unused argument. -/
namespace FrontierResearch.FiniteSections.Guard
open T Factor BohmSeed Bohm Recurrence Tag
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {a b : T A} {z : A} {e : Program}

def packet (e : Program) (z : A) :=
  wing e (var z) ·ₗ wing e (var z) ·ₗ var z

inductive Safe (e : Program) : {A : Type} → A → T A → Prop where
  | raw {A : Type} {z i : A} : i ≠ z → Safe e z (var i)
  | sealedTag {A : Type} {z : A} : Safe e z (packet e z)
  | dead {A : Type} {z : A} {a : T A} : Safe e z a → Safe e z (const a ·ₗ var z)
  | ap {A : Type} {z : A} {a b : T A} : Safe e z a → Safe e z b → Safe e z (a ·ₗ b)
  | bind {A : Type} {z : A} {m : T (Option A)} : Safe e (some z) m → Safe e z (lam m)

theorem shiftSafe (h : Safe e z a) {u : A → B} (k : ∀ x, x ≠ z → u x ≠ u z) :
    Safe e (u z) (ren u a) := by
  induction h generalizing B with
  | raw d => exact .raw (k _ d)
  | sealedTag =>
    rw [renAsSub]; simp only [packet,sub,wingSub]
    exact .sealedTag
  | dead _ ih =>
    rw [renAsSub]; simp only [sub,const,shift]; rw [← renAsSub]
    exact .dead (ih k)
  | ap _ _ l r => exact .ap (l k) (r k)
  | bind _ ih =>
    apply Safe.bind
    apply ih (u := Option.map u)
    rintro (_|x) d
    · simp
    exact fun t => k x (fun v => d (congrArg some v)) (Option.some.inj t)

theorem assign (h : Safe e z a) {s : A → T B} {y : B} (d : s z = var y)
    (k : ∀ x, x ≠ z → Safe e y (s x)) : Safe e y (sub s a) := by
  induction h generalizing B with
  | raw n => exact k _ n
  | sealedTag => simp only [packet,sub,wingSub,d]; exact .sealedTag
  | dead _ ih =>
    simp only [sub,const,shift,d]
    exact .dead (ih d k)
  | ap _ _ l r => exact .ap (l d k) (r d k)
  | bind _ ih =>
    apply Safe.bind
    apply ih (s := up s)
    · rw [up,d]; rfl
    rintro (_|x) n
    · exact .raw (by simp)
    exact shiftSafe (k x (fun v => n (congrArg some v))) (u := some)
      (fun _ w t => w (Option.some.inj t))

theorem contract {m : T (Option A)} (h : Safe e (some z) m) (g : Safe e z a) :
    Safe e z (sub (plug a) m) := by
  apply assign (s := plug a) (y := z) h rfl
  rintro (_|x) n
  · exact g
  exact .raw (fun t => n (congrArg some t))

theorem generic (m : T B) {s : B → T A} (k : ∀ x, Safe e z (s x)) :
    Safe e z (sub s m) := by
  induction m generalizing A with
  | var x => exact k x
  | app _ _ l r => exact .ap (l k) (r k)
  | lam _ ih =>
    apply Safe.bind
    apply ih
    rintro (_|x)
    · exact .raw (by simp)
    exact shiftSafe (k x) (u := some) (fun _ w t => w (Option.some.inj t))

theorem shield (W : Closed) : Safe e z (closedIn W) := by
  rw [closedIn,renAsSub]
  exact generic _ (fun x => nomatch x)

theorem code (e : Program) (z : A) : Safe e z (dataTerm e : T A) := by
  have u := shield (e := e) (z := z) (dataTerm e)
  simp only [closedIn,dataTerm,ren,renFold] at u
  exact u

theorem applyCall (F : Closed) (z : A) : Safe (compile F) z (call F (var z)) := by
  have h : Safe (compile F) z (run : T A) := shield run
  exact .ap (.ap .sealedTag h) (code _ _)

theorem print (h : Safe e z a) : Safe e z (emit e a) := by
  have g : Safe e z (run : T A) := shield run
  exact .bind (.ap (.raw (by simp)) (shiftSafe ((h.ap g).ap (code _ _)) (u := some)
    (fun _ w t => w (Option.some.inj t))))

theorem inert (e : Program) (z : A) : normal (wing e (var z)) = true := by
  change normal (ren some (emit e (var none ·ₗ var none ·ₗ ren some (var z)))) = true
  rw [normalRen,emit,normal,normal,normalRen]
  have hd : normal (dataTerm e : T (Option A)) = true := foldNormal _ _ _ _ e
  simp only [normal,absHead,hd]; rfl
theorem step (h : Safe e z a) (r : Par a b) : Safe e z b := by
  induction h with
  | raw d => cases r; exact .raw d
  | @sealedTag A z =>
    have hn := inert e z
    cases r with
    | app u v =>
      cases v
      cases u with
      | app l r =>
        rw [normalRigid hn l,normalRigid hn r]
        exact .sealedTag
      | root l r =>
        have hb : normal (const (emit e (var none ·ₗ var none ·ₗ
            ren some (var z)))) = true := hn
        rw [normalRigid hb l,normalRigid hn r,const,sub,shift,emitSub,sub,cancel]
        exact .dead (print .sealedTag)
  | @dead _ z a _ ih =>
    cases r with
    | app l r =>
      cases r
      cases l with
      | lam p =>
        obtain ⟨_,s,rfl⟩ := unrenameStep a p
        exact .dead (ih s)
    | root l r =>
      cases r
      obtain ⟨_,s,rfl⟩ := unrenameStep a l
      rw [cancel]; exact ih s
  | ap x _ l t =>
    cases r with
    | app u v => exact .ap (l u) (t v)
    | root u v =>
      cases x with
      | bind m =>
        cases l (.lam u) with
        | bind k => exact contract k (t v)
  | bind _ ih => cases r with | lam p => exact .bind (ih p)

theorem along (h : Safe e z a) (r : Red a b) : Safe e z b := by
  induction r with
  | refl => exact h
  | step p _ ih => exact ih (step h p)

theorem secure (F : Closed) (c : T Unit) :
    Safe (compile F) () (Live.useAt c (call F (var ()))) :=
  generic c (fun _ => applyCall _ _)

end FrontierResearch.FiniteSections.Guard
