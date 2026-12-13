import FrontierResearch.DuplicationGroups.Canonical

/-! Track free variables only when supplied with all four arguments of
    the canonical call. Arbitrary reductions inside the last argument
    are allowed. The first three are closed normal forms. -/
namespace FrontierResearch.DuplicationGroups.Calls
open T Factor BohmSeed Bohm Generator AllPoints Recurrence Probes Width
open FixedDescent.CanonicalSeeds (program step)
open Copies (lift)
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {F G : Closed} {f : A → Option Nat} {g : B → Option Nat}
variable {a b : T A} {s : A → T B} {r : B → A}

def call (F : Closed) (i : Nat) (x : T A) :=
  Tail.readSeed program i x ·ₗ closedIn F

theorem callSub (F : Closed) (i : Nat) (x : T A) (s : A → T B) :
    sub s (call F i x) = call F i (sub s x) := by
  rw [call,sub,Tail.readSeedSub,closedSub]; rfl

theorem callRen (F : Closed) (i : Nat) (x : T A) (r : A → B) :
    ren r (call F i x) = call F i (ren r x) := by rw [renAsSub,callSub,← renAsSub]

theorem atArg {x : T A} (h : Beta F G) (i : Nat) :
    Beta (call F i x) (call G i x) := .app .refl (weaken h Empty.elim)

inductive Full (F : Closed) : {A : Type} → (A → Option Nat) → T A → Prop where
  | ordinary {A : Type} {f : A → Option Nat} {x : A} : f x = none → Full F f (var x)
  | marked {A : Type} {f : A → Option Nat} {x : A} {i : Nat} {G : Closed} :
      f x = some i → Red F G → Full F f (call G i (var x))
  | app {A : Type} {f : A → Option Nat} {a b : T A} : Full F f a → Full F f b → Full F f (T.app a b)
  | lam {A : Type} {f : A → Option Nat} {a : T (Option A)} : Full F (lift f) a → Full F f (T.lam a)

theorem rename {u : A → B} (h : Full F f a) (p : ∀ x, g (u x) = f x) :
    Full F g (ren u a) := by
  induction h generalizing B with
  | ordinary d => exact .ordinary ((p _).trans d)
  | marked d k => rw [callRen]; exact .marked ((p _).trans d) k
  | app _ _ l w => exact .app (l p) (w p)
  | lam _ ih =>
    apply Full.lam
    apply ih
    rintro (_|x)
    · rfl
    · exact p x

theorem subst (h : Full F f a)
    (o : ∀ x, f x = none → Full F g (s x))
    (m : ∀ x i, f x = some i → ∃ y, s x = var y ∧ g y = some i) :
    Full F g (sub s a) := by
  induction h generalizing B with
  | ordinary d => exact o _ d
  | marked d l =>
    obtain ⟨y,p,q⟩ := m _ _ d
    rw [callSub,sub,p]
    exact .marked q l
  | app _ _ ih jh => exact .app (ih o m) (jh o m)
  | lam _ ih =>
    apply Full.lam
    apply ih
    · rintro (_|x) d
      · exact .ordinary rfl
      · exact rename (o x d) (fun _ => rfl)
    · rintro (_|x) i d
      · cases d
      obtain ⟨y,p,q⟩ := m x i d
      exact ⟨some y,by rw [up,p]; rfl,q⟩

theorem keep (h : Full F f a) (p : Par a b) : Full F f b := by
  induction h with
  | ordinary d => cases p; exact .ordinary d
  | @marked A f x i G d k =>
    have rigid : normal (Tail.readSeed program i (var x)) = true := by
      have q := foldNormal (A := Option (Option (Option (Option Empty))))
        (some (some (some none))) (some (some none)) (some none) none (compile program)
      simp only [Tail.readSeed,normal,absHead,closedIn,normalRen,tagNormal]
      exact q
    cases p with
    | app l w =>
      rw [normalRigid rigid l]
      obtain ⟨_,v,rfl⟩ := unrenameStep G w
      exact .marked d (k.trans (.step v .refl))
  | lam _ ih => cases p with | lam l => exact .lam (ih l)
  | app _ _ ih jh =>
    cases p with
    | app l w => exact .app (ih l) (jh w)
    | root l w =>
      have u := ih (.lam l)
      cases u with
      | lam u =>
        apply subst u
        · rintro (_|x) d
          · exact jh w
          · exact .ordinary d
        · rintro (_|x) i d
          · cases d
          · exact ⟨x,rfl,d⟩

theorem keepRed (h : Full F f a) (p : Red a b) : Full F f b := by
  induction p with
  | refl => exact h
  | step l _ ih => exact ih (keep h l)

theorem reflectClosed {y : T B} (p : ren r y = closedIn F) : y = closedIn F :=
  FixedDescent.Saturation.reflectRen Empty.elim (fun _ i => nomatch i) p

/-- Splitting a name cannot affect the closed arguments of a call. -/
theorem reflect (h : Full F f a) {y : T B} (p : ren r y = a)
    (v : ∀ x, g x = f (r x)) : Full F g y := by
  induction h generalizing B with
  | ordinary d =>
    cases y with
    | var z => exact .ordinary ((v _).trans ((congrArg _ (T.var.inj p)).trans d))
    | _ => contradiction
  | marked d k =>
    unfold call Tail.readSeed at p
    cases y with
    | app a b =>
      obtain ⟨p,t⟩ := T.app.inj p
      cases a with
      | app a c =>
        obtain ⟨p,q⟩ := T.app.inj p
        cases a with
        | app a e =>
          obtain ⟨p,u⟩ := T.app.inj p
          cases a with
          | app a w =>
            obtain ⟨p,z⟩ := T.app.inj p
            cases a with
            | var x =>
              rw [reflectClosed t,reflectClosed q,reflectClosed u,reflectClosed z]
              exact .marked ((v _).trans ((congrArg _ (T.var.inj p)).trans d)) k
            | _ => contradiction
          | _ => contradiction
        | _ => contradiction
      | _ => contradiction
    | _ => contradiction
  | app _ _ ih jh =>
    cases y with
    | app _ _ => exact .app (ih (T.app.inj p).1 v) (jh (T.app.inj p).2 v)
    | _ => contradiction
  | lam _ ih =>
    cases y with
    | lam _ =>
      apply Full.lam
      apply ih (T.lam.inj p)
      rintro (_|x)
      · rfl
      · exact v x
    | _ => contradiction

end FrontierResearch.DuplicationGroups.Calls
