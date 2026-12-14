import FrontierResearch.Links
import FrontierResearch.UniformViews.Expose

/-! Raw syntax uses one free name f for a unary operation. A template
    is the body of a closed abstraction. All equations below are beta only. -/
namespace FrontierResearch.FixedTraces.Put
open T Bohm BohmSeed Stages
open scoped Classical
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {A B : Type} {m n : T A} {f : A} {g : B} {c : Body}

def arg (m : T A) : Option Empty → T A
  | none => m
  | some x => nomatch x

def out (c : Body) (m : T A) := sub (arg m) c

noncomputable def set (f : A) (p : T A) (x : A) : T A :=
  if x = f then p else var x

noncomputable def put (c : Body) (f : A) (m : T A) :=
  sub (set f (closedIn (lam c))) m

theorem liftSet (f : A) (p : T A) :
    up (set f p) = set (some f) (ren some p) := by
  funext x
  cases x with
  | none => simp [up,set]
  | some x => by_cases h : x = f <;> simp [up,set,h,ren]

theorem closedRen (X : Closed) (s : A → B) : ren s (closedIn X) = closedIn X := by
  rw [closedIn,renRen]
  have e : (fun x : Empty => s (Empty.elim x)) = Empty.elim := by funext x; cases x
  rw [e]; rfl

theorem appPut (c : Body) (f : A) (m n : T A) :
    put c f (m ·ₗ n) = put c f m ·ₗ put c f n := rfl

theorem lamPut (c : Body) (f : A) (b : T (Option A)) :
    put c f (lam b) = lam (put c (some f) b) := by
  rw [put,sub,liftSet,closedRen]; rfl

theorem putF (c : Body) (f : A) : put c f (var f) = closedIn (lam c) := by
  simp [put,sub,set]

theorem putVar {x : A} (c : Body) (h : x ≠ f) : put c f (var x) = var x := by
  simp [put,sub,set,h]

theorem supply (c : Body) (m : T A) : Red (closedIn (lam c) ·ₗ m) (out c m) := by
  unfold closedIn out
  rw [ren]
  have e : sub (plug m) (ren (Option.map Empty.elim) c) = sub (arg m) c := by
    rw [subRen]; congr 1
    funext x; cases x with
    | none => rfl
    | some y => cases y
  rw [← e]
  exact .step WeakHead.Head.root.par .refl

theorem outSub (c : Body) (m : T A) (s : A → T B) :
    sub s (out c m) = out c (sub s m) := by
  rw [out,subSub,out]; congr 1
  funext x; cases x with
  | none => rfl
  | some y => cases y

theorem outLam {d : Shorten.Template} (m : T A) :
    ∃ b, out (lam d) m = lam b := ⟨_,rfl⟩

theorem outRed (c : Body) (h : Red m n) : Red (out c m) (out c n) := by
  induction h with
  | refl => exact .refl
  | @step _ _ _ p _ ih =>
    refine .step ((Par.refl c).subst ?_) ih
    intro x
    cases x with
    | none => exact p
    | some y => cases y

theorem compat {s : A → T B} {t : A → T B} (hs : s f = var g)
    (h : ∀ x, x ≠ f → Red (put c g (s x)) (t x)) (m : T A) :
    Red (put c g (sub s m)) (sub t (put c f m)) := by
  induction m generalizing B with
  | var x =>
    by_cases a : x = f
    · subst x
      rw [sub,hs,putF,putF,closedSub]; exact .refl
    · rw [putVar c a,sub,sub]; exact h x a
  | app _ _ l r => exact .app (l hs h) (r hs h)
  | lam b ih =>
    rw [sub,lamPut,lamPut,sub]
    apply Red.lam
    refine ih (by rw [up,hs]; rfl) ?_
    intro x ne
    cases x with
    | none => rw [up,putVar c (by simp)]; exact .refl
    | some y =>
      have e : put c (some g) (ren some (s y)) = ren some (put c g (s y)) := by
        rw [put,put,subRen,renSub]
        congr 1; funext u
        by_cases p : u = g <;> simp [set,p,closedRen,ren]
      rw [up,up,e]
      exact (h y (fun g => ne (congrArg some g))).map (fun z => z.rename some)

end FrontierResearch.FixedTraces.Put
