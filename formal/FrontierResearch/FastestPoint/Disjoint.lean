import FrontierResearch.FastestPoint.Development

/-! Disjoint selections stay disjoint after developing every redex.
    The two cuts in the induction may carry different substitutions. -/
namespace FrontierResearch.FastestPoint.Disjoint
open T BohmView BohmSeed Bohm Directed.Budget VisibleRecursion VisibleRecursion.Time Development
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B C D : Type} {m n l r t u : T A}

def top : {A : Type} → T A → Prop
  | _, lam _ => True
  | _, _ => False

theorem topRen (f : A → B) (m : T A) : top (ren f m) ↔ top m := by
  cases m <;> rfl

structure Side (g : T D) (a : T B) (b : T C) (c : B → T D) (d : C → T D) : Prop where
  paths : Fork g (sub c (dev a)) (sub d (dev b))
  apart : top a → top b → False
  left : top a → top g
  right : top b → top g

def Good (g : A → T D) (a : A → T B) (b : A → T C) (c : B → T D) (d : C → T D) :=
  ∀ x, Side (g x) (a x) (b x) c d

variable {g : A → T D} {a : A → T B} {b : A → T C} {c : B → T D} {d : C → T D}

theorem exchange (w : Good g a b c d) : Good g b a d c :=
  fun x => ⟨swap (w x).paths, fun p q => (w x).apart q p, (w x).right,(w x).left⟩

theorem liftDev (c : A → T B) (m : T A) :
    sub (up c) (dev (ren some m)) = ren some (sub c (dev m)) := by
  rw [devRen,subRen,renSub]
  rfl

theorem weaken (w : Good g a b c d) : Good (up g) (up a) (up b) (up c) (up d) := by
  intro x
  cases x with
  | none => exact ⟨.sym _,fun h => False.elim h,fun h => False.elim h,fun h => False.elim h⟩
  | some x =>
    constructor
    · rw [up,up,up,liftDev,liftDev]; exact forkRen (w x).paths some
    · simp only [up,topRen]; exact (w x).apart
    · simp only [up,topRen]; exact (w x).left
    · simp only [up,topRen]; exact (w x).right

theorem exposed (p : Par m n) (e : ∀ x, top (a x) → top (g x)) :
    top (sub a n) → top (sub g (dev m)) := by
  have h := finish p
  generalize dev m = r at h ⊢
  cases h with
  | var x => exact e x
  | lam => exact fun _ => True.intro
  | app | root => exact fun z => False.elim z

theorem single (p : Fork m l r) (w : Good g a b c d) (e : ¬ top m) :
    top (sub a l) → top (sub b r) → False := by
  cases p with
  | sym x => exact (w x).apart
  | abs => exact (e True.intro).elim
  | ap | right => exact fun z => False.elim z
  | left => exact fun _ z => z

def put (s : A → T B) (v : T B) : Option A → T B
  | none => v
  | some x => s x

theorem atPlug (g : A → T B) (w : T A) (z : T (Option A)) :
    sub g (sub (plug w) z) = sub (put g (sub g w)) z := by
  rw [subSub]; congr 1
  funext x; cases x <;> rfl

theorem atUp (g : A → T B) (w : T B) (z : T (Option A)) :
    sub (plug w) (sub (up g) z) = sub (put g w) z := by
  rw [subSub]; congr 1
  funext x
  cases x with
  | none => rfl
  | some x => exact cancel _ _

theorem insert (w : Good g a b c d) (p : Fork m l r)
    (e : Fork (sub g (dev m)) (sub c (dev (sub a l))) (sub d (dev (sub b r)))) :
    Good (put g (sub g (dev m))) (put a (sub a l)) (up b) c
      (put d (sub d (dev (sub b r)))) := by
  intro x
  cases x with
  | none => exact ⟨e,fun _ t => t,exposed (first p) (fun x => (w x).left),fun t => False.elim t⟩
  | some x =>
    constructor
    · rw [put,put,up,devRen,subRen]
      exact (w x).paths
    · simp only [put,up,topRen]; exact (w x).apart
    · exact (w x).left
    · simp only [put,up,topRen]; exact (w x).right

theorem takeOne {o : T (Option D)} {x y z s t : T D}
    (le : top s) (f : Fork s (lam o) x) (h : Fork t y z) :
    Fork (s ·ₗ t) (sub (plug y) o) (x ·ₗ z) := by
  cases s with
  | var | app => exact False.elim le
  | lam => cases f; exact .left (by assumption) h

theorem follow (x : T B) (y : T C)
    (u : T B) (v : T C) (s t : T D)
    (f : Fork s (sub c (dev x)) (sub d (dev y)))
    (h : Fork t (sub c (dev u)) (sub d (dev v)))
    (one : top x → top y → False)
    (le : top x → top s) (ri : top y → top s) :
    Fork (s ·ₗ t) (sub c (dev (x ·ₗ u))) (sub d (dev (y ·ₗ v))) := by
  cases x <;> cases y
  all_goals first | exact .ap f h | exact (one True.intro True.intro).elim | skip
  all_goals
    simp only [dev,sub,contractSub] at f ⊢
    first
      | exact takeOne (le True.intro) f h
      | exact swap (takeOne (ri True.intro) (swap f) (swap h))

theorem branch (w : Good g a b c d) (p : Fork m l r) (e : ¬ top m) {x y z : T A}
    (f : Fork (sub g (dev m)) (sub c (dev (sub a l))) (sub d (dev (sub b r))))
    (h : Fork (sub g (dev x)) (sub c (dev (sub a y))) (sub d (dev (sub b z)))) :
    Fork (sub g (dev (m ·ₗ x))) (sub c (dev (sub a (l ·ₗ y))))
      (sub d (dev (sub b (r ·ₗ z)))) := by
  have j : dev (m ·ₗ x) = dev m ·ₗ dev x := by
    cases m with
    | var | app => rfl
    | lam => exact (e True.intro).elim
  rw [j,sub,sub,sub]
  exact follow _ _ _ _ _ _ f h (single p w e)
    (exposed (first p) (fun u => (w u).left))
    (exposed (first (swap p)) (fun u => (w u).right))

theorem advance (p : Fork m l r) (w : Good g a b c d) :
    Fork (sub g (dev m)) (sub c (dev (sub a l))) (sub d (dev (sub b r))) := by
  induction p generalizing B C D with
  | sym x => exact (w x).paths
  | abs _ ih => exact .abs (ih (weaken w))
  | @ap A m l r x y z p q ih jh =>
    cases m with
    | var | app => exact branch w p (fun h => h) (ih w) (jh w)
    | lam o =>
      cases p with
      | abs p =>
        have h := ih w
        simp only [sub,dev] at h
        have f : ∀ {s t u : T (Option D)}, Fork (lam s) (lam t) (lam u) → Fork s t u :=
          by intro s t u h; cases h; assumption
        simp only [dev,sub,contractSub]
        exact contract (f h) (jh w)
  | left p q ih jh =>
    simp only [dev,sub,atPlug]
    exact ih (insert w q (jh w))
  | right p q ih jh =>
    simp only [dev,sub,atPlug]
    have h := insert (exchange w) (swap q) (swap (jh w))
    exact ih (exchange h)

/-- No address is selected on both sides, even at a newly created redex. -/
theorem preserve (p : Fork m l r) : Fork (dev m) (dev l) (dev r) := by
  have w : Good (@var A) var var var var :=
    fun _ => ⟨.sym _,fun t => False.elim t,fun t => t,fun t => t⟩
  simpa only [subId] using advance p w


end FrontierResearch.FastestPoint.Disjoint
