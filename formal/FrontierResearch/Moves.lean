import FrontierResearch.Data

/-! Capture-avoiding substitution directly on finite data.
    Both shifting and replacement use the same traversal. -/
namespace FrontierResearch.Moves
open Data D T
variable {A B : Type}

/-- At each variable use its current environment. Only a binder
    changes the environment passed to the right child. -/
def walk (lookup : D → D → D) (enter : D → D) : D → D → D
  | z, _ => z
  | p a b, s =>
    pick b (lookup a s)
      (p (walk lookup enter a s) (walk lookup enter b (pick a (enter s) s)))

theorem walkBuild {lookup : D → D → D} {enter : D → D}
    (v : Build (pack2 lookup)) (h : Build enter) : Build (pack2 (walk lookup enter)) := by
  apply Build.tree _ r (fun t => pick (l (l t)) (enter (r t)) (r t))
    (fun t => pick (r (l (l t))) (lookup (l (l (l t))) (r (l t))) (r t))
  · exact .fixed _
  · exact .right .input
  · exact .casesD (.left (.left .input)) (h.after (.right .input)) (.right .input)
  · exact .casesD (.right (.left (.left .input)))
      (v.two (.left (.left (.left .input))) (.right (.left .input))) (.right .input)
  · intro _ _ _
    rfl

theorem walkLam (lookup : D → D → D) (enter : D → D) (e : A → D) (s : D)
    (m : T (Option A)) : walk lookup enter (enc e (lam m)) s =
      p z (walk lookup enter (enc (liftD e) m) (enter s)) := by
  rw [enc,walk,pickEnc]
  rfl

theorem walkApp (lookup : D → D → D) (enter : D → D) (e : A → D) (s : D)
    (m n : T A) : walk lookup enter (enc e (app m n)) s =
      p (walk lookup enter (enc e m) s) (walk lookup enter (enc e n) s) := by
  rw [enc,walk,pickEnc,pickEnc]

/-- Increase the free indices while respecting k nested binders. -/
def bump : D → D → D
  | z, i => ns i
  | p _ k, i => pick i z (ns (bump k (r i)))

theorem bumpBuild : Build (pack2 bump) := by
  apply Build.tree _ (fun _ => z) (fun s => r (r s))
    (fun t => pick (r (l t)) z (ns (r (r t))))
  · exact .pair (.fixed z) .input
  · exact .fixed _
  · exact .right (.right .input)
  · exact .casesD (.right (.left .input)) (.fixed z)
      (.pair (.fixed z) (.right (.right .input)))
  · intro _ _ _
    rfl

def shift := walk (fun i k => p (bump k i) z) ns

theorem shiftBuild : Build (pack2 shift) :=
  walkBuild (.pair (bumpBuild.two (.right .input) (.left .input)) (.fixed z))
    (.pair (.fixed z) .input)

theorem shiftOk (e f : A → D) (k : D) (h : ∀ i, bump k (e i) = f i) (m : T A) :
    shift (enc e m) k = enc f m := by
  induction m generalizing k with
  | var i => exact congrArg (fun d => p d z) (h i)
  | app m n u v =>
    unfold shift
    rw [walkApp,enc]
    exact congrArg (fun d => p d _) (u e f k h) |>.trans (congrArg (p _) (v e f k h))
  | lam m u =>
    unfold shift
    rw [walkLam,enc]
    refine congrArg (p z) (u _ _ (ns k) ?_)
    intro x
    cases x with
    | none => rfl
    | some i => exact congrArg ns (h i)

theorem encRen (e : A → D) (f : B → D) (ρ : A → B) (h : ∀ i, f (ρ i) = e i)
    (m : T A) : enc f (ren ρ m) = enc e m := by
  induction m generalizing B with
  | var i => rw [ren,enc,enc,h]
  | app m n u v => rw [ren,enc,enc,u e f ρ h,v e f ρ h]
  | lam m u =>
    rw [ren,enc,enc]
    refine congrArg (p z) (u _ _ _ ?_)
    intro x
    cases x with
    | none => rfl
    | some i => exact congrArg ns (h i)

/-- State s stores a depth l s and the original argument r s.
    Crossing one binder preserves the new variable. A previous
    replacement moves under that binder by shifting once. -/
def enter (s : D) := p (ns (l s)) (r s)

def variableAt : D → D → D
  | z, s => pick (l s) (r s) (p z z)
  | p _ i, s => pick (l s) (p i z) (shift (variableAt i (p (r (l s)) (r s))) z)

theorem variableBuild : Build (pack2 variableAt) := by
  apply Build.tree _ (fun _ => z) (fun t => p (r (l (r t))) (r (r t)))
    (fun t => pick (l (r (l t))) (p (r (l (l t))) z) (shift (r (r t)) z))
  · exact .casesD (.left .input) (.right .input) (.fixed _)
  · exact .fixed _
  · exact .pair (.right (.left (.right .input))) (.right (.right .input))
  · exact .casesD (.left (.right (.left .input)))
      (.pair (.right (.left (.left .input))) (.fixed _))
      (shiftBuild.two (.right (.right .input)) (.fixed _))
  · intro _ _ _
    rfl

theorem underBinder (e : A → D) (f : B → D) (s : D) (σ : A → T B)
    (h : ∀ x, variableAt (e x) s = enc f (σ x)) (x : Option A) :
    variableAt (liftD e x) (enter s) = enc (liftD f) (up σ x) := by
  cases x with
  | none => rfl
  | some i =>
    have restore : variableAt (e i) (p (l s) (r s)) = variableAt (e i) s := by
      cases e i <;> cases s <;> rfl
    change shift (variableAt (e i) (p (l s) (r s))) z = enc (liftD f) (ren some (σ i))
    rw [restore,h]
    exact (shiftOk f (fun i => ns (f i)) z (fun _ => rfl) _).trans
      (encRen (fun i => ns (f i)) (liftD f) some (fun _ => rfl) (σ i)).symm

theorem walkSub (e : A → D) (f : B → D) (s : D) (σ : A → T B)
    (h : ∀ x, variableAt (e x) s = enc f (σ x)) (m : T A) :
    walk variableAt enter (enc e m) s = enc f (sub σ m) := by
  induction m generalizing B s with
  | var i => exact h i
  | lam m u =>
    rw [walkLam,sub,enc,u _ _ _ _ (underBinder e f s σ h)]
  | app m n u v =>
    rw [walkApp,sub,enc,u _ _ _ _ h,v _ _ _ _ h]

def subst0 (body arg : D) := walk variableAt enter body (p z arg)

theorem substBuild : Build (pack2 subst0) :=
  (walkBuild variableBuild (enter := enter)
    (.pair (.pair (.fixed _) (.left .input)) (.right .input))).two
      (.left .input) (.pair (.fixed _) (.right .input))

theorem substOk (e : A → D) (m : T (Option A)) (n : T A) :
    subst0 (enc (liftD e) m) (enc e n) = enc e (sub (plug n) m) :=
  walkSub _ _ _ _ (fun x => by cases x <;> rfl) _

/-- (λx. λy. x) z keeps z free as it crosses y.
    Confusing the indices would instead encode λy. y. -/
theorem captureTest :
    let e := fun _ : Unit => z
    let b : T (Option Unit) := lam (var (some none))
    let n := var ()
    subst0 (enc (liftD e) b) (enc e n) = enc e (lam (var (some ()))) ∧
    subst0 (enc (liftD e) b) (enc e n) ≠ enc e (lam (var none)) :=
  ⟨rfl,by decide⟩

end FrontierResearch.Moves
