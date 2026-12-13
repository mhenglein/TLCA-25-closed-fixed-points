import FrontierResearch.Flexible
import FrontierResearch.RawChange.Single

/-! A single equation may be used many times, backwards and under arbitrary
    closed contexts. The intermediate terms need not be fixed. -/
namespace FrontierResearch.Equations
open T Data D Histories DeedBox.Missed RawChange.Ground
open RawChange.Single (Equation)
local infixl:70 " ·ₗ " => T.app
variable {x y a b c d F : Closed}

/-- Equality in the least closed applicative congruence adding x = y. -/
abbrev Extend (x y : Closed) := Gen (Equation x y)

theorem collapse (e : Beta x y) (p : Extend x y a b) : Beta a b := by
  refine least betaTheory ?_ p
  rintro _ _ ⟨rfl,rfl⟩
  exact e

/-- Evaluate a leaf. The first field of q holds the proposed equation,
    the second is a schedule supplying witnesses for the tree. -/
def leaf (q : D) :=
  let v := syntaxOf (Interpret.term (l (r q)))
  pick (r q) (l q) (p v v)

/-- A branch reverses, applies, or chains its two computed pairs.
    An invalid middle comparison keeps an already justified pair. -/
def combine (tag u v : D) :=
  pick tag (p (r u) (l u))
    (pick (l tag) (p (p (l u) (l v)) (p (r u) (r v)))
      (pick (comparison.verify (p (p (r u) (l v)) (r tag))) (p (l u) (r v)) u))

def run : D → D → D
  | z, q => leaf q
  | p s t, q => combine (l (r q)) (run s (p (l q) (l (r (r q)))))
      (run t (p (l q) (r (r (r q)))))

theorem runBuild : Build (pack2 run) := by
  let g := fun t => combine (l (r (r (l t)))) (l (r t)) (r (r t))
  apply Build.tree _ (fun t => p (l (r t)) (l (r (r (r t)))))
    (fun t => p (l (r t)) (r (r (r (r t))))) g
  · have b := Interpret.codeBuild.after (.left (.right .input))
    exact .casesD (.right .input) (.left .input) (.pair b b)
  · exact .pair (.left (.right .input)) (.left (.right (.right (.right .input))))
  · exact .pair (.left (.right .input)) (.right (.right (.right (.right .input))))
  · have k : Build (fun t => l (r (r (l t)))) := .left (.right (.right (.left .input)))
    have u : Build (fun t => l (r t)) := .left (.right .input)
    have v : Build (fun t => r (r t)) := .right (.right .input)
    exact .casesD k (.pair u.right u.left)
      (.casesD k.left (.pair (.pair u.left v.left) (.pair u.right v.right))
        (.casesD (comparison.build.after (.pair (.pair u.right v.left) k.right))
          (.pair u.left v.right) u))
  · intro _ _ _; rfl

theorem sound (x y : Closed) (t s : D) :
    ∃ a b, run t (p (syntaxOf (x ·ₗ y)) s) = syntaxOf (a ·ₗ b) ∧ Extend x y a b := by
  induction t generalizing s with
  | z =>
    cases s with
    | z => exact ⟨x,y,rfl,.add ⟨rfl,rfl⟩⟩
    | p i _ => exact ⟨Interpret.term i,Interpret.term i,rfl,.base .refl⟩
  | p i j f h =>
    obtain ⟨a,b,u,e⟩ := f (l (r s))
    obtain ⟨c,d,v,m⟩ := h (r (r s))
    change ∃ w t, combine (l s) (run i (p (syntaxOf (x ·ₗ y)) (l (r s))))
      (run j (p (syntaxOf (x ·ₗ y)) (r (r s)))) = syntaxOf (w ·ₗ t) ∧ Extend x y w t
    rw [u,v]
    cases l s with
    | z => exact ⟨b,a,rfl,.flip e⟩
    | p k script =>
      cases k with
      | z => exact ⟨a ·ₗ c,b ·ₗ d,rfl,.apply e m⟩
      | p _ _ =>
        change ∃ w t, pick (comparison.verify (p (syntaxOf (b ·ₗ c)) script))
          (syntaxOf (a ·ₗ d)) (syntaxOf (a ·ₗ b)) = syntaxOf (w ·ₗ t) ∧ Extend x y w t
        cases r : comparison.verify (p (syntaxOf (b ·ₗ c)) script) with
        | z =>
          have q := (comparison.correct b c).mpr ⟨_,r⟩
          exact ⟨a,d,rfl,.chain (.chain e (.base q)) m⟩
        | p _ _ => exact ⟨a,b,rfl,e⟩

/-- Completeness is up to conversion at each endpoint. The terms on the
    two sides of a concatenation therefore need not be literally equal. -/
def Seen (x y a b : Closed) :=
  ∃ t s u v, run t (p (syntaxOf (x ·ₗ y)) s) = syntaxOf (u ·ₗ v) ∧ Beta u a ∧ Beta v b

theorem complete (e : Extend x y a b) : Seen x y a b := by
  induction e with
  | base eq =>
    obtain ⟨i,h⟩ := Interpret.covers _
    exact ⟨z,p i z,_,_,rfl,h,h.trans eq⟩
  | add h =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨z,z,_,_,rfl,.refl,.refl⟩
  | flip _ ih =>
    obtain ⟨i,s,a,b,e,u,v⟩ := ih
    refine ⟨p i z,p z (p s z),b,a,?_,v,u⟩
    simp only [run,l,r,e]; rfl
  | chain _ _ ih jh =>
    obtain ⟨i,s,a,b,e,u,v⟩ := ih
    obtain ⟨j,t,c,d,f,g,h⟩ := jh
    obtain ⟨script,m⟩ := (comparison.correct b c).mp (v.trans g.symm)
    refine ⟨p i j,p (p (p z z) script) (p s t),a,d,?_,u,h⟩
    simp only [run,l,r,e,f]
    change pick (comparison.verify (p (p (syntaxOf b) (syntaxOf c)) script)) _ _ = _
    rw [m]; rfl
  | apply _ _ ih jh =>
    obtain ⟨i,s,a,b,e,u,v⟩ := ih
    obtain ⟨j,t,c,d,f,g,h⟩ := jh
    refine ⟨p i j,p (p z z) (p s t),a ·ₗ c,b ·ₗ d,?_,.app u g,.app v h⟩
    simp only [run,l,r,e,f]; rfl

end FrontierResearch.Equations
