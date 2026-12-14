import FrontierResearch.ReverseEdge.Listings

/-! Proof trees for an enumerable set of equations. The branch operation is the one from Equations. -/
namespace FrontierResearch.ReverseEdge.Trees
open T Factor Data D Histories FiniteSections RawChange.Ground Listings
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (combine)
variable {g : Rel} {f : D → D}

def leaf (f : D → D) (s : D) :=
  let v := syntaxOf (Interpret.term (r s))
  pick (l s) (f (r s)) (p v v)

def run (f : D → D) : D → D → D
  | z, s => leaf f s
  | p i j, s => combine (l s) (run f i (l (r s))) (run f j (r (r s)))

theorem coded (a : Build f) : Build (pack2 (run f)) := by
  let op := fun t => combine (l (r (l t))) (l (r t)) (r (r t))
  apply Build.tree _ (fun t => l (r (r t))) (fun t => r (r (r t))) op
  · have b := Interpret.codeBuild.after (.right .input)
    exact .casesD (.left .input) (a.after (.right .input)) (.pair b b)
  · exact .left (.right (.right .input))
  · exact .right (.right (.right .input))
  · have k : Build (fun t => l (r (l t))) := .left (.right (.left .input))
    have u : Build (fun t => l (r t)) := .left (.right .input)
    have v : Build (fun t => r (r t)) := .right (.right .input)
    exact .casesD k (.pair u.right u.left)
      (.casesD k.left (.pair (.pair u.left v.left) (.pair u.right v.right))
        (.casesD (comparison.build.after (.pair (.pair u.right v.left) k.right))
          (.pair u.left v.right) u))
  · intro _ _ _
    rfl

theorem sound (h : Sound g f) (t s : D) :
    ∃ a b, run f t s = syntaxOf (a ·ₗ b) ∧ Gen g a b := by
  induction t generalizing s with
  | z =>
    simp only [run,leaf]
    cases l s with
    | z => exact h (r s)
    | p _ _ => exact ⟨Interpret.term (r s),Interpret.term (r s),rfl,.base .refl⟩
  | p i j k w =>
    obtain ⟨a,b,u,e⟩ := k (l (r s))
    obtain ⟨c,d,v,m⟩ := w (r (r s))
    rw [run,u,v]
    cases l s with
    | z => exact ⟨b,a,rfl,.flip e⟩
    | p k script =>
      cases k with
      | z => exact ⟨a ·ₗ c,b ·ₗ d,rfl,.apply e m⟩
      | p _ _ =>
        change ∃ w t, pick (comparison.verify (p (syntaxOf (b ·ₗ c)) script))
          (syntaxOf (a ·ₗ d)) (syntaxOf (a ·ₗ b)) = syntaxOf (w ·ₗ t) ∧ Gen g w t
        cases r : comparison.verify (p (syntaxOf (b ·ₗ c)) script) with
        | z =>
          have q := (comparison.correct b c).mpr ⟨_,r⟩
          exact ⟨a,d,rfl,.chain (.chain e (.base q)) m⟩
        | p _ _ => exact ⟨a,b,rfl,e⟩

def Seen (f : D → D) (a b : Closed) :=
  ∃ t s u v, run f t s = syntaxOf (u ·ₗ v) ∧ Beta u a ∧ Beta v b

theorem complete (k : ∀ {x y}, g x y → Produces f x y) (e : Gen g X Y) : Seen f X Y := by
  induction e with
  | base eq =>
    obtain ⟨i,h⟩ := Interpret.covers _
    exact ⟨z,p (p z z) i,_,_,rfl,h,h.trans eq⟩
  | add h =>
    obtain ⟨d,a,b,w,u⟩ := k h
    exact ⟨z,p z d,a,b,w,u⟩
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

theorem closure (h : Lists g) : Lists (Gen g) := by
  obtain ⟨f,b,s,k⟩ := h
  refine ⟨pack2 (run f),coded b,?_,?_⟩
  · intro d
    obtain ⟨a,b,u,e⟩ := sound s (l d) (r d)
    exact ⟨a,b,u,.add e⟩
  intro x y h
  obtain ⟨t,s,u,v,e,m⟩ := complete k h
  exact ⟨p t s,u,v,e,m⟩

end FrontierResearch.ReverseEdge.Trees
