import FrontierResearch.CongruenceFeedback.Guard
import FrontierResearch.ReverseEdge.Trees

/-! A varying parameter passes unchanged down the proof tree. Leaves can use fresh observers. -/
namespace FrontierResearch.CongruenceFeedback.Variable
open T Data D Histories RawChange.Ground RepresentedActions _root_.FrontierResearch.CongruenceFeedback.Guard ReverseEdge
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (combine)
open Listings (Sound Produces)

def leaf (d i : D) :=
  let h := syntaxOf (Interpret.term i)
  p (p (l d) (p h (l (r d)))) (p (l d) (p h (r (r d))))

def run (t d : D) := Trees.run (leaf (l d)) t (r d)

theorem build : Build (pack2 run) := by
  let op := fun t => combine (l (r (r (l t)))) (l (r t)) (r (r t))
  apply Build.tree _ (fun t => p (l (r t)) (l (r (r (r t)))))
    (fun t => p (l (r t)) (r (r (r (r t))))) op
  · have h := Interpret.codeBuild.after (.right (.right .input))
    have j : Build (fun t => l (l t)) := .left (.left .input)
    have a : Build (fun t => r (l t)) := .right (.left .input)
    exact .casesD (.left (.right .input))
      (.pair (.pair j (.pair h a.left)) (.pair j (.pair h a.right))) (.pair h h)
  · exact .pair (.left (.right .input)) (.left (.right (.right (.right .input))))
  · exact .pair (.left (.right .input)) (.right (.right (.right (.right .input))))
  · have k : Build (fun t => l (r (r (l t)))) := .left (.right (.right (.left .input)))
    have u : Build (fun t => l (r t)) := .left (.right .input)
    have v : Build (fun t => r (r t)) := .right (.right .input)
    exact .casesD k (.pair u.right u.left)
      (.casesD k.left (.pair (.pair u.left v.left) (.pair u.right v.right))
        (.casesD (comparison.build.after (.pair (.pair u.right v.left) k.right))
          (.pair u.left v.right) u))
  · intro _ _ _
    rfl

def spec (J x y : Closed) := p (syntaxOf J) (syntaxOf (x ·ₗ y))

theorem good (J x y : Closed) : Sound (Calls J x y) (leaf (spec J x y)) :=
  fun i => ⟨_,_,rfl,call J (Interpret.term i) x y⟩

theorem covers (h : Calls F X Y x y) : Produces (leaf (spec F X Y)) x y := by
  obtain ⟨H,rfl,rfl⟩ := h
  obtain ⟨d,e⟩ := Interpret.covers H
  exact ⟨d,_,_,rfl,.app .refl (.app e .refl),.app .refl (.app e .refl)⟩

def verify (d t : D) :=
  Certificate.ends (run (l t) (p d (l (r t)))) (r d) (r (r t))

theorem test : Build (pack2 verify) :=
  Certificate.build (build.two (.left (.right .input))
    (.pair (.left .input) (.left (.right (.right .input)))))
    (.right (.left .input)) (.right (.right (.right .input)))

theorem accepts (J x y : Closed) :
    Layer J x y x y ↔ ∃ t, verify (spec J x y) t = z := by
  constructor
  · intro h
    obtain ⟨i,j,a,b,e,w⟩ := Trees.complete covers h
    obtain ⟨s,t⟩ := Certificate.iffEnds.mpr w
    refine ⟨p i (p j s),?_⟩
    change Certificate.ends (Trees.run (leaf (spec J x y)) i j) (syntaxOf (x ·ₗ y)) s = z
    rw [e]; exact t
  · rintro ⟨t,k⟩
    obtain ⟨a,b,w,e⟩ := Trees.sound (good J x y) (l t) (l (r t))
    change Certificate.ends (Trees.run (leaf (spec J x y)) (l t) (l (r t)))
      (syntaxOf (x ·ₗ y)) (r (r t)) = z at k
    rw [w] at k
    have u := Certificate.iffEnds.mp ⟨_,k⟩
    exact along (generated _) e u.1 u.2

end FrontierResearch.CongruenceFeedback.Variable
