import FrontierResearch.ReverseEdge.Links

/-! Positive periods with a variable operator and arbitrary endpoints. -/
namespace FrontierResearch.ReverseEdge.Powers
open T Factor Data D Histories FiniteSections RawChange.Ground
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it Periodic)
variable {f g : D → Closed}

theorem variablePower : Build (pack2 fun n d => power (l d) n (r d)) := by
  apply Build.tree _ r r (fun t => p (l (r (l t))) (r (r t)))
  · exact .right .input
  · exact .right .input
  · exact .right .input
  · exact .pair (.left (.right (.left .input))) (.right (.right .input))
  · intro _ _ _
    rfl

abbrev Coded (f : D → Closed) := Build (fun d => syntaxOf (f d))
abbrev Check (P : D → Prop) := Batch.Finds (fun d _ => P d)

theorem eq (a : Coded f) (b : Coded g) : Check fun d => Beta (f d) (g d) :=
  ⟨fun x t => comparison.verify (p (p (syntaxOf (f (l x))) (syntaxOf (g (l x)))) t),
    comparison.build.after (.pair
      (.pair (a.after (.left (.left .input))) (b.after (.left (.left .input)))) (.right .input)),
    fun d _ => comparison.correct (f d) (g d)⟩

theorem period (a : Coded f) (b : Coded g) : Check fun d => Periodic (f d) (g d) := by
  let check := fun x t => comparison.verify
    (p (p (p (syntaxOf (f (l x))) (power (syntaxOf (f (l x))) (l t) (syntaxOf (g (l x)))))
      (syntaxOf (g (l x)))) (r t))
  have u := a.after (.left (.left .input))
  have v := b.after (.left (.left .input))
  refine ⟨check,comparison.build.after
    (.pair (.pair (.pair u (variablePower.two (.left (.right .input)) (.pair u v))) v)
      (.right (.right .input))),?_⟩
  intro d y
  constructor
  · rintro ⟨k,e⟩
    obtain ⟨t,w⟩ := (comparison.correct _ _).mp e
    refine ⟨p (unary k) t,?_⟩
    simp only [check,l,r,powerCode,depthUnary]
    exact w
  · rintro ⟨t,w⟩
    simp only [check,l,powerCode] at w
    exact ⟨depth (l t),(comparison.correct _ _).mpr ⟨r t,w⟩⟩

end FrontierResearch.ReverseEdge.Powers
