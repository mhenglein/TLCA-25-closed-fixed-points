import FrontierResearch.ReverseEdge.Trees

/-! Positive tests for the whole congruence on arbitrary pairs of closed inputs. -/
namespace FrontierResearch.ReverseEdge.Search
open T Factor Data D Histories FiniteSections RawChange.Ground Listings RepresentedActions
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
variable {g : Rel}

theorem searchable (k : Theory g) (h : Lists g) : TestPair.Find g := by
  obtain ⟨f,b,s,c⟩ := h
  let left := fun x d => comparison.verify (p (p (l (f (l d))) (l x)) (l (r d)))
  let right := fun x d => comparison.verify (p (p (r (f (l d))) (r x)) (r (r d)))
  let test := fun x d => pick (left x d) (right x d) (p z z)
  have t := b.after (.left (.right .input))
  have u : Build (pack2 left) := comparison.build.after
    (.pair (.pair t.left (.left (.left .input))) (.left (.right (.right .input))))
  have v : Build (pack2 right) := comparison.build.after
    (.pair (.pair t.right (.right (.left .input))) (.right (.right (.right .input))))
  refine ⟨test,.casesD u v (.fixed _),?_⟩
  intro x y
  constructor
  · intro e
    obtain ⟨d,a,b,w,m,n⟩ := c e
    obtain ⟨i,r₁⟩ := (comparison.correct _ _).mp m
    obtain ⟨j,r₂⟩ := (comparison.correct _ _).mp n
    refine ⟨p d (p i j),?_⟩
    simp only [test,left,right,l,r,w]
    change pick (comparison.verify (p (p (syntaxOf a) (syntaxOf x)) i))
      (comparison.verify (p (p (syntaxOf b) (syntaxOf y)) j)) _ = _
    rw [r₁,r₂]; rfl
  · rintro ⟨d,e⟩
    obtain ⟨a,b,w,m⟩ := s (l d)
    simp only [test,left,right,w] at e
    change pick (comparison.verify (p (p (syntaxOf a) (syntaxOf x)) (l (r d))))
      (comparison.verify (p (p (syntaxOf b) (syntaxOf y)) (r (r d)))) _ = _ at e
    cases t : comparison.verify (p (p (syntaxOf a) (syntaxOf x)) (l (r d))) with
    | z =>
      rw [t] at e
      exact along k (least k id m) ((comparison.correct a x).mpr ⟨_,t⟩)
        ((comparison.correct b y).mpr ⟨_,e⟩)
    | p _ _ => rw [t] at e; cases e

theorem gamma (ts : List Closed) : TestPair.Find (Gamma ts) :=
  searchable (Links.theory ts) (Trees.closure (edges ts))

theorem classOf (ts : List Closed) (H Y : Closed) :
    Histories.Search (fun x => Gamma ts (H ·ₗ x) Y) := by
  obtain ⟨f,h,u⟩ := gamma ts
  exact ⟨fun x d => f (p (p (syntaxOf H) x) (syntaxOf Y)) d,
    h.two (.pair (.pair (.fixed _) (.left .input)) (.fixed _)) (.right .input),
    fun x => u _ _⟩

end FrontierResearch.ReverseEdge.Search
