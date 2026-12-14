import FrontierResearch.CongruenceFeedback.Diagonal
import FrontierResearch.ReverseEdge.Descent

/-! Recognize entailment of one variable equation from another by a finite tree and two endpoint proofs. -/
namespace FrontierResearch.CongruenceFeedback.Certificate
open T Data D Histories RawChange.Ground RepresentedActions TestPair
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Equations (Extend)
variable {f g h k : Expr} {a b c d : Closed}

def ends (u v t : D) :=
  pick (comparison.verify (p (p (l u) (l v)) (l t)))
    (comparison.verify (p (p (r u) (r v)) (r t))) (p z z)

theorem build {x y s} (a : Build x) (b : Build y) (t : Build s) :
    Build (fun d => ends (x d) (y d) (s d)) :=
  .casesD (comparison.build.after (.pair (.pair a.left b.left) t.left))
    (comparison.build.after (.pair (.pair a.right b.right) t.right)) (.fixed _)

theorem iffEnds : (∃ t, ends (syntaxOf (a ·ₗ b)) (syntaxOf (c ·ₗ d)) t = z) ↔
    Beta a c ∧ Beta b d := by
  constructor
  · rintro ⟨t,v⟩
    change pick (comparison.verify (p (p (syntaxOf a) (syntaxOf c)) (l t)))
      (comparison.verify (p (p (syntaxOf b) (syntaxOf d)) (r t))) (p z z) = z at v
    cases u : comparison.verify (p (p (syntaxOf a) (syntaxOf c)) (l t)) with
    | z =>
      rw [u] at v
      exact ⟨(comparison.correct _ _).mpr ⟨_,u⟩,(comparison.correct _ _).mpr ⟨_,v⟩⟩
    | p _ _ => rw [u] at v; cases v
  · rintro ⟨e,m⟩
    obtain ⟨i,w⟩ := (comparison.correct _ _).mp e
    obtain ⟨j,v⟩ := (comparison.correct _ _).mp m
    refine ⟨p i j,?_⟩
    change pick (comparison.verify (p (p (syntaxOf a) (syntaxOf c)) i))
      (comparison.verify (p (p (syntaxOf b) (syntaxOf d)) j)) (p z z) = z
    rw [w,v]; rfl

def search (x y s : D) :=
  ends (Equations.run (l s) (p x (l (r s)))) y (r (r s))

theorem check : Extend a b c d ↔ ∃ s, search (syntaxOf (a ·ₗ b)) (syntaxOf (c ·ₗ d)) s = z := by
  constructor
  · intro e
    obtain ⟨i,j,u,v,w,t⟩ := Equations.complete e
    obtain ⟨s,h⟩ := iffEnds.mpr t
    refine ⟨p i (p j s),?_⟩
    change ends (Equations.run i (p (syntaxOf (a ·ₗ b)) j)) _ s = z
    rw [w]; exact h
  · rintro ⟨s,t⟩
    obtain ⟨u,v,w,k⟩ := Equations.sound a b (l s) (l (r s))
    unfold search at t
    rw [w] at t
    have q := iffEnds.mp ⟨_,t⟩
    exact along (generated _) k q.1 q.2

theorem find (p : Code f) (q : Code g) (u : Code h) (v : Code k) :
    Find fun x y => Extend (f x y) (g x y) (h x y) (k x y) := by
  obtain ⟨lft,m,i⟩ := app p q
  obtain ⟨rgt,n,j⟩ := app u v
  let checkAt := fun x s => search (lft x) (rgt x) s
  refine ⟨checkAt,build (Equations.runBuild.two (.left (.right .input))
    (.pair (m.after (.left .input)) (.left (.right (.right .input)))))
    (n.after (.left .input)) (.right (.right (.right .input))),?_⟩
  intro x y
  simp only [checkAt,i,j]
  exact check

theorem move (e : Extend a b c d) (a₁ : Beta a X) (b₁ : Beta b Y) (c₁ : Beta c U)
    (d₁ : Beta d V) : Extend X Y U V := by
  have t : Extend X Y X Y := .add ⟨rfl,rfl⟩
  have p := along (generated _) t a₁.symm b₁.symm
  exact along (generated _) (ReverseEdge.Descent.propagate p (generated _) e) c₁ d₁

end FrontierResearch.CongruenceFeedback.Certificate
