import FrontierResearch.ReturnedArguments.Last
import FrontierResearch.DemandedSeeds.Collision

/-! A condition on all reducts of a tagged solution. The condition may vary
with the tag. Any finite collection must hold on one term under finite count. -/
namespace FrontierResearch.ReturnedArguments.Read
open T Factor Recurrence BohmSeed Generator DemandedSeeds.Collision
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {F X R : Closed} {a : Head.Body} {i j : Nat} {l : List Closed}
local infixl:70 " ·ₗ " => T.app

def state (a : Head.Body) (i : Nat) := Head.tagged a (witness i)

def output (a : Head.Body) (X : Closed) := sub (plug X) a

def Acts (F : Closed) (a : Head.Body) := ∀ X, Beta (F ·ₗ X) (output a X)

theorem fixed (h : Acts F a) (t : Closed) : Fixed F (Head.tagged a t) :=
  (h _).trans (Beta.root.symm.trans (Head.taggedFixed _ _))

theorem collision (h : Acts F a) (c : Covers F l) (i j : Nat) :
    Beta (state a i) (state a j) :=
  family (G := Head.loop a ·ₗ Head.loop a) c (fun _ => .refl) (fixed h) _ _

/-- Until the second contraction, an endpoint still has the last tag.
    There is no condition on the head of the body after that contraction. -/
theorem casesState (r : Red (state a i) R) :
    (∃ p, R = p ·ₗ witness i) ∨ Red (output a (state a i)) R := by
  let d := Head.loop a
  let b := sub Head.insert a
  let t := witness i
  have tag : Rigid t := rigidLam (rigidSpine _ _)
  have u : WeakHead.Head (state a i) (lam (sub (up (plug d)) b) ·ₗ t) := .left .root
  rcases Shorten.expose u r with pending | next
  · exact .inl (Shorten.lastArg _ tag pending)
  have v : WeakHead.Head (lam (sub (up (plug d)) b) ·ₗ t) (output a (state a i)) := by
    unfold output state Head.tagged
    rw [← Head.compose]
    exact .root
  rcases Shorten.expose v next with pending | done
  · exact .inl (Shorten.lastArg _ tag pending)
  · exact .inr done

def Follows (P : Closed → Prop) (a : Head.Body) (i : Nat) :=
  (∀ u, P (u ·ₗ witness i)) ∧
  ∀ R, Red (output a (state a i)) R →
    P R ∨ ∃ S, Red (state a i) S ∧ nodes S < nodes R ∧ (P S → P R)

theorem read {R : Closed} {P : Closed → Prop} (h : Follows P a i) (r : Red (state a i) R) : P R := by
  rcases casesState r with ⟨p,rfl⟩ | d
  · exact h.1 p
  rcases h.2 R d with ok | ⟨_,u,lt,f⟩
  · exact ok
  exact f (read h u)
termination_by nodes R

theorem joint (h : Acts F a) (c : Covers F l) (indices : List Nat) :
    ∃ R, Red (state a 0) R ∧ ∀ i ∈ indices, Red (state a i) R := by
  induction indices with
  | nil => exact ⟨_,.refl,by simp⟩
  | cons i tail ih =>
    obtain ⟨r,e,d⟩ := ih
    obtain ⟨u,s,t⟩ := churchRosser.mp ((collision h c i 0).trans e.sound)
    refine ⟨u,e.trans t,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | p
    · exact s
    · exact (d _ p).trans t

theorem together (h : Acts F a) (c : Covers F l) (indices : List Nat)
    (P : Nat → Closed → Prop) (g : ∀ i ∈ indices, Follows (P i) a i) :
    ∃ R, Red (state a 0) R ∧ ∀ S, Red R S → ∀ i ∈ indices, P i S := by
  obtain ⟨R,t,k⟩ := joint h c indices
  exact ⟨R,t,fun _ f i m => read (g i m) ((k i m).trans f)⟩


end FrontierResearch.ReturnedArguments.Read
