"""Test the two rotations, shrinking ramps and the cost of sharing."""
print(r"""import FrontierResearch
open FrontierResearch FrontierResearch.T
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
namespace Shifted

variable {α : Type} {a b d : T α} {i j : Nat}

-- Count ordinary contractions. One rule, under arbitrary contexts.
inductive Cost : {α : Type} → Nat → T α → T α → Prop where
  | zero {α : Type} {x : T α} : Cost 0 x x
  | fire {α : Type} {u : T (Option α)} {x : T α} :
      Cost 1 (lam u ·ₗ x) (sub (plug x) u)
  | left {α : Type} {n : Nat} {x y z : T α} :
      Cost n x y → Cost n (x ·ₗ z) (y ·ₗ z)
  | right {α : Type} {n : Nat} {x y z : T α} :
      Cost n x y → Cost n (z ·ₗ x) (z ·ₗ y)
  | under {α : Type} {n : Nat} {x y : T (Option α)} :
      Cost n x y → Cost n (lam x) (lam y)
  | seq {α : Type} {n m : Nat} {x y z : T α} :
      Cost n x y → Cost m y z → Cost (n+m) x z

theorem Cost.sound (h : Cost i a b) : Red a b := by
  induction h with
  | zero => exact .refl
  | fire => exact .step (.root (.refl _) (.refl _)) .refl
  | left _ h => exact .app h .refl
  | right _ h => exact .app .refl h
  | under _ h => exact .lam h
  | seq _ _ h k => exact h.trans k

-- An arbitrary number of occurrences, including under nested lambdas.
theorem share (body : T (Option α)) (h : Cost i a b) :
    Cost 1 (lam body ·ₗ a) (sub (plug a) body) ∧
    Cost (i+1) (lam body ·ₗ a) (sub (plug b) body) :=
  ⟨.fire, .seq (.right h) .fire⟩

def I : T α := lam (var none)
def J : T α := lam (lam (var (some none) ·ₗ var none))
def B (x : T α) := lam (lam (ren some (ren some x) ·ₗ var (some none) ·ₗ var none))
def C (x y : T α) := lam (ren some x ·ₗ (ren some y ·ₗ var none))
def H (l x r : T α) := l ·ₗ (B x ·ₗ (r ·ₗ I))

theorem compose (x y z : T α) : Cost 1 (C x y ·ₗ z) (x ·ₗ (y ·ₗ z)) := by
  have h : Cost 1 (C x y ·ₗ z)
      (sub (plug z) (ren some x ·ₗ (ren some y ·ₗ var none))) := .fire
  simp only [sub, cancel, plug] at h
  exact h

theorem boundary (l x y r : T α) :
    let w := l ·ₗ (B x ·ₗ (B y ·ₗ (r ·ₗ I)))
    Cost 1 (H l x (C (B y) r)) w ∧ Cost 1 (H (C l (B x)) y r) w :=
  ⟨.right (.right (compose _ _ _)), compose _ _ _⟩

theorem liftRed (h : Red a b) (r : α → Option α) : Red (ren r a) (ren r b) :=
  h.map (fun s => s.rename r)
theorem liftB (h : Red a b) : Red (B a) (B b) :=
  .lam (.lam (.app (.app (liftRed (liftRed h some) some) .refl) .refl))
theorem liftC {e : T α} (h : Red a b) (k : Red d e) : Red (C a d) (C b e) :=
  .lam (.app (liftRed h some) (.app (liftRed k some) .refl))

def comb (side : Bool) (p : Nat → T α) : Nat → T α
  | 0 => J
  | d+1 => if side then C (comb side p d) (B (p d)) else C (B (p d)) (comb side p d)

theorem empty (s : Bool) : Red (if s then C J (B (I : T α)) else C (B I) J) J := by
  have b : Red (B (I : T α)) J :=
    .lam (.lam (.app (.step (.root (.refl _) (.refl _)) .refl) .refl))
  have jj : Red (C (J : T α) J) J := by
    refine .lam (.step (.root (.refl _) (.root (.refl _) (.refl _))) ?_)
    exact .lam (.step (.root (.refl _) (.refl _)) .refl)
  cases s
  · exact (liftC b .refl).trans jj
  · exact (liftC .refl b).trans jj

theorem ramp (s : Bool) (p : Nat → T α) (e : p 0 = I) (f : ∀ d, Red (p (d+1)) (p d)) (h : Nat) :
    Red (comb s p (h+1)) (comb s p h) := by
  induction h with
  | zero => simp only [comb, e]; exact empty s
  | succ n ih =>
    cases s
    · exact liftC (liftB (f n)) ih
    · exact liftC ih (liftB (f n))

theorem meet (p q : Nat → T α) (ep : p 0 = I) (eq : q 0 = I)
    (fp : ∀ d, Red (p (d+1)) (p d)) (fq : ∀ d, Red (q (d+1)) (q d)) (h : Nat) :
    let l := comb true p (h+1)
    let r := comb false q (h+1)
    ∃ w, Red (H l (p h) r) w ∧ Red (H l (q h) r) w := by
  obtain ⟨u,v⟩ := boundary (comb true p h) (p h) (q h) (comb false q h)
  exact ⟨_,(Red.app (ramp true p ep fp h) .refl).trans u.sound,
    (Red.app .refl (.app .refl (.app (ramp false q eq fq h) .refl))).trans v.sound⟩

#print axioms Cost.sound
#print axioms share
#print axioms boundary
#print axioms empty
#print axioms ramp
#print axioms meet
end Shifted""")
