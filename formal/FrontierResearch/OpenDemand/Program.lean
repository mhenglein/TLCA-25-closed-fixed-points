import FrontierResearch.OpenDemand.Shield

/-! The tags themselves can be chosen large and normal, independently of
the two untyped closed terms. The payload is present at a head redex. -/
namespace FrontierResearch.OpenDemand.Program
open T Factor BohmSeed Bohm Shield DemandedSeeds.Collision
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

local infixl:70 " ·ₗ " => T.app
variable {F X : Closed} {d : T A}

def erase : T A := const (const I)

def gate (X : Closed) (d t u : T A) : T A :=
  t ·ₗ erase ·ₗ wrap X t ·ₗ d ·ₗ u

def block (F X : Closed) (d t r : T A) : T A :=
  wrap F t ·ₗ gate X d t (r ·ₗ t)

def bound (F X : Closed) (d r : T A) : T A :=
  lam (block F X (ren some d) (var none) (ren some r))

def half (F X : Closed) (d : T A) : T A :=
  lam (bound F X (ren some d) (var none ·ₗ var none))

def seed (F X : Closed) (d : T A) := half F X d ·ₗ half F X d

def call (F X : Closed) (d : T A) := gate X d I (seed F X d ·ₗ I)

theorem cleanHalf (F X : Closed) (h : normal d = true) : normal (half F X d) = true := by
  simp only [half, bound, block, gate, erase, const, normal, absHead, wrapClean, normalRen, h]
  rfl

theorem subGate (s : A → T B) (X : Closed) (d t u : T A) :
    sub s (gate X d t u) = gate X (sub s d) (sub s t) (sub s u) := by
  simp only [gate, sub, wrapSub]
  rfl

theorem subBlock (s : A → T B) (F X : Closed) (d t r : T A) :
    sub s (block F X d t r) = block F X (sub s d) (sub s t) (sub s r) := by
  simp only [block, sub, wrapSub, subGate]

theorem subBound (s : A → T B) (F X : Closed) (d r : T A) :
    sub s (bound F X d r) = bound F X (sub s d) (sub s r) := by
  simp only [bound, sub, subBlock, shift, up]

theorem subHalf (s : A → T B) (F X : Closed) (d : T A) :
    sub s (half F X d) = half F X (sub s d) := by
  simp only [half, sub, subBound, shift, up]

theorem subCall (s : A → T B) (F X : Closed) (d : T A) :
    sub s (call F X d) = call F X (sub s d) := by
  simp only [call, seed, subGate, sub, subHalf]
  rfl

theorem fire (X : Closed) (d u : T A) : Beta (gate X d I u) u := by
  have a : Beta (I ·ₗ erase) (erase : T A) := .root
  have b := (Beta.app a (Beta.refl (m := wrap X I))).trans
    (constApply (const I) (wrap X I))
  exact (Beta.app ((Beta.app b .refl).trans (constApply I d)) (.refl (m := u))).trans .root

theorem unroll (F X : Closed) (d : T A) :
    Beta (seed F X d) (bound F X d (seed F X d)) := by
  unfold seed
  apply Beta.trans Beta.root
  rw [subBound, cancel, sub, sub]
  exact .refl

theorem useBound (F X : Closed) (d r t : T A) :
    Beta (bound F X d r ·ₗ t) (block F X d t r) := by
  apply Beta.trans Beta.root
  rw [subBlock, cancel, cancel]
  exact .refl

theorem fixed (F X d : Closed) : Fixed F (call F X d) := by
  have a := (Beta.app (unroll F X d) (.refl (m := I))).trans (useBound F X d _ I)
  exact ((fire X d (seed F X d ·ₗ I)).trans (a.trans (.app (wrapId F) .refl))).symm

def familyMap (F X : Closed) : Closed := lam (call F X (var none))

theorem collision {l : List Closed} (h : Covers F l) (X d e : Closed) :
    Beta (call F X d) (call F X e) := by
  have a : ∀ x : Closed, Beta (familyMap F X ·ₗ x) (call F X x) := by
    intro x
    apply Beta.trans Beta.root
    rw [subCall]
    exact .refl
  exact family h a (fixed F X) d e

end FrontierResearch.OpenDemand.Program
