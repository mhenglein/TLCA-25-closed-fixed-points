import FrontierResearch.BohmSeed
import FrontierResearch.ZeroReturn.Search

/-! Two arbitrary erased arguments in each recursive call. The tags may
be nonnormal or even have no abstraction reduct. -/
namespace FrontierResearch.DemandedSeeds.Tags
open T BohmSeed
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

local infixl:70 " ·ₗ " => T.app

def send (z : T A) : T A :=
  lam (var none ·ₗ (ren some z ·ₗ var none))

def pack (z : T A) := const (const (send z))

def half (a b : T A) : T A :=
  lam (pack (var none ·ₗ var none ·ₗ ren some a ·ₗ ren some b))

def call (a b f : T A) :=
  half a b ·ₗ half a b ·ₗ a ·ₗ b ·ₗ f

theorem packSub (s : A → T B) (z : T A) :
    sub s (pack z) = pack (sub s z) := by
  simp only [pack, const, sub, shift, send, up]

theorem halfSub (s : A → T B) (a b : T A) :
    sub s (half a b) = half (sub s a) (sub s b) := by
  simp only [half, sub, packSub, shift, up]

theorem applySub (s : A → T B) (a b f : T A) :
    sub s (call a b f) = call (sub s a) (sub s b) (sub s f) := by
  simp only [call, sub, halfSub]

theorem fire (a b : T A) :
    Beta (half a b ·ₗ half a b) (pack (half a b ·ₗ half a b ·ₗ a ·ₗ b)) := by
  apply Beta.trans Beta.root
  rw [packSub, sub, sub, sub, sub, cancel, cancel]
  exact .refl

theorem yieldTerm (z f : T A) : Beta (send z ·ₗ f) (f ·ₗ (z ·ₗ f)) := by
  apply Beta.trans Beta.root
  rw [sub, sub, sub, cancel]
  exact .refl

theorem fixed (a b F : Closed) : Fixed F (call a b F) := by
  let z := half a b ·ₗ half a b ·ₗ a ·ₗ b
  have x : Beta z (send z) :=
    (Beta.app ((Beta.app (fire a b) .refl).trans
      (constApply (const (send z)) a)) .refl).trans (constApply (send z) b)
  exact ((Beta.app x (.refl (m := F))).trans (yieldTerm z F)).symm

def vary (b F : Closed) : Closed := lam (call (var none) (ren some b) (ren some F))
def varyLast (a F : Closed) : Closed := lam (call (ren some a) (var none) (ren some F))

theorem first (a b F : Closed) : Beta (vary b F ·ₗ a) (call a b F) := by
  apply Beta.trans Beta.root
  rw [applySub, cancel, cancel]
  exact .refl

theorem last (a b F : Closed) : Beta (varyLast a F ·ₗ b) (call a b F) := by
  apply Beta.trans Beta.root
  rw [applySub, cancel, cancel]
  exact .refl

end FrontierResearch.DemandedSeeds.Tags
