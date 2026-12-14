import FrontierResearch.OpenFixedEquations.Compact

/-! A closed term for the family with two varying closed fields. -/
namespace FrontierResearch.OpenFixedEquations.Uniform
open T Factor BohmSeed Bohm Recurrence Probes Engine Compact
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {B : Type} {p q : Key}

def side (a b x : T A) := lam (const (openPack
  (var none ·ₗ var none ·ₗ ren some x ·ₗ ren some a ·ₗ ren some b)))

def write (a b x : T A) := side a b x ·ₗ side a b x ·ₗ x ·ₗ a ·ₗ b

theorem sideSub (a b x : T A) (s : A → T B) :
    sub s (side a b x) = side (sub s a) (sub s b) (sub s x) := by
  simp only [side,const,sub,shift,packSub]; rfl

theorem writeSub (a b x : T A) (s : A → T B) :
    sub s (write a b x) = write (sub s a) (sub s b) (sub s x) := by
  simp only [write,sub,sideSub]

theorem written (p : Key) (x : T A) :
    write (closedIn p.1) (closedIn p.2) x = solve p x := by
  simp only [write,side,solve,out,packet,halfOf,offers,renAsSub,closedSub]

def family : Closed :=
  lam (lam (lam (write (var (some (some none))) (var (some none)) (var none))))

theorem specialization (p : Key) : Beta (family ·ₗ p.1 ·ₗ p.2) (picker p) := by
  apply Beta.trans (Beta.app .root .refl)
  apply Beta.trans .root
  have r (a : Closed) : ren some a = (closedIn a : T (Option Empty)) := by
    rw [closedIn]; congr 1; funext i; cases i
  simp only [sub,writeSub,up,plug,r,closedSub,renAsSub]
  rw [written]; exact .refl

theorem congr (e : Related p q) : Beta (picker p) (picker q) :=
  (specialization p).symm.trans ((Beta.app (.app .refl e.1) e.2).trans (specialization q))

def classifier : Closed := family ·ₗ (direct ident).1

theorem classEq (F : Closed) : Beta (classifier ·ₗ F) (picker (direct F)) :=
  specialization (direct F)


end FrontierResearch.OpenFixedEquations.Uniform
