import FrontierResearch.ReverseEdge.Barrier

/-! A slot contributes at most one extra simultaneous redex. Test nested slots of any fixed depth. -/
namespace FrontierResearch.ReverseEdge.Width
open T Factor RawChange.Ground Generator FiniteSections Tail FiniteIterates BohmSeed Slots Barrier DeedBox.Redex
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
variable {B : Type} {a b m : T A} {l : List Closed}

theorem rename (f : A → B) (m : T A) : width (ren f m) = width m := by
  induction m generalizing B with
  | var => rfl
  | lam _ ih => exact ih _
  | app a b u v =>
    have e : root (ren f a) = root a := by cases a <;> rfl
    rw [ren,width,width,e,u,v]

theorem wrapped (m : T A) : width (wrap m) = width m := by
  rw [wrap,width,width,rename]
  simp [root,absHead,width]

theorem estimate (p : Shape a b m) : width m ≤ 1 + width a + width b := by
  induction p with
  | raw a b =>
    simp only [enc,width]
    simp [root,absHead,Slots.w,wrap,width,rename]
    <;> omega
  | both a b h ih =>
    simp only [width] at ih ⊢
    rw [wrapped]
    simp only [root,absHead] at *
    simp at * <;> omega
  | one b h ih =>
    simp only [width,rename] at ih ⊢
    rw [wrapped]
    simp [root,absHead]
    omega
  | layer _ ih => rw [wrapped]; omega

def Bounded (X : Closed) (k : Nat) := ∀ Y, Red X Y → width Y ≤ k

theorem cell (p : Bounded X i) (q : Bounded Y j) : Bounded (enc X Y) (1+i+j) := by
  intro D e
  obtain ⟨a,b,h,g,z⟩ := (Shape.raw _ _).follow e
  have := p _ h
  have := q _ g
  have := estimate z
  omega

theorem clean (h : normal m = true) : width m = 0 := by
  induction m with
  | var => rfl
  | lam _ ih => exact ih h
  | app a b u v =>
    simp [normal] at h
    simp [width,root,h.1.1,u h.1.2,v h.2]

theorem bounded (h : normal X = true) : Bounded X 0 := by
  intro Y e
  cases Rigid.eq (normalRigid h) e
  exact Nat.le_of_eq (clean h)

theorem cofinal (h : Bounded X k) : Cofinal width X k :=
  fun _ e => ⟨_,.refl,h _ e⟩

theorem rigid (p : normal X = true) (q : normal Y = true) (e : Gamma l (enc X Y) Z) :
    Beta Z (enc X Y) :=
  (identFixed Z).symm.trans ((thin (first l) (by decide)
    (cofinal (cell (bounded p) (bounded q))) (by decide) e ident).mp (identFixed _))

end FrontierResearch.ReverseEdge.Width
