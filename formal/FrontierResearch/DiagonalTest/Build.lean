import FrontierResearch.DiagonalTest.Distinct

/-! Literal syntax and exact forward steps. The only producer hypothesis
is the generation of the delayed source terms on the chosen numerals. -/
namespace FrontierResearch.DiagonalTest.Build
open T Stages Directed.Budget Steps Cost Stop
open Injective (box subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {c : Data} {g s t : Closed} {h : Nat → Nat} {i r : Nat}

def index (s t : Closed) : Nat → Closed
  | 0 => t
  | n+1 => s ·ₗ index s t n

def bodyR (c : Data) (g s : Closed) : Closed :=
  lam (lam (ren some (ren some (classifier c)) ·ₗ
    box (var (some none) ·ₗ (ren some (ren some s) ·ₗ var none))
      (ren some (ren some g) ·ₗ (ren some (ren some s) ·ₗ var none))))

def fast (c : Data) (g s t : Closed) (i : Nat) :=
  Y ·ₗ bodyR c g s ·ₗ index s t i

def program (c : Data) (g s t : Closed) (i : Nat) :=
  lam (ren some (classifier c ·ₗ box (g ·ₗ index s t (i+1)) (fast c g s t (i+1))))

def slow (c : Data) (g s t : Closed) (h : Nat → Nat) (i : Nat) :=
  Directed.Delay.point (h i) (program c g s t i)

def Generates (c : Data) (g s t : Closed) (h : Nat → Nat) :=
  ∀ i, Red (g ·ₗ index s t i) (slow c g s t h i)

theorem five (c : Data) (g s t : Closed) (i : Nat) :
    Rounds 5 (fast c g s t i) (cell c (fast c g s t (i+1)) (g ·ₗ index s t (i+1))) := by
  unfold fast Y D
  apply Steps.more (.app (.app (.root (.refl _) (.refl _)) (.refl _)) (.refl _))
  apply Steps.more (.app (.root (.refl _) (.refl _)) (.refl _))
  change Rounds 3 (bodyR c g s ·ₗ (Y ·ₗ bodyR c g s) ·ₗ index s t i) _
  unfold bodyR
  apply Steps.more (.app (.root (.refl _) (.refl _)) (.refl _))
  simp only [sub,subBox,BohmSeed.shift,up,plug,cancel]
  apply Steps.more (.root (.refl _) (.refl _))
  simp only [sub,subBox,plug,cancel]
  exact .more (.root (.refl _) (.refl _)) .done

theorem shortSide (a : Generates c g s t h) :
    Short c 5 (slow c g s t h) (fast c g s t) :=
  ⟨fun n => g ·ₗ index s t (n+1),fun n => (a (n+1)).sound,
    fun n => ⟨_,five c g s t n,.refl⟩⟩

theorem openProgram (a : Generates c g s t h) (i : Nat) :
    Red (program c g s t i ·ₗ slow c g s t h i)
      (cell c (slow c g s t h (i+1)) (fast c g s t (i+1))) := by
  apply Red.trans Generator.fire
  rw [cancel]
  apply Red.trans (Red.app (m := classifier c) .refl
    (Red.lam (Red.app (Red.app .refl (Generator.renameRed (a (i+1)) some)) .refl)))
  exact Generator.fire

theorem waits (a : Generates c g s t h) (l : r < h i) :
    Slow c r (slow c g s t h i) (slow c g s t h (i+1)) (fast c g s t (i+1)) :=
  ⟨_,_,l,rfl,openProgram a i⟩

theorem longSide (a : Generates c g s t h) (u : ∀ i, i < h i) :
    Long c (slow c g s t h) (fast c g s t) :=
  fun i => waits a (u i)

end FrontierResearch.DiagonalTest.Build
