import FrontierResearch.LateSources.Stationary

/-! One body B specifies an arbitrary second coordinate as a function
of the first. Recursion is delayed inside the initial abstraction. -/
namespace FrontierResearch.LateSources.Choice
open T Stages Directed Directed.Budget InnerDelay.Inside InnerDelay.Paths
open Injective (box subBox)
open DiagonalTest.Steps Duo Stationary
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {B : Body} {h b i j : Nat} {S : Closed → Prop}

def fill (B : Body) (x : Closed) : Closed := sub (plug x) B

def writer (B : Body) : Closed :=
  lam (lam (var none ·ₗ w (box (var none) B)))

theorem write (B : Body) (x : Closed) :
    Red (writer B ·ₗ x) (emit (box x (fill B x))) := by
  apply Red.trans Generator.fire
  simp only [sub,w,BohmSeed.shift,subBox]
  exact .refl

def make (c : Data) (B : Body) : Closed :=
  lam (w (writer B) ·ₗ lam (template c))

theorem makeRed (c : Data) (B : Body) (P : Closed) :
    Red (make c B ·ₗ P) (emit (box (inside c P) (fill B (inside c P)))) := by
  apply Red.trans Generator.fire
  rw [sub,w,cancel,placed]
  exact write _ _

def point (c : Data) (B : Body) (h : Nat) : Closed :=
  inside c (Delay.point h (make c B))

theorem slow (c : Data) (B : Body) (h : Nat) :
    Slow c h (point c B h) (fill B (point c B h)) :=
  ⟨_,rfl,makeRed c B _⟩

def Pays (c : Data) (B : Body) (h j : Nat) :=
  Price c j (point c B h) (box (point c B h) (fill B (point c B h)))

theorem finite (c : Data) (B : Body) (h : Nat) : ∃ j, Pays c B h j := by
  obtain ⟨i,r⟩ := Directed.Budget.count (unfoldSlow (slow c B h))
  exact ⟨i,price ⟨_,r,.refl⟩⟩

/-- A larger delay than an earlier price suffices. -/
theorem apart (e : Prints c S) (q : Bound c S b) (l : b < h)
    (s : Pays c B i j) (m : j < h) : ¬ Beta (point c B h) (point c B i) :=
  separate e q l (slow _ _ _) s m

end FrontierResearch.LateSources.Choice
