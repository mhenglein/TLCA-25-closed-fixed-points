import FrontierResearch.DefaultAction.Protection

namespace FrontierResearch.DefaultAction.Machines
open T Slots Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Injective (it)

variable {C R M a f x y : Closed}

/-- push y f x = M (R (f x)) y. Neutrality is a β-equation on push y,
    including both pending abstractions. -/
def push (R M : Closed) : Closed :=
  let up3 := fun z : Closed => ren some (ren some (ren some z))
  lam (lam (lam (up3 M ·ₗ (up3 R ·ₗ (var (some none) ·ₗ var none)) ·ₗ var (some (some none)))))

def blank (R : Closed) : Closed :=
  let r := ren some (ren some R)
  lam (lam (r ·ₗ (r ·ₗ (r ·ₗ (var (some none) ·ₗ var none)))))

def stop (R : Closed) : Closed :=
  lam (lam (L ·ₗ (ren some (ren some R) ·ₗ (var (some none) ·ₗ var none))))

def read (R f x : Closed) := R ·ₗ (f ·ₗ x)
def root (R f : Closed) := Stages.Y ·ₗ (stop R ·ₗ f)
def start (R : Closed) (n : Nat) := root R (it (blank R) n ident)

structure UnitAt (C R a M : Closed) : Prop where
  maps : ∀ x y, InRange C x → InRange C y → InRange C (M ·ₗ x ·ₗ y)
  left : ∀ y, InRange C y → Beta (M ·ₗ a ·ₗ y) y
  right : ∀ x, InRange C x → Beta (M ·ₗ x ·ₗ a) x
  uniform : Beta (push R M ·ₗ a) (blank R)

def Available (C R : Closed) :=
  ∀ a, InRange C a → ∃ M, UnitAt C R a M

theorem pushRun (R M y f x : Closed) :
    Beta (push R M ·ₗ y ·ₗ f ·ₗ x) (M ·ₗ read R f x ·ₗ y) := by
  apply Beta.trans (.app (.app .root .refl) .refl)
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,BohmSeed.shift,up,plug,cancel]
  exact .refl

theorem blankRun (R f x : Closed) :
    Beta (blank R ·ₗ f ·ₗ x) (R ·ₗ (R ·ₗ read R f x)) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,BohmSeed.shift,up,plug,cancel]
  exact .refl

theorem stopRun (R f x : Closed) : Beta (stop R ·ₗ f ·ₗ x) (L ·ₗ read R f x) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,BohmSeed.shift,up,plug,cancel]
  exact .refl

theorem unroll (R f : Closed) : Beta (root R f) (L ·ₗ read R f (root R f)) :=
  (Stages.fixedUnroll _).red.sound.trans (stopRun _ _ _)

theorem inside (d : Retracts C R) (f : Closed) : InRange C (root R f) :=
  (involution (d.1 _)).1.transport (unroll _ _)

theorem finishes (d : Retracts C R) (f : Closed) :
    Beta (read R f (root R f)) (L ·ₗ root R f) :=
  (involution (d.1 _)).2.symm.trans (.app .refl (unroll _ _).symm)

theorem readId (d : Retracts C R) (u : InRange C x) : Beta (read R ident x) x :=
  (Beta.app .refl (identFixed _)).trans (d.2 _ u)

theorem readBlank (d : Retracts C R) (f x : Closed) :
    Beta (read R (blank R ·ₗ f) x) (read R f x) :=
  (Beta.app .refl (blankRun _ _ _)).trans
    ((d.2 _ (d.1 _)).trans ((d.2 _ (d.1 _)).trans (d.2 _ (d.1 _))))

theorem readPush (d : Retracts C R) (u : UnitAt C R a M) (f x : Closed)
    (i : InRange C y) :
    Beta (read R (push R M ·ₗ y ·ₗ f) x) (M ·ₗ read R f x ·ₗ y) :=
  (Beta.app .refl (pushRun _ _ _ _ _)).trans (d.2 _ (u.maps _ _ (d.1 _) i))

theorem idle (d : Retracts C R) (n : Nat) (i : InRange C x) :
    Beta (read R (it (blank R) n ident) x) x := by
  induction n with
  | zero => exact readId d i
  | succ n h => exact (readBlank d _ _).trans h

theorem symmetric (d : Retracts C R) (n : Nat) : Fixed L (start R n) :=
  (finishes d _).symm.trans (idle d n (inside d _))

def Frequent (R a : Closed) := ∀ k, ∃ n ≥ k, Beta (start R n) a

theorem frequent (e : Realizes 1 C) (d : Retracts C R) :
    ∃ i : Fin 2, Frequent R (pointAt C i) := by
  by_cases b : Frequent R (pointAt C (0 : Fin 2))
  · exact ⟨0,b⟩
  unfold Frequent at b
  obtain ⟨k,h⟩ := Classical.not_forall.mp b
  refine ⟨1,fun m => ⟨max m k,Nat.le_max_left _ _,?_⟩⟩
  obtain ⟨i,j⟩ := (restrictedIff e _).mp ⟨inside d _,symmetric d (max m k)⟩
  by_cases z : i = 0
  · subst i; exact (h ⟨_,Nat.le_max_right _ _,j⟩).elim
  have ineq : i.val ≠ 0 := fun k => z (Fin.ext k)
  have : i = 1 := Fin.ext (show i.val = 1 by omega)
  subst i; exact j

end FrontierResearch.DefaultAction.Machines
