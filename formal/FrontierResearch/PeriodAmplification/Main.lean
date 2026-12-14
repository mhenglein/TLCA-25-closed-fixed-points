import FrontierResearch.PeriodAmplification.Cycle
import FrontierResearch.ClosedChoices.Orbit

/-! A uniform proper injection with an exact copy of all the fixed
    classes. Over any nonfixed input returning at positive time m, a single
    closed term embeds the entire closed term model as disjoint m-cycles. -/
namespace FrontierResearch.PeriodAmplification.Main
open T Stages Recurrence LiteralReturn Book Base
open Injective (box subBox boxCongr project fst snd fstBox sndBox it itAdd itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q F H A B : Closed} {c : Stages.Data} {i j k n : Nat}

open Factor (Iso)
open ZeroReturn.Probes (compose comp)
open ClosedChoices.Orbit (liftStep)

def Full (H A : Closed) (n : Nat) :=
  ∃ Z : Closed, (∀ X : Closed, Beta (fst (Z ·ₗ X)) A ∧ Beta (it H n (Z ·ₗ X)) (Z ·ₗ X)) ∧
    ∀ X Y : Closed, ∀ i j, i < n → j < n →
      (Beta (it H i (Z ·ₗ X)) (it H j (Z ·ₗ Y)) ↔ i = j ∧ Beta X Y)

def Exact (H X : Closed) (n : Nat) :=
  Beta (it H n X) X ∧ ∀ i, 0 < i → i < n → ¬ Beta (it H i X) X

theorem exact (d : Full H A (n+1)) :
    ∃ X, Beta (fst X) A ∧ Exact H X (n+1) := by
  obtain ⟨Z,f,g⟩ := d
  refine ⟨Z ·ₗ ident,(f _).1,(f _).2,?_⟩
  intro i p k e
  exact Nat.ne_of_gt p ((g ident ident i 0 k (Nat.succ_pos _)).mp e).1

variable (b : Roles c)
include b

theorem over (d : Beta (it F (n+1) A) A) (a : ¬Fixed F A) : Full (run c F) A (n+1) := by
  let H := run c F
  let V := Cycle.label c F A n
  let Z := compose H V
  have u (X : Closed) (i : Nat) :
      Beta (it H i (Z ·ₗ X)) (H ·ₗ it H i (V ·ₗ X)) := by
    apply (itCongr .refl i (comp _ _ _)).trans
    rw [liftStep]
    exact .refl
  refine ⟨Z,?_,?_⟩
  · intro X
    have m := Cycle.position d c X 1
    exact ⟨(Beta.app (comp H V X) .refl).trans m,
      (u _ _).trans ((Beta.app .refl (Cycle.closes d c X)).trans (comp _ _ _).symm)⟩
  intro X Y i j p q
  constructor
  · intro e
    exact Cycle.distinct d a b (Nat.le_of_lt_succ p) (Nat.le_of_lt_succ q)
      (injective b F _ _ ((u _ _).symm.trans (e.trans (u _ _))))
  · rintro ⟨rfl,r⟩
    exact itCongr .refl _ (.app .refl r)

theorem only (d : Beta (it (run c F) (n+1) X) X) (h : ¬Fixed (run c F) X) :
    Beta (it F (n+1) (fst X)) (fst X) ∧ ¬Fixed F (fst X) :=
  ⟨Injective.forth d,fun v => h (Base.fixed b ⟨n,d⟩ v)⟩

theorem iff (F : Closed) (n : Nat) (h : 1 < n+1) (A : Closed) :
    (∃ X, Beta (fst X) A ∧ Exact (run c F) X (n+1)) ↔
      Beta (it F (n+1) A) A ∧ ¬Fixed F A := by
  constructor
  · rintro ⟨X,v,d,p⟩
    obtain ⟨m,q⟩ := only b d (p 1 (Nat.succ_pos _) h)
    exact ⟨(itCongr .refl _ v.symm).trans (m.trans v),
      fun t => q ((Spectrum.fixedCongr .refl v).mpr t)⟩
  · rintro ⟨d,p⟩
    exact exact (over b d p)

theorem allFixed (F X : Closed) :
    Fixed (run c F) X ↔ ∃ A, Fixed F A ∧ Beta X (box A (key c)) := by
  constructor
  · intro h
    exact ⟨_,Injective.forth (n := 0) h,(form b h).symm⟩
  · rintro ⟨A,d,e⟩
    exact (Spectrum.fixedCongr .refl e).mpr (putFixed b d)

omit b in
theorem uniform :
    ∃ U K : Closed, ∀ F : Closed, ∃ H : Closed, Beta (U ·ₗ F) H ∧
      Injective.OneToOne H ∧ (∀ X, ¬Beta (H ·ₗ X) ident) ∧
      Nonempty (Iso (Classes F) (Classes H)) ∧
      (∀ X, Fixed H X ↔ ∃ A, Fixed F A ∧ Beta X (box A K)) ∧
      (∀ n A, Beta (it F (n+1) A) A → ¬Fixed F A → Full H A (n+1)) ∧
      ∀ n, 1 < n+1 → ∀ A, (∃ X, Beta (fst X) A ∧ Exact H X (n+1)) ↔
        Beta (it F (n+1) A) A ∧ ¬Fixed F A := by
  obtain ⟨m,d⟩ := existsBook
  exact ⟨Injective.uniform (classifier m),key m,fun F =>
    ⟨run m F,Injective.uniformApply _ _,injective d F,misses _ _,⟨fixedIso d F⟩,
      allFixed d F,fun _ _ => over d,iff d F⟩⟩

end FrontierResearch.PeriodAmplification.Main
