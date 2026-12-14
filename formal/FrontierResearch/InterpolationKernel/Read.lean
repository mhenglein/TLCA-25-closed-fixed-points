import FrontierResearch.InterpolationKernel.Print

/-! The earliest name protects every row up to its own index. A print for a
later name can only change later rows, even along arbitrarily long paths. -/
namespace FrontierResearch.InterpolationKernel.Read
open T Data D Histories ZeroReturn.Sequence Print
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box boxCongr project)
variable {m : Stages.Data} {a b d t : D}

def rowAt : Nat → D → D
  | 0, s => l s
  | i+1, s => rowAt i (r s)

theorem same (e : Beta (lit a) (lit b)) : a = b := by
  induction a generalizing b with
  | z => exact (litZero e.symm).symm
  | p x y i j =>
    cases b with
    | z => exact litZero e
    | p u v =>
      have g := (onP x y ident yes).symm.trans
        ((Beta.app (Beta.app e .refl) .refl).trans (onP u v ident yes))
      have h := (onP x y ident no).symm.trans
        ((Beta.app (Beta.app e .refl) .refl).trans (onP u v ident no))
      rw [i ((onZ _ _).symm.trans (g.trans (onZ _ _))),
        j ((useNo _ _).symm.trans (h.trans (useNo _ _)))]

theorem retains (d t : D) (h : i < depth d) : rowAt i d = rowAt i (cat d t) := by
  induction i generalizing d with
  | zero =>
    cases d with
    | z => cases h
    | p => rfl
  | succ i ih =>
    cases d with
    | z => cases h
    | p _ b => exact ih b (Nat.lt_of_succ_lt_succ h)

def Earliest (X : Closed) (k : Nat) :=
  Beta (prog k) X ∧ ∀ n, Beta (prog n) X → k ≤ n

theorem existsEarliest (X : Closed) : ∃ k, Earliest X k := by
  obtain ⟨i,e⟩ := FiniteInterpolation.Sequence.listed X
  suffices ∀ n, i ≤ n → ∃ k, Earliest X k from this i (Nat.le_refl _)
  intro n
  induction n generalizing i with
  | zero =>
    intro h
    exact ⟨i,e,fun j _ => Nat.le_trans h (Nat.zero_le _)⟩
  | succ n ih =>
    intro h
    by_cases p : ∃ j, Beta (prog j) X ∧ j ≤ n
    · obtain ⟨_,a,b⟩ := p
      exact ih _ a b
    exact ⟨i,e,fun j a => Nat.le_trans h (Nat.lt_of_not_ge fun g => p ⟨j,a,g⟩)⟩

def Has (X : Closed) (k : Nat) (a : D) (Y : Closed) :=
  ∃ d, Beta Y (box X (lit d)) ∧ rowAt k d = a

theorem change (e : Beta Y Z) : Has X k a Y ↔ Has X k a Z := by
  constructor
  · rintro ⟨_,h,t⟩
    exact ⟨_,e.symm.trans h,t⟩
  · rintro ⟨_,h,t⟩
    exact ⟨_,e.trans h,t⟩

theorem hasBox : Has X k a (box Y (lit d)) ↔ Beta Y X ∧ rowAt k d = a := by
  constructor
  · rintro ⟨_,h,t⟩
    obtain ⟨g,f⟩ := project h
    cases same f
    exact ⟨g,t⟩
  · rintro ⟨h,t⟩
    exact ⟨_,boxCongr h .refl,t⟩

theorem printed (e : Earliest X k) (d : D) : Has X k a (raw d) ↔ Has X k a (more d) := by
  rw [raw,more,hasBox,hasBox]
  by_cases g : Beta (prog (depth (r (l d)))) X
  · rw [retains (nonempty (l d)) (r d) (Nat.lt_succ_of_le (e.2 _ g))]
  simp [g]

def tag (m : Stages.Data) (X : Closed) (s : D) :=
  Stages.classifier m ·ₗ box X (lit s)

theorem rowEq (p : Prints m) (e : Earliest X k) (h : Beta (tag m X a) (tag m X b)) :
    rowAt k a = rowAt k b := by
  let R := fun Y Z => Has X k (rowAt k a) Y ↔ Has X k (rowAt k a) Z
  have step (i : Nat) : R (Stages.entry m i) (Stages.twice m i) :=
    (change (p i).1).trans ((printed e _).trans (change (p i).2).symm)
  have g := Links.least (D := R) change Iff.symm Iff.trans step h
  exact ((hasBox.mp (g.mp (hasBox.mpr ⟨.refl,rfl⟩))).2).symm

end FrontierResearch.InterpolationKernel.Read
