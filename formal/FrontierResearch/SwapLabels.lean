import FrontierResearch.Injective

/-! The finite symmetric kernel used by the invariant-range construction.

    `Realizes` is deliberately an explicit premise.  It is the restriction to
    boxed inputs of a Statman--Barendregt kernel.  Nothing in this file claims
    that the premise has a closed witness. -/
namespace FrontierResearch.SwapLabels

open T Factor
open Injective

local infixl:70 " ·ₗ " => T.app

variable {n : Nat} {C a b c d e f : Closed}

def label (C u v : Closed) : Closed := C ·ₗ box u v

def SwapPair (i : Fin n) (u v : Closed) : Prop :=
  (Beta u (witness 0) ∧ Beta v (witness (i.1 + 1))) ∨
  (Beta u (witness (i.1 + 1)) ∧ Beta v (witness 0))

def PairRel (n : Nat) (u v x y : Closed) : Prop :=
  (Beta u x ∧ Beta v y) ∨
  (Beta u v ∧ Beta x y) ∨
  ∃ i : Fin n, SwapPair i u v ∧ SwapPair i x y

def Realizes (n : Nat) (C : Closed) : Prop :=
  ∀ u v x y : Closed, Beta (label C u v) (label C x y) ↔ PairRel n u v x y

def first (i : Fin (n + 1)) : Closed :=
  Fin.cases (witness 0) (fun _ => witness 0) i

def second (i : Fin (n + 1)) : Closed :=
  Fin.cases (witness 0) (fun j => witness (j.1 + 1)) i

def rep (C : Closed) (i : Fin (n + 1)) : Closed := label C (first i) (second i)

theorem witnessNe {i j : Nat} (h : i ≠ j) : ¬ Beta (witness i) (witness j) := by
  intro e
  exact h (witnessDistinct i j e)

theorem swapPairReverse {i : Fin n} {u v : Closed}
    (h : SwapPair i u v) : SwapPair i v u := by
  rcases h with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

theorem pairRelReverse {u v x y : Closed} (h : PairRel n u v x y) :
    PairRel n v u y x := by
  rcases h with h | h | ⟨i, h, k⟩
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inl ⟨h.1.symm, h.2.symm⟩)
  · exact Or.inr (Or.inr ⟨i, swapPairReverse h, swapPairReverse k⟩)

theorem pairRelComm {u v x y : Closed} (h : PairRel n u v x y) :
    PairRel n x y u v := by
  rcases h with h | h | ⟨i, h, k⟩
  · exact Or.inl ⟨h.1.symm, h.2.symm⟩
  · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
  · exact Or.inr (Or.inr ⟨i, k, h⟩)

theorem reverse (r : Realizes n C)
    (h : Beta (label C a b) (label C d e)) :
    Beta (label C b a) (label C e d) := by
  exact (r b a e d).mpr (pairRelReverse ((r a b d e).mp h))

theorem pairRelSwapSelf (i : Fin (n + 1)) :
    PairRel n (first i) (second i) (second i) (first i) := by
  cases i using Fin.cases with
  | zero => exact Or.inr (Or.inl ⟨.refl, .refl⟩)
  | succ j =>
    exact Or.inr (Or.inr ⟨j, Or.inl ⟨.refl, .refl⟩,
      Or.inr ⟨.refl, .refl⟩⟩)

theorem occurs (r : Realizes n C) (i : Fin (n + 1)) :
    ∃ u v, Beta (label C u v) (rep C i) ∧
      Beta (label C v u) (rep C i) := by
  refine ⟨first i, second i, .refl, ?_⟩
  exact (r _ _ _ _).mpr (pairRelReverse (pairRelSwapSelf i))

theorem betaWitnessSuccNe (i : Fin n) :
    ¬ Beta (witness 0) (witness (i.1 + 1)) := by
  apply witnessNe
  omega

theorem betaWitnessSuccZeroNe (i : Fin n) :
    ¬ Beta (witness (i.1 + 1)) (witness 0) := by
  intro h
  exact betaWitnessSuccNe i h.symm

theorem pairRelZeroSuccNe (j : Fin n) :
    ¬ PairRel n (first (0 : Fin (n + 1)))
      (second (0 : Fin (n + 1)))
      (first j.succ)
      (second j.succ) := by
  simp only [first, second, Fin.cases_zero, Fin.cases_succ]
  intro h
  rcases h with h | h | ⟨i, h, k⟩
  · exact betaWitnessSuccNe j h.2
  · exact betaWitnessSuccNe j h.2
  · rcases h with h | h
    · exact betaWitnessSuccNe i h.2
    · exact betaWitnessSuccNe i h.1

theorem pairRelSuccZeroNe (j : Fin n) :
    ¬ PairRel n (first j.succ) (second j.succ)
      (first (0 : Fin (n + 1)))
      (second (0 : Fin (n + 1))) := by
  intro h
  exact pairRelZeroSuccNe j (pairRelComm h)

theorem pairRelSuccSuccIndex
    {i j : Fin n} (h : PairRel n (witness 0) (witness (i.1 + 1))
      (witness 0) (witness (j.1 + 1))) : i = j := by
  rcases h with h | h | ⟨k, h, l⟩
  · have q := witnessDistinct (i.1 + 1) (j.1 + 1) h.2
    apply Fin.ext
    omega
  · exact (betaWitnessSuccNe i h.1).elim
  · rcases h with h | h
    · rcases l with l | l
      · have q := witnessDistinct (i.1 + 1) (j.1 + 1) (h.2.trans l.2.symm)
        apply Fin.ext
        omega
      · exact (betaWitnessSuccNe k l.1).elim
    · exact (betaWitnessSuccNe k h.1).elim

theorem distinct (r : Realizes n C) {i j : Fin (n + 1)}
    (h : Beta (rep C i) (rep C j)) : i = j := by
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact (pairRelZeroSuccNe j ((r _ _ _ _).mp h)).elim
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      exact (pairRelSuccZeroNe i ((r _ _ _ _).mp h)).elim
    | succ j =>
      exact congrArg Fin.succ (pairRelSuccSuccIndex ((r _ _ _ _).mp h))

theorem symmIff (r : Realizes n C) (a b : Closed) :
    Beta (label C a b) (label C b a) ↔
      ∃ i : Fin (n + 1), Beta (label C a b) (rep C i) := by
  constructor
  · intro h
    rcases (r a b b a).mp h with h | h | ⟨j, h, _⟩
    · exact ⟨0, (r _ _ _ _).mpr (Or.inr (Or.inl ⟨h.1, .refl⟩))⟩
    · exact ⟨0, (r _ _ _ _).mpr (Or.inr (Or.inl ⟨h.1, .refl⟩))⟩
    · exact ⟨Fin.succ j,
        (r _ _ _ _).mpr
          (Or.inr (Or.inr ⟨j, h, Or.inl ⟨.refl, .refl⟩⟩))⟩
  · rintro ⟨i, h⟩
    exact h.trans (((r _ _ _ _).mpr (pairRelSwapSelf i)).trans (reverse r h).symm)

theorem proper (r : Realizes n C) :
    ∃ a b, ¬ Beta (label C a b) (label C b a) := by
  refine ⟨witness 0, witness (n + 1), ?_⟩
  intro h
  rcases (r _ _ _ _).mp h with h | h | ⟨i, h, _⟩
  · exact (witnessNe (by omega) h.1).elim
  · exact (witnessNe (by omega) h.1).elim
  · rcases h with h | h
    · have q := witnessDistinct (n + 1) (i.1 + 1) h.2
      omega
    · have q := witnessDistinct (n + 1) 0 h.2
      omega

end FrontierResearch.SwapLabels
