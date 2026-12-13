import FrontierResearch.Injective

/-! The finite symmetric kernel used by the invariant-range construction.

    `Realizes` is deliberately an explicit premise.  It is the restriction to
    boxed inputs of a Statman--Barendregt kernel.  Nothing in this file claims
    that the premise has a closed witness. -/
namespace FrontierResearch.SwapLabels

open T Factor
open Injective

local infixl:70 " ·ₗ " => T.app

variable {n : Nat} {C a b d e : Closed}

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

def rep (C : Closed) (i : Fin (n + 1)) : Closed := label C (witness 0) (witness i.val)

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

theorem reverse (r : Realizes n C)
    (h : Beta (label C a b) (label C d e)) :
    Beta (label C b a) (label C e d) := by
  exact (r b a e d).mpr (pairRelReverse ((r a b d e).mp h))

theorem pairRelSwapSelf (i : Fin (n + 1)) :
    PairRel n (witness 0) (witness i.val) (witness i.val) (witness 0) := by
  cases i using Fin.cases with
  | zero => exact Or.inr (Or.inl ⟨.refl, .refl⟩)
  | succ j =>
    exact Or.inr (Or.inr ⟨j, Or.inl ⟨.refl, .refl⟩,
      Or.inr ⟨.refl, .refl⟩⟩)

theorem occurs (r : Realizes n C) (i : Fin (n + 1)) :
    ∃ u v, Beta (label C u v) (rep C i) ∧
      Beta (label C v u) (rep C i) := by
  refine ⟨witness 0, witness i.val, .refl, ?_⟩
  exact (r _ _ _ _).mpr (pairRelReverse (pairRelSwapSelf i))

theorem distinct (r : Realizes n C) {i j : Fin (n + 1)}
    (h : Beta (rep C i) (rep C j)) : i = j := by
  apply Fin.ext
  rcases (r _ _ _ _).mp h with p | p | ⟨k,p,q⟩
  · exact witnessDistinct _ _ p.2
  · exact witnessDistinct _ _ (p.1.symm.trans p.2)
  · have ne : ¬ Beta (witness 0) (witness (k.val + 1)) := witnessNe (by omega)
    rcases p with p | p
    · rcases q with q | q
      · exact witnessDistinct _ _ (p.2.trans q.2.symm)
      · exact (ne q.1).elim
    · exact (ne p.1).elim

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
