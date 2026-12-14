import FrontierResearch.AnchorRows.Count

/-! Exactly two alternatives for the list with both distinguished targets. -/
namespace FrontierResearch.AnchorRows.Alternatives
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules TheoryReturn.Anchors
open Injective (box project)
open Pins Feedback Count
local infixl:70 " ·ₗ " => T.app

variable {c : Stages.Data} {X : Closed} {p : Pair} {g : Rule}
abbrev A (c : Stages.Data) := Z c diag
abbrev B (c : Stages.Data) := Z c transposed
theorem left : anchors.mem diag := .inl (Pins.refl _)
theorem right : anchors.mem transposed := .inr (Pins.refl _)

variable (d : Search c anchors)
include d in
theorem displayed : Fixed (F c) X ↔ Beta X (A c) ∨ Beta X (B c) := by
  rw [count d ⟨_,left,symmetric left⟩]
  constructor
  · rintro ⟨p,k,_,b⟩
    exact Or.imp (fun h => b.trans (move d.covers h)) (fun h => b.trans (move d.covers h)) k
  · rintro (h|h)
    · exact ⟨_,left,.refl,h⟩
    · exact ⟨_,right,move d.covers (flipE (symmetric right)),h⟩

include d in
theorem stopsWithOne (e : Beta (A c) (B c)) : Exactly (Fixed (F c)) 1 := by
  refine ⟨fun _ => A c,fun i j _ => Fin.ext (by omega),fun X => ?_⟩
  rw [displayed d]
  exact ⟨fun h => ⟨0,h.elim id (fun b => b.trans e.symm)⟩,fun h => .inl h.choose_spec⟩

include d in
theorem stopsWithTwo (e : ¬ Beta (A c) (B c)) : Exactly (Fixed (F c)) 2 := by
  refine ⟨fun i => if i.val = 0 then A c else B c,?_,fun X => ?_⟩
  · intro i j b
    dsimp only at b
    split at b <;> split at b
    · exact Fin.ext (by omega)
    · exact (e b).elim
    · exact (e b.symm).elim
    · exact Fin.ext (by omega)
  · rw [displayed d]
    constructor
    · rintro (h|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · rintro ⟨i,h⟩
      dsimp only at h
      split at h
      · exact .inl h
      · exact .inr h

theorem misses : ¬ anchors.mem (witness 0,witness 2) := by
  rintro (h|h)
  · exact witnessNe (i := 2) (j := 0) (by decide) (LiteralReturn.singleton (by decide) h).2
  · exact witnessNe (i := 2) (j := 1) (by decide) (LiteralReturn.singleton (by decide) h).2

variable (t : Table.Tape c g) (j : Table.Subrow g (rows d))
include t j in
theorem choice : Realizes 1 (C c) ↔ ¬ Beta (A c) (B c) := by
  rw [iffPins d t j]
  refine ⟨fun k e => mismatch (k _ _ left right e),?_⟩
  rintro ne p q (l|l) (r|r) b
  · exact transE l (flipE r)
  · exact (ne ((move d.covers l).symm.trans (b.trans (move d.covers r)))).elim
  · exact (ne ((move d.covers r).symm.trans (b.symm.trans (move d.covers l)))).elim
  · exact transE l (flipE r)

include t j in
theorem dichotomy :
    (Realizes 1 (C c) ∧ Exactly (Fixed (F c)) 2 ∧ ¬ Beta (A c) (B c)) ∨
    (¬ Realizes 1 (C c) ∧ Exactly (Fixed (F c)) 1 ∧ Beta (A c) (B c)) := by
  by_cases e : Beta (A c) (B c)
  · exact .inr ⟨fun r => (choice d t j).mp r e,stopsWithOne d e,e⟩
  · exact .inl ⟨(choice d t j).mpr e,stopsWithTwo d e,e⟩

include t j in
theorem notFull : ¬ Laws (C c) (op c 3) (op c 4) :=
  fun h => misses ((lawsIff d t j ⟨_,left⟩).mp h _)

include d in
theorem duplicate {i k} (a : Beta (d.arg i) (d.arg k))
    (e : E (d.ans i) diag) (b : E (d.ans k) transposed) : Beta (A c) (B c) :=
  (move d.covers e).symm.trans ((act (d.extra i) (X := d.arg i) ⟨.refl,rfl⟩).symm.trans
    ((Beta.app .refl a).trans ((act (d.extra k) (X := d.arg k) ⟨.refl,rfl⟩).trans (move d.covers b))))

variable {u : Search c Pins.all} {g' : Rule}
theorem fullCase (t' : Table.Tape c g') (s : Table.Subrow g' (rows u))
    (a : ∀ p q, Beta (Z c p) (Z c q) → E p q) :
    Realizes 1 (C c) ∧ Laws (C c) (op c 3) (op c 4) ∧ Exactly (Fixed (F c)) 2 ∧
      ∀ x, Beta (F c ·ₗ (F c ·ₗ (F c ·ₗ x))) (F c ·ₗ x) := by
  have e := (iffPins u t' s).mpr (fun p q _ _ => a p q)
  have h := laws (supply u)
  have r := sufficient e h
  exact ⟨e,h,unrestricted e r,cube r⟩

end FrontierResearch.AnchorRows.Alternatives
