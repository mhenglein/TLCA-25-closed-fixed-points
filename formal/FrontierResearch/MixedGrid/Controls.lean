import FrontierResearch.MixedGrid.Extra

/-! Repacking is reversible for graph correction. On the A093 list even arbitrary new operations cannot correct the exposed graph. -/
namespace FrontierResearch.MixedGrid.Controls
open T Slots Projection SwapLabels
open Injective (box boxCongr fst snd fstBox sndBox subBox)
open Packing Graph Count LabelFibers LabelFibers.Catalog
open LiteralReturn (op Covers dataEquations)
open Stages (Data)
local infixl:70 " ·ₗ " => T.app

variable {C : Closed} {c : Data} {f : Rule}

def turnPair : Closed := lam (box (snd (var none)) (fst (var none)))

theorem turnApply (x y : Closed) : Beta (turnPair ·ₗ box x y) (box y x) := by
  apply Beta.trans Beta.root
  rw [subBox]
  exact boxCongr (sndBox _ _) (fstBox _ _)

theorem reversal (C : Closed) : Partner (bundle C) turnPair :=
  fun x y => (Beta.app .refl (bundleApply C x y)).trans
    ((turnApply _ _).trans (bundleApply _ _ _).symm)

theorem unchanged (C : Closed) : (∃ H, Corrects (bundle C) H) ↔ ∃ H, Corrects C H := by
  rw [equivalence C,singleIff]
  exact ⟨fun e => ⟨e,_,reversal C⟩,fun e => e.1⟩

def layers (C : Closed) : Nat → Closed
  | 0 => C
  | n+1 => bundle (layers C n)

theorem invariant (C : Closed) (n : Nat) :
    (∃ H, Corrects (layers C n) H) ↔ ∃ H, Corrects C H := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact (unchanged _).trans ih

theorem exactLayers (k : Realizes 1 C) (n : Nat) : Realizes 1 (layers C n) := by
  induction n with
  | zero => exact k
  | succ n ih => exact exactBundle ih

theorem reader (a : Covers c) : Reads (op c 0) (op c 1) :=
  fun x y => (dataEquations a x y).1

theorem fails (s : Tape c f) (a : Covers c) (b : Hybrid.Compatible f)
    (d : Hybrid.TotalSlots f) (e : Hybrid.Row f) (n : Nat) :
    ¬ ∃ H, Corrects (layers (op c 0) n) H := by
  intro u
  obtain ⟨_,h⟩ := (invariant _ _).mp u
  exact Exclusion.noReturn s b d e (retract (reader a) h)

theorem separation (s : Tape c f) (a : Covers c) (b : Hybrid.Compatible f)
    (d : Hybrid.TotalSlots f) (e : Hybrid.Row f) (g : SuffixReturn.First.Wide c) :
    Realizes 1 (op c 0) ∧ Reads (op c 0) (op c 1) ∧
    Partner (op c 0) (Extra.partner c) ∧ Infinite (Extra.partner c) ∧
    ∀ n, Realizes 1 (layers (op c 0) n) ∧ (∃ S, Partner (layers (op c 0) n) S) ∧
      (¬ ∃ F, Flips (layers (op c 0) n) F) ∧ (¬ ∃ U V, Laws (layers (op c 0) n) U V) := by
  have k := Hybrid.kernel s b a
  refine ⟨k,reader a,Extra.works g,Extra.infinite s,?_⟩
  intro n
  have t := fails s a b d e n
  refine ⟨exactLayers k n,?_,fun ⟨F,h⟩ => t ⟨_,fromSingle (flipSingle h)⟩,
    fun h => t (((equivalent (exactLayers k n)).mp h).2)⟩
  cases n with
  | zero => exact ⟨_,Extra.works g⟩
  | succ n => exact ⟨_,reversal _⟩

/-- With the exact kernel premise dropped an actual total solution exists. -/
theorem constant (x : Closed) :
    Corrects (const x) (const (enc x x)) ∧ Single (const x) (const (enc x x)) ∧
    ¬ Realizes 1 (const x) := by
  have h (a b : Closed) : Beta (enc x x) (out (const x) a b) :=
    encCongr (constApply _ _).symm (constApply _ _).symm
  have w (v : Closed) : InRange (const x) (const (enc x x) ·ₗ v) :=
    rangeIff.mpr ⟨ident,ident,(constApply _ _).trans (h _ _)⟩
  refine ⟨⟨fun _ _ => w _,fun a b => (constApply _ _).trans (h a b)⟩,
    ⟨w,fun a b => (constApply _ _).trans (h a b)⟩,?_⟩
  intro k
  exact (by decide : (0 : Fin 2) ≠ 1)
    (SwapLabels.distinct k ((constApply _ _).trans (constApply _ _).symm))

end FrontierResearch.MixedGrid.Controls
