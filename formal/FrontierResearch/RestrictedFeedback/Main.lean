import FrontierResearch.RestrictedFeedback.Test
import FrontierResearch.AxisWeight.Selection
import FrontierResearch.ZeroReturn.Probes

/-! Three feedback requests suffice to force two selected data to agree.
    No hypothesis about a kernel, repetitions, or the size of the selection. -/
namespace FrontierResearch.RestrictedFeedback.Main
open T Slots Projection LiteralReturn SuffixReturn.Rules
open AnchorRows.Pins AnchorRows.Feedback AxisWeight.Escape
open AxisWeight.Test (OnInputs Additional)
open ZeroReturn.Probes (compose comp)
open Test
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {c : Stages.Data} {s : SetOfPairs} {p q x y : Pair} {D U V X Y : Closed}

def square (h R : Closed) : Closed :=
  let lift := fun m : Closed => ren some (ren some m)
  lam (lam (lift h ·ₗ (lift R ·ₗ (lift h ·ₗ enc (var (some none)) (var none)))))

theorem applySquare (h R u v : Closed) :
    Beta (square h R ·ₗ u ·ₗ v) (h ·ₗ (R ·ₗ (h ·ₗ enc u v))) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,encSub,BohmSeed.shift,up,plug,cancel]
  exact .refl

theorem read (o : OnInputs c s U V) (a : s.mem x) (e : Beta X (Z c x))
    (sol : Solves D U V Y X) (b : Beta Y (Z c y)) : Pass c D x y := by
  obtain ⟨l,r⟩ := o x a
  exact (Beta.app (.app (.app .refl b.symm) (l.symm.trans (.app .refl e.symm)))
    (r.symm.trans (.app .refl e.symm))).trans (sol.trans e)

theorem onData (o : OnInputs c s U V) (e : On c s (pick D U V ·ₗ Z c x))
    (u : ∀ y, Pass c D y x → Beta (Z c y) (Z c q)) :
    Beta (pick D U V ·ₗ Z c x) (Z c q) := by
  obtain ⟨y,n,b⟩ := e
  exact b.trans (u y (read o n b (solves _ _ _ _) .refl))

theorem returns (o : OnInputs c s U V) (m : s.mem x) (e : Beta X (Z c x)) :
    Beta (assemble U V ·ₗ X) (Z c x) :=
  (Beta.app .refl e).trans ((assembleApply _ _ _).trans
    (encCongr (o x m).1 (o x m).2))

def fixed (h R : Closed) : Closed := Stages.Y ·ₗ compose h R

theorem unroll (h R : Closed) :
    Beta (h ·ₗ (R ·ₗ fixed h R)) (fixed h R) :=
  (comp _ _ _).symm.trans (Stages.fixedUnroll _).red.sound.symm

theorem squareSolves (h U V : Closed) :
    Beta (square h (assemble U V) ·ₗ (U ·ₗ fixed h (assemble U V)) ·ₗ
      (V ·ₗ fixed h (assemble U V))) (fixed h (assemble U V)) := by
  let r := assemble U V
  have z := unroll h r
  have e := (Beta.app (Beta.refl (m := h)) (assembleApply U V (fixed h r)).symm).trans z
  exact (applySquare _ _ _ _).trans ((Beta.app .refl (.app .refl e)).trans z)

theorem diagonal (o : OnInputs c s U V) (b : Exchange c p q D)
    (e : On c s (fixed (pick D U V) (assemble U V))) : Beta (Z c p) (Z c q) := by
  obtain ⟨x,m,t⟩ := e
  have a := returns o m t
  exact b.2.2.2.2 x (read o m ((unroll _ _).trans t) (solves _ _ _ _) a)

theorem three (o : OnInputs c s U V) (b : Exchange c p q D)
    (l : s.mem p) (r : s.mem q) (ne : ¬ Beta (Z c p) (Z c q)) :
    Additional c s U V := by
  let h := pick D U V
  let R := assemble U V
  by_cases i : On c s (h ·ₗ Z c p)
  · by_cases j : On c s (h ·ₗ Z c q)
    · have u := onData o i b.2.2.1
      have v := onData o j b.2.2.2.1
      have t : target c (square h R) p :=
        (applySquare _ _ _ _).trans ((Beta.app .refl (returns o r u)).trans v)
      exact ⟨_,⟨_,l,t⟩,_,squareSolves h U V,fun e => ne (diagonal o b e)⟩
    exact ⟨_,⟨_,l,b.1⟩,_,solves _ _ _ _,j⟩
  exact ⟨_,⟨_,r,b.2.1⟩,_,solves _ _ _ _,i⟩

/-- The map having an extra solution need not be reversal. -/
theorem extra (a : Covers c) (o : OnInputs c s U V)
    (l : s.mem p) (r : s.mem q) (ne : ¬ Beta (Z c p) (Z c q)) :
    Additional c s U V := by
  obtain ⟨_,b⟩ := existsExchange a p q
  exact three o b l r ne

theorem collapse (d : Search c s) : AxisWeight.Selection.Same c s := by
  intro p q l r
  exact Classical.byContradiction fun n => AxisWeight.Test.none d
    (extra d.covers (AxisWeight.Test.selected d) l r n)

theorem count (d : Search c s) (m : s.mem p) :
    Exactly (Fixed (F c)) 1 ∧ ∀ X : Closed, Fixed (F c) X ↔ Beta X (Z c p) :=
  ⟨AxisWeight.Selection.unique d (collapse d) m,
    AxisWeight.Selection.countAll d (collapse d) m⟩

theorem full (d : Search c AnchorRows.Pins.all) (p : Pair) (X : Closed) :
    Beta (R c ·ₗ X) (Z c p) ∧ Beta (F c ·ₗ X) (Z c p) := by
  obtain ⟨q,w⟩ := (supply d).total X
  have t := act (supply d).rows w
  exact ⟨t.trans (collapse d _ _ trivial trivial),
    (afterApply _ _).trans ((swapped t).trans (collapse d _ _ trivial trivial))⟩

end FrontierResearch.RestrictedFeedback.Main
