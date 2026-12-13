import FrontierResearch.OpenLabels.Parts
import FrontierResearch.OpenLabels.Fill

/-! Losing all copies of W W would allow the same reduct on every
    slot input. This only needs the data equation, even at two probes. -/
namespace FrontierResearch.OpenLabels.Retention
open T Factor Generator Slots SwapLabels Parts Wait
open PairedReturn.Marks
local infixl:70 " ·ₗ " => T.app
variable {A : Type} {m n : T A} {U C a b X Y : Closed}

theorem sameOrCore (k : Match m n) : m = n ∨ Part (w ·ₗ w) m := by
  induction k with
  | v => exact .inl rfl
  | ap _ _ l r =>
    rcases l with rfl | h
    · rcases r with rfl | g
      · exact .inl rfl
      · exact .inr (.right g)
    · exact .inr (.left h)
  | abs _ ih => exact ih.imp (congrArg lam) Part.under
  | mark l => exact .inr (hasCore l)

theorem transfer (r : Red X Y) {Z : Closed} (k : Match X Z) :
    Red Z Y ∨ Part (w ·ₗ w) Y := by
  obtain ⟨v,p,q⟩ := k.red r
  rcases sameOrCore q with e | h
  · exact .inl (e.symm ▸ p)
  · exact .inr h

theorem compare (U a b : Closed) : Match (U ·ₗ enc a b) (U ·ₗ enc I I) :=
  .ap (.refl _) (.mark (.raw _ _) (.raw _ _) (.inr ⟨rfl,rfl⟩))

theorem changeInput (r : Red (U ·ₗ enc a b) X) (c d : Closed) :
    Red (U ·ₗ enc c d) X ∨ Part (w ·ₗ w) X := by
  rcases transfer r (compare U a b) with q | q
  · exact transfer q (compare U c d).symm
  · exact .inr q

def Returns (U C : Closed) (u v : Closed) :=
  Beta (U ·ₗ enc (label C u v) (label C v u)) (label C u v)

theorem persists (k : Realizes 1 C)
    (d : Returns U C (witness 0) (witness 0))
    (e : Returns U C (witness 0) (witness 1))
    (r : Red (U ·ₗ enc a b) X) : Part (w ·ₗ w) X := by
  let i := witness 0
  let j := witness 1
  rcases changeInput r (label C i i) (label C i i) with p | h
  · rcases changeInput r (label C i j) (label C j i) with q | h
    · have f : Beta (rep C (0 : Fin 2)) X := d.symm.trans p.sound
      have g : Beta (rep C (1 : Fin 2)) X := e.symm.trans q.sound
      exact ((by decide : (0 : Fin 2) ≠ 1) (distinct k (f.trans g.symm))).elim
    · exact h
  · exact h

theorem noNormal (k : Realizes 1 C) (d : ∀ u v, Returns U C u v)
    (e : Beta (label C a b) X) : normal X ≠ true := by
  intro h
  obtain ⟨_,r,v⟩ := churchRosser.mp ((d a b).trans e)
  cases Rigid.eq (normalRigid h) v
  have f := normalPart (persists k (d _ _) (d _ _) r) h
  cases f

theorem noSelector {F z : Closed} {n : Nat → Closed} {i : Nat}
    (k : Realizes 1 C) (d : ∀ u v, Returns U C u v)
    (c : Continues F n) (q : normal z = true) :
    ¬ Beta (label C a b) (state F (n i) ·ₗ z) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp ((d a b).trans e)
  obtain ⟨_,t,h⟩ := erase c q r
  exact h (persists k (d _ _) (d _ _) (l.trans t))

end FrontierResearch.OpenLabels.Retention
