import FrontierResearch.FiniteReturn.Budget

/-! Read a pair at a directed comparison of two literal classifiers.
The active end can be an arbitrary program. Only reductions reaching
an actual pair require a source. -/
namespace FrontierResearch.DiagonalTest.Steps
open T Stages Directed.Budget Directed.Project LiteralReturn
open Injective (box boxCongr)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {c : Data} {i : Nat} {x y u v m : Closed} {S : Closed → Prop}

def cell (c : Data) (x y : Closed) := J c (box x y)

theorem congr (c : Data) (p : Beta x u) (q : Beta y v) :
    Beta (cell c x y) (cell c u v) := by
  have a : Beta (classifier c ·ₗ box x y) (cell c x y) := .root
  exact a.symm.trans ((Beta.app .refl (boxCongr p q)).trans .root)

/-- When a printed program exposes a pair, both entries must be
reducts of a single term in S. -/
def Prints (c : Data) (S : Closed → Prop) : Prop :=
  ∀ {M : Closed}, End c M → ∀ {a b}, Red M (box a b) →
    ∃ z, S z ∧ Red z a ∧ Red z b

theorem endPair (e : Prints c S) (w : End c m) (h : Compare i (box x y) m) :
    ∃ z, S z ∧ Compare i x z ∧ Compare i y z := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,_,rfl,a,b⟩ := FiniteReturn.Budget.boxes l
  obtain ⟨_,s,d,f⟩ := e w r
  exact ⟨_,s,⟨_,a,d⟩,⟨_,b,f⟩⟩

theorem read (e : Prints c S) (h : Compare i (cell c x y) (cell c u v)) :
    (Compare i x u ∧ Compare i y v) ∨ ∃ z, S z ∧ Compare i x z ∧ Compare i y z := by
  obtain ⟨M,src,q⟩ := project h
  rcases src with rfl | w
  · obtain ⟨_,l,r⟩ := q
    obtain ⟨_,_,rfl,a,b⟩ := FiniteReturn.Budget.boxes l
    obtain ⟨_,_,eq,d,f⟩ := boxRed r
    obtain ⟨rfl,rfl⟩ := separateBox eq
    exact .inl ⟨⟨_,a,d⟩,⟨_,b,f⟩⟩
  · exact .inr (endPair e w q)

theorem split (e : Prints c S) (h : Beta (cell c x y) (cell c u v)) :
    (Beta x u ∧ Beta y v) ∨ Beta x y := by
  obtain ⟨_,q⟩ := compareIff.mp h
  rcases read e q with ⟨a,b⟩|⟨_,_,a,b⟩
  · exact .inl ⟨a.sound,b.sound⟩
  · exact .inr (a.sound.trans b.sound.symm)

theorem off (e : Prints c S) (h : Beta (cell c x y) (cell c u v))
    (p : ¬ Beta x y) : Beta x u ∧ Beta y v :=
  (split e h).resolve_right p

theorem reverse (e : Prints c S) :
    Beta (cell c x y) (cell c y x) ↔ Beta x y :=
  ⟨fun h => (split e h).elim And.left id, fun h => congr c h h.symm⟩

end FrontierResearch.DiagonalTest.Steps
