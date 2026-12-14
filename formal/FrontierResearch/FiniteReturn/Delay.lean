import FrontierResearch.FiniteReturn.Budget

/-! Delay a fixed point by more than the cost of every permitted
right competitor. A data slot and a call slot are read differently. -/
namespace FrontierResearch.FiniteReturn.Delay
open T Stages Slots LiteralReturn Directed.Budget
open FrontierResearch.FiniteReturn.Budget (Reads readCall readData)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {X Y P : Closed} {i b : Nat} {B : Closed → Prop}

def functor (c : Data) := lam (payload c)
def fresh (c : Data) (b : Nat) := Directed.Delay.point (b+4) (functor c)

theorem reduce (c : Data) (X : Closed) :
    Red (functor c ·ₗ X) (LiteralReturn.next c X) := by
  rw [← plugPayload]
  exact Generator.fire

theorem fixed (c : Data) (b : Nat) : Fixed (candidate c) (fresh c b) :=
  (candidateApply _ _).trans
    ((reduce c _).sound.symm.trans (Directed.Delay.fixed _ _))

theorem head (a d : Closed) :
    ∃ u, Rounds 3 (enc a d) (lam u) := by
  refine ⟨_,.more (.app (.app (.root (.refl _) (.refl _)) (.refl _)) (.refl _))
    (.more (.app (.root (.refl _) (.refl _)) (.refl _))
      (.more (.root (.refl _) (.refl _)) .done))⟩

theorem pay {a d : Closed} (p : Compare (i+b) (fresh c b) (enc a d)) :
    ∃ j, j < i ∧ Compare j (LiteralReturn.next c (fresh c b)) (enc a d) := by
  obtain ⟨u,h⟩ := head a d
  have r : Compare 3 (enc a d) (lam u) := ⟨_,h,.refl⟩
  obtain ⟨_,l,z⟩ := p.right r
  obtain ⟨_,rfl,_⟩ := Shorten.binder z
  obtain ⟨j,e,t⟩ := Directed.Delay.spent l
  have m : Red _ (LiteralReturn.next c (fresh c b)) :=
    (Directed.Delay.restart (b+4) (functor c)).trans (reduce c _)
  exact ⟨j,by omega,Compare.left ⟨_,t,(erase h).trans z⟩ m⟩

inductive Target (c : Data) (B : Closed → Prop) : Closed → Prop where
  | data (u v : Closed) : Target c B (dataAt c u v)
  | call {Z : Closed} : B Z → Target c B (LiteralReturn.next c Z)

/-- Competitors include literal data, but only the exposed inputs of
one kind of list entry are required. They can be arbitrary closed terms. -/
structure Cover (c : Data) (B : Closed → Prop) (b : Nat) : Prop where
  reads : Reads c 2 B
  data : ∀ u v, B (dataAt c u v)
  step : ∀ Y, B Y → Fixed (candidate c) Y →
    ∃ Z, Target c B Z ∧ Compare b Y Z

theorem smaller (s : Cover c B b) (y : B Y)
    (p : Compare i (fresh c b) Y) :
    ∃ j Z, j < i ∧ B Z ∧ Compare j (fresh c b) Z := by
  have g := Payload.fixedOfBeta (fixed c b) p.sound
  obtain ⟨_,d,q⟩ := s.step Y y g
  cases d with
  | data u v =>
    obtain ⟨j,l,t⟩ := pay (p.right q)
    obtain ⟨_,m,w⟩ := readData s.reads (by decide) (Budget.slots t).1
    exact ⟨_,_,l,m,w⟩
  | call k =>
    obtain ⟨j,l,t⟩ := pay (p.right q)
    obtain ⟨_,m,w⟩ := readCall s.reads k (Budget.slots t).1
    exact ⟨_,_,l,m,w⟩

theorem avoid (s : Cover c B b) {i : Nat} {Y : Closed} (y : B Y) (p : Compare i (fresh c b) Y) : False := by
  obtain ⟨_,_,lt,d,q⟩ := smaller s y p
  exact avoid s d q
termination_by i

theorem outside (s : Cover c B b) (y : B Y) : ¬ Beta (fresh c b) Y := by
  intro e
  obtain ⟨_,p⟩ := compareIff.mp e
  exact avoid s y p

theorem offData (s : Cover c B b) : ¬ Projection.InRange (op c 0) (fresh c b) := by
  intro h
  obtain ⟨u,v,t⟩ := Projection.rangeIff.mp h
  exact outside s (s.data u v) (t.trans (outs c u v))

theorem noSecondLabel (s : Cover c B b) {u v : Closed} :
    ¬ Beta (op c 2 ·ₗ fresh c b) (SwapLabels.label (op c 0) u v) := by
  intro h
  have z := (applyOp c 2 _).symm.trans (h.trans (labels c _ _))
  obtain ⟨_,t⟩ := compareIff.mp z
  obtain ⟨_,y,w⟩ := readData s.reads (by decide) t
  exact avoid s y w

theorem noRange (s : Cover c B b) :
    ¬ ∃ u v, Beta (op c 1 ·ₗ fresh c b) (SwapLabels.label (op c 0) u v) ∧
      Beta (op c 2 ·ₗ fresh c b) (SwapLabels.label (op c 0) v u) := by
  rintro ⟨u,v,g,h⟩
  have a := (fixed c b).symm.trans (candidateApply _ _)
  exact offData s (Projection.rangeIff.mpr ⟨v,u,a.trans
    (encCongr ((applyOp c 2 _).symm.trans h) ((applyOp c 1 _).symm.trans g))⟩)

end FrontierResearch.FiniteReturn.Delay
