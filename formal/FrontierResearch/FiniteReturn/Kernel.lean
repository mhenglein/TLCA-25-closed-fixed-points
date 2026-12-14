import FrontierResearch.FiniteReturn.Descent

/-! The precise extra kernel of the loop rows. In the positive direction
the very loop being attached supplies the collision in ordinary beta. -/
namespace FrontierResearch.FiniteReturn.Kernel
open T Slots Stages LiteralReturn Table SwapLabels
open Injective (box)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {r : Rows} {i : Nat} {u v x y m n X : Closed}

def Both (r : Rows) : Rows := fun i u v => r i u v ∨ r i v u

def Compatible (r : Rows) :=
  ∀ {i u v x y}, r i u v → r i x y → PairRel 1 u v x y

def Symmetric (r : Rows) := ∀ {i u v}, r i u v → PairRel 1 u v v u

structure Has (c : Data) (r : Rows) : Prop where
  covers : Covers c
  pos : ∀ {i u v}, r i u v → Link c (box (escape c i) (witness 1)) (raw u v)
  neg : ∀ {i u v}, r i u v → Link c (box (escape c i) (witness 2)) (raw v u)

inductive Joined (r : Rows) : Rel where
  | base {u v x y : Closed} : PairRel 1 u v x y → Joined r u v x y
  | row {i : Nat} {u v : Closed} : r i u v → Joined r u v v u
  | symm {u v x y : Closed} : Joined r u v x y → Joined r x y u v
  | trans {u v x y m n : Closed} : Joined r u v x y → Joined r x y m n → Joined r u v m n

theorem reverse (h : Joined r u v x y) : Joined r v u y x := by
  induction h with
  | base e => exact .base (pairRelReverse e)
  | row a => exact .symm (.row a)
  | symm _ ih => exact .symm ih
  | trans _ _ l k => exact .trans l k

theorem respects (h : Compatible r) : Respects (Both r) (Joined r) := by
  refine ⟨Joined.base,Joined.symm,Joined.trans,reverse,?_⟩
  intro i u v x y p q
  rcases p with p|p <;> rcases q with q|q
  · exact .base (h p q)
  · exact .trans (.base (h p q)) (.row q)
  · exact .trans (.symm (.row p)) (.base (h p q))
  · exact .base (pairRelReverse (h p q))

theorem answers (w : Has c r) (p : r i u v) :
    Beta (op c 1 ·ₗ escape c i) (label (op c 0) u v) ∧
    Beta (op c 2 ·ₗ escape c i) (label (op c 0) v u) :=
  ⟨(applyOp _ _ _).trans ((linked (w.pos p)).trans (labels c _ _).symm),
   (applyOp _ _ _).trans ((linked (w.neg p)).trans (labels c _ _).symm)⟩

/-- For a fixed input, finding a pair is stronger than one would need
to test for membership in the data. Both data presentations follow. -/
theorem forced (g : Covers c) (f : Fixed (candidate c) X)
    (l : Beta (op c 1 ·ₗ X) (label (op c 0) u v))
    (k : Beta (op c 2 ·ₗ X) (label (op c 0) v u)) :
    Beta X (Projection.out (op c 0) u v) ∧ Beta X (Projection.out (op c 0) v u) ∧
    Beta (label (op c 0) u v) (label (op c 0) v u) := by
  have d : Beta X (Projection.out (op c 0) v u) :=
    f.symm.trans ((candidateApply _ _).trans
      (encCongr ((applyOp _ _ _).symm.trans k) ((applyOp _ _ _).symm.trans l)))
  have a := (Beta.app (Beta.refl (m := op c 1)) d).trans (dataEquations g v u).1
  have e := l.symm.trans a
  exact ⟨d.trans (encCongr e.symm e),d,e⟩

theorem hit (w : Has c r) (p : r i u v) :
    Beta (escape c i) (Projection.out (op c 0) u v) ∧
    Beta (escape c i) (Projection.out (op c 0) v u) ∧
    Beta (label (op c 0) u v) (label (op c 0) v u) :=
  forced w.covers (fixedEscape c i) (answers w p).1 (answers w p).2

theorem sound (w : Has c r) (t : Joined r u v x y) :
    Beta (label (op c 0) u v) (label (op c 0) x y) := by
  induction t with
  | base e => exact (labels c _ _).trans ((preserves w.covers e).trans (labels c _ _).symm)
  | row p => exact (hit w p).2.2
  | symm _ ih => exact ih.symm
  | trans _ _ l k => exact l.trans k

theorem kernel (s : ListData c (Both r)) (w : Has c r) (h : Compatible r) :
    Beta (label (op c 0) u v) (label (op c 0) x y) ↔ Joined r u v x y :=
  ⟨Descent.reflects s (respects h),sound w⟩

theorem exactIff (s : ListData c (Both r)) (w : Has c r) (h : Compatible r) :
    Realizes 1 (op c 0) ↔ Symmetric r := by
  constructor
  · exact fun z _ _ _ p => (z _ _ _ _).mp (hit w p).2.2
  intro z u v x y
  rw [kernel s w h]
  refine ⟨?_,Joined.base⟩
  intro t
  induction t with
  | base e => exact e
  | row p => exact z p
  | symm _ ih => exact flipE ih
  | trans _ _ l k => exact transE l k

theorem countOnData (s : ListData c (Both r)) (w : Has c r)
    (h : Compatible r) (z : Symmetric r) :
    Projection.Exactly (fun X => Projection.InRange (op c 0) X ∧ Fixed (candidate c) X) 2 := by
  obtain ⟨f,m,k⟩ := Projection.restricted ((exactIff s w h).mpr z)
  refine ⟨f,m,fun X => Iff.trans ?_ (k X)⟩
  exact ⟨fun ⟨a,p⟩ => ⟨a,(onData w.covers a).symm.trans p⟩,
    fun ⟨a,p⟩ => ⟨a,(onData w.covers a).trans p⟩⟩

end FrontierResearch.FiniteReturn.Kernel
