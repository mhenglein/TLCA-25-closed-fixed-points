import FrontierResearch.DiagonalTest.Compare
import FrontierResearch.DiagonalTest.List

/-! Joint result from syntax and search hypotheses. The computations
on codes that provide the hypotheses are separate ordinary arguments. -/
namespace FrontierResearch.DiagonalTest.Family
open T Stages Directed.Budget Steps Stop History Distinct Build
set_option autoImplicit false
variable {c : Data} {g f : Nat → Closed} {s t a k : Closed} {h : Nat → Nat → Nat}

def L (c : Data) (g : Nat → Closed) (s t : Closed) (h : Nat → Nat → Nat) (n : Nat) :=
  slow c (g n) s t (h n)

def R (c : Data) (g : Nat → Closed) (s t : Closed) (n : Nat) :=
  fast c (g n) s t

def BudgetOrder (c : Data) (g : Nat → Closed) (s t : Closed) (h : Nat → Nat → Nat) :=
  ∀ n m, m < n → ∀ i j, j ≤ 2*i →
    ∃ b, b < h n i ∧ Directed.Budget.Compare b (L c g s t h m j)
      (cell c (L c g s t h m (j+1)) (R c g s t m (j+1)))

def Bad (X Y : Nat → Nat → Closed) :=
  ∃ n, Beta (X n 0) (Y n 0)

def Separated (X Y : Nat → Nat → Closed) (k : Closed) :=
  (∀ n i, ¬ Beta (X n i) k ∧ ¬ Beta (Y n i) k) ∧
  (∀ n i j, (Beta (X n i) (X n j) → i = j) ∧ (Beta (Y n i) (Y n j) → i = j) ∧
    ¬ Beta (X n i) (Y n j)) ∧
  ∀ n m, m < n → ∀ i j,
    ¬ Beta (X n i) (X m j) ∧ ¬ Beta (X n i) (Y m j) ∧
    ¬ Beta (Y n i) (X m j) ∧ ¬ Beta (Y n i) (Y m j)

theorem histories
    (prod : ∀ n, Generates c (g n) s t (h n)) (late : ∀ n i, i < h n i)
    (ranks : BudgetOrder c g s t h)
    (out : List.Outputs c f a) (anchor : Beta (cell c a a) k) (key : ∃ i, f i = k)
    (stop : Bad (L c g s t h) (R c g s t) →
      ∃ d : _root_.List Closed, ∀ z, z ∈ d ↔ z = a ∨ ∃ i, f i = z)
    (run : ¬ Bad (L c g s t h) (R c g s t) → ∀ z, ∃ i, Beta z (f i)) :
    (∀ x y u v, Beta (cell c x y) (cell c u v) ↔
      (Beta x u ∧ Beta y v) ∨ (Beta x y ∧ Beta u v)) ∧
    (∀ x, Beta (cell c x x) k) ∧
    (∀ n, Row c (L c g s t h n) (R c g s t n) ∧ Row c (R c g s t n) (L c g s t h n)) ∧
    Separated (L c g s t h) (R c g s t) k := by
  have p : ∀ n, Long c (L c g s t h n) (R c g s t n) :=
    fun n => longSide (prod n) (late n)
  have q : ∀ n, Short c 5 (L c g s t h n) (R c g s t n) :=
    fun n => shortSide (prod n)
  have guards : ∀ n, Guard c k (L c g s t h n) (R c g s t n) :=
    fun n => List.guard out anchor key (fun z => stop ⟨n,z⟩)
  have ok : ¬ Bad (L c g s t h) (R c g s t) := by
    rintro ⟨n,w⟩
    exact safe (p n) (q n) (guards n) w
  obtain ⟨e,z⟩ := List.full out anchor (run ok)
  have d := fun n => apart (p n) (q n) (guards n) e
  refine ⟨fun _ _ _ _ => kernel e z,z,fun n => ⟨longRow (p n),shortRow (q n)⟩,?_,?_,?_⟩
  · intro n i
    exact ⟨away e z (longRow (p n)) (d n) i,
      away e z (shortRow (q n)) (fun j w => d n j w.symm) i⟩
  · intro n i j
    exact ⟨Distinct.first e (p n) (d n),second e (p n) (q n) (d n),
      across e (p n) (d n) (q n) i j⟩
  · intro n m l
    apply Compare.disjoint e (p n) (q n) (p m) (q m) (d n) (d m)
    intro i j u
    obtain ⟨b,v,w⟩ := ranks n m l i j u
    exact ⟨b,waits (prod n) v,w⟩

end FrontierResearch.DiagonalTest.Family
