import FrontierResearch.TreeReturn.Cycles

/-! A finite prefix contains addresses 0 through 2*n. Addresses below n
    have two children. Different vertices may use different candidate maps. -/
namespace FrontierResearch.TreeReturn.Diagram
open T Factor Slots Projection SwapLabels RawChange.Ground Codes
local infixl:70 " ·ₗ " => T.app

def l (i : Nat) := 2*i + 1
def r (i : Nat) := 2*i + 2

abbrev Seq := Nat → Closed
def Step (C : Closed) (x M : Seq) (i : Nat) :=
  Beta (M i ·ₗ probe (x i)) (label C (x (l i)) (x (r i)))

def Form (C x : Closed) (i : Nat) (t : Closed) :=
  ∃ a b, Beta x (parent C i t a b)

structure Table (n : Nat) (s : Nat → Nat) (C : Closed) (b t : Seq) : Prop where
  shapes : ∀ i, i ≤ 2*n → Form C (b i) (s i) (t (s i))
  split : ∀ i, i < n → s (l i) ≠ s (r i)
  hits : ∀ i, i < n → Beta (probe (b i)) (out C (b (l i)) (b (r i)))
  repeats : ∀ i j, i ≤ 2*n → j ≤ 2*n → s i = s j → Beta (b i) (b j)

variable {n : Nat} {C U : Closed} {i j : Nat} {s : Nat → Nat} {x t b M : Seq}

theorem existsTable (C : Closed) (t : Seq) (m : Nat) (f g : Nat → Nat)
    (bd : ∀ i, i ≤ 2*n → s i < m)
    (tr : ∀ i, i < n → s (l i) = f (s i) ∧ s (r i) = g (s i))
    (ne : ∀ i, i < n → s (l i) ≠ s (r i)) :
    ∃ b, Table n s C b t := by
  obtain ⟨w,h⟩ := Cycles.solve C m t f g
  refine ⟨fun i => w (s i),fun i k => ⟨_,_,h _ (bd i k)⟩,ne,?_,?_⟩
  · intro i k
    rw [(tr i k).1,(tr i k).2]
    have e := h _ (bd i (by omega))
    exact (encCongr (Beta.app e .refl) (Beta.app e .refl)).trans (data _ _ _ _ _)
  · intro i j _ _ e
    rw [e]
    exact .refl

theorem childBounds (h : i < n) : l i ≤ 2*n ∧ r i ≤ 2*n := by
  unfold l r
  omega

theorem fromLabel (k : Realizes 1 C) (p : Table n s C b t)
    (h : i < n) (e : Beta (label C (x (l i)) (x (r i))) (label C (b (l i)) (b (r i)))) :
    Beta (x (l i)) (b (l i)) ∧ Beta (x (r i)) (b (r i)) := by
  obtain ⟨_,_,u⟩ := p.shapes _ (childBounds h).1
  obtain ⟨_,_,v⟩ := p.shapes _ (childBounds h).2
  have q := unique k (p.split i h) (e.trans (labels betaTheory u v))
  exact ⟨q.1.trans u.symm,q.2.trans v.symm⟩

def Tests (C : Closed) (M b : Seq) (i : Nat) :=
  Beta (M i ·ₗ out C (b (l i)) (b (r i))) (label C (b (l i)) (b (r i)))

theorem propagate (k : Realizes 1 C) (p : Table n s C b t)
    (h : i < n) (a : Step C x M i) (d : Tests C M b i) (e : Beta (x i) (b i)) :
    Beta (x (l i)) (b (l i)) ∧ Beta (x (r i)) (b (r i)) := by
  have u : Beta (probe (x i)) (probe (b i)) :=
    encCongr (Beta.app e .refl) (Beta.app e .refl)
  exact fromLabel k p h (a.symm.trans ((Beta.app .refl (u.trans (p.hits i h))).trans d))

theorem follow (k : Realizes 1 C) (p : Table n s C b t)
    (a : ∀ i, i < n → Step C x M i)
    (d : ∀ i, i < n → Tests C M b i) (root : Beta (x 0) (b 0)) :
    ∀ i, i ≤ 2*n → Beta (x i) (b i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    by_cases z : i = 0
    · exact z ▸ root
    let j := (i-1)/2
    have small : j < i := by unfold j; omega
    have w : j < n := by unfold j; omega
    have q := propagate k p w (a j w) (d j w) (ih j small (by omega))
    have cases' : i = l j ∨ i = r j := by unfold j l r; omega
    rcases cases' with u|u
    · rw [u]; exact q.1
    · rw [u]; exact q.2

theorem readback (p : Table n s C b t) (h : i ≤ 2*n) (e : Beta (x i) (b i)) :
    Beta (see (x i)) (t (s i)) := by
  obtain ⟨_,_,q⟩ := p.shapes i h
  exact (visible betaTheory (e.trans q)).trans (value _ _ _ _ _)

theorem compare (d : ∀ a b, Beta (U ·ₗ out C a b) (label C a b))
    (p : Table n s C b t) (hi : i ≤ 2*n) (hj : j ≤ 2*n)
    (e : Beta (x i) (b i)) (f : Beta (x j) (b j)) :
    Passive (x i) (x j) ↔ Passive (t (s i)) (t (s j)) := by
  constructor
  · intro q
    exact along (generated _) (visible (generated _) q) (readback p hi e) (readback p hj f)
  · intro q
    obtain ⟨_,_,u⟩ := p.shapes i hi
    obtain ⟨_,_,v⟩ := p.shapes j hj
    exact along (generated _) (same d q) (e.trans u).symm (f.trans v).symm

theorem distinct (p : Table n s C b t) (hi : i ≤ 2*n) (hj : j ≤ 2*n)
    (e : Beta (x i) (b i)) (f : Beta (x j) (b j)) :
    Beta (x i) (x j) ↔ s i = s j := by
  constructor
  · intro q
    obtain ⟨_,_,u⟩ := p.shapes i hi
    obtain ⟨_,_,v⟩ := p.shapes j hj
    exact address ((e.trans u).symm.trans (q.trans (f.trans v)))
  · exact fun q => e.trans ((p.repeats i j hi hj q).trans f.symm)

end FrontierResearch.TreeReturn.Diagram
