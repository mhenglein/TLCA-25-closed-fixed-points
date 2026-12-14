import FrontierResearch.TreeReturn.Diagram

/-! Two finite tests, one allowing all slot equations, one preserving
    the kernel on pairs of vertices and witnesses. Failure of either
    test after activation is impossible. -/
namespace FrontierResearch.TreeReturn.Tests
open T Factor Slots Projection SwapLabels RawChange.Ground Codes Diagram
open Injective (box fst fstBox)
local infixl:70 " ·ₗ " => T.app

abbrev State := Nat → Nat
abbrev A := Sum Nat Nat
def raw (x : Seq) : A → Closed
  | .inl i => x i
  | .inr j => witness j

def name (s : State) : A → A
  | .inl i => .inl (s i)
  | .inr j => .inr j

def small (n : Nat) : A → Prop
  | .inl i => i ≤ 2*n
  | .inr _ => True

def selected (s : State) (a b : A) : Prop :=
  (name s a = .inr 0 ∧ name s b = .inr 1) ∨ (name s a = .inr 1 ∧ name s b = .inr 0)

def E (s : State) (a b c d : A) : Prop :=
  (name s a = name s c ∧ name s b = name s d) ∨
  (name s a = name s b ∧ name s c = name s d) ∨ (selected s a b ∧ selected s c d)

def mark (s : State) (t : Seq) (i : Nat) := box (witness (s i)) (t i)

def impose (n : Nat) (x : Seq) (s : State) (t : Seq) (a b : Closed) : Prop :=
  (∃ i j, i ≤ 2*n ∧ j ≤ 2*n ∧ s i = s j ∧ a = x i ∧ b = x j) ∨
  (∃ i, i ≤ 2*n ∧ a = see (x i) ∧ b = mark id t (s i))

abbrev BaseTest (n : Nat) (x : Seq) (s : State) (t : Seq) := Gen (impose n x s t)
abbrev SlotTest (n : Nat) (x : Seq) (s : State) (t : Seq) :=
  Gen (fun a b => AnySlot a b ∨ impose n x s t a b)

def OnAtoms (n : Nat) (x : Seq) (s : State) (h : Rel) :=
  ∀ a b, small n a → small n b → h (raw x a) (raw x b) → name s a = name s b

def OnLabels (n : Nat) (C : Closed) (x : Seq) (s : State) (h : Rel) :=
  ∀ a b c d, small n a → small n b → small n c → small n d →
    h (label C (raw x a) (raw x b)) (label C (raw x c) (raw x d)) → E s a b c d

variable {n i j : Nat} {C U : Closed} {x b t : Seq} {s : State}

theorem apart {a c : Closed} (h : Passive a c) (y : Beta a (witness i))
    (z : Beta c (witness j)) : i = j :=
  separate (along (generated _) h y z)

theorem noIndex (p : Table n s C b t) (e : ∀ i, i ≤ 2*n → Beta (x i) (b i))
    (h : i ≤ 2*n) (j : Nat) : ¬ Passive (x i) (witness j) := by
  obtain ⟨a,d,u⟩ := p.shapes i h
  exact fun f => notWitness _ _ _ _ _ _ ((u.symm.trans (e i h).symm).trans (exactWitness f))

theorem atoms (p : Table n s C b (mark id t)) (e : ∀ i, i ≤ 2*n → Beta (x i) (b i)) :
    OnAtoms n x s Passive := by
  rintro (i|i) (j|j) f g h
  · have a := visible (generated _) h
    have u := (Beta.app (readback p f (e i f)) .refl).trans (fstBox _ _)
    have v := (Beta.app (readback p g (e j g)) .refl).trans (fstBox _ _)
    exact congrArg Sum.inl (apart ((generated _).apply a (hold (generated _) K)) u v)
  · exact (noIndex p e f j h).elim
  · exact (noIndex p e g i (Gen.flip h)).elim
  · exact congrArg Sum.inr (separate h)

theorem soft (first : ∀ a b, Beta (U ·ₗ out C a b) (label C a b))
    (p : Table n id C b (mark s (fun i => t (s i))))
    (e : ∀ i, i ≤ 2*n → Beta (x i) (b i)) : OnAtoms n x s (SlotTest n x s t) := by
  have inc {a d : Closed} (h : SlotTest n x s t a d) : Passive a d := by
    refine least (generated _) ?_ h
    rintro _ _ (u|⟨i,j,f,g,q,rfl,rfl⟩|⟨i,f,rfl,rfl⟩)
    · exact .add u
    · apply (Diagram.compare first p f g (e i f) (e j g)).mpr
      simp only [id, mark, q]
      exact hold (generated _) _
    · have obs := readback p f (e i f)
      exact .base obs
  rintro (i|i) (j|j) f g h
  · have a := visible (generated _) (inc h)
    have u := (Beta.app (readback p f (e i f)) .refl).trans (fstBox _ _)
    have v := (Beta.app (readback p g (e j g)) .refl).trans (fstBox _ _)
    exact congrArg Sum.inl (apart ((generated _).apply a (hold (generated _) K)) u v)
  · exact (noIndex p e f j (inc h)).elim
  · exact (noIndex p e g i (inc h).flip).elim
  · exact congrArg Sum.inr (separate (inc h))

theorem reflect (k : Realizes 1 C) (h : OnAtoms n x s Passive) :
    OnLabels n C x s Beta := by
  intro a d f g p q w z e
  have sp {i : Fin 1} {u v : A} (u' : small n u) (v' : small n v)
      (t' : SwapPair i (raw x u) (raw x v)) : selected s u v := by
    have eq : i = 0 := Fin.ext (by omega)
    subst i
    rcases t' with y|y
    · exact .inl ⟨h u (.inr 0) u' trivial (.base y.1), h v (.inr 1) v' trivial (.base y.2)⟩
    · exact .inr ⟨h u (.inr 1) u' trivial (.base y.1), h v (.inr 0) v' trivial (.base y.2)⟩
  rcases (k _ _ _ _).mp e with z'|z'|⟨_,j',i'⟩
  · exact .inl ⟨h _ _ p w (.base z'.1),h _ _ q z (.base z'.2)⟩
  · exact .inr (.inl ⟨h _ _ p q (.base z'.1),h _ _ w z (.base z'.2)⟩)
  · exact .inr (.inr ⟨sp p q j',sp w z i'⟩)

theorem hard (k : Realizes 1 C) (p : Table n s C b (mark id t))
    (e : ∀ i, i ≤ 2*n → Beta (x i) (b i)) : OnLabels n C x s (BaseTest n x s t) := by
  intro a d f g u v w z h
  apply reflect k (atoms p e) a d f g u v w z
  refine least betaTheory ?_ h
  rintro _ _ (⟨i,j,hi,hj,eq,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩)
  · exact (Diagram.distinct p hi hj (e i hi) (e j hj)).mpr eq
  · exact readback p hi (e i hi)

end FrontierResearch.TreeReturn.Tests
