import FrontierResearch.TreeReturn.Tests

/-! The infinitary consequence of avoiding the two finite tests.
    No computability or decidability of the sought partition is required. -/
namespace FrontierResearch.TreeReturn.Criterion
open T Slots Projection SwapLabels RawChange.Ground Codes Diagram Tests
local infixl:70 " ·ₗ " => T.app

def Split (s : State) := ∀ i, s (l i) ≠ s (r i)
def Stable (s : State) :=
  ∀ i j, s i = s j → s (l i) = s (l j) ∧ s (r i) = s (r j)

/-- Avoidance of the two finite defects. Existence for late roots uses
    the ordinary self-reference argument in the accompanying note. -/
structure Avoid (C : Closed) (x : Seq) : Prop where
  atoms : ∀ n s t, OnAtoms n x s (SlotTest n x s t)
  pairs : ∀ n s t, Split s → Stable s → OnLabels n C x s (BaseTest n x s t)

def Eqns (s : State) (x : Seq) (a b : Closed) :=
  ∃ i j, s i = s j ∧ a = x i ∧ b = x j

abbrev Add (s : State) (x : Seq) := Gen (Eqns s x)
abbrev With (R : Rel) (s : State) (x t : Seq) :=
  Gen (fun a b => R a b ∨ ∃ n, impose n x s t a b)

def LabelEq (C : Closed) (x : Seq) (s : State) (R : Rel) :=
  ∀ a b c d, R (label C (raw x a) (raw x b)) (label C (raw x c) (raw x d)) ↔ E s a b c d

variable {n m : Nat} {C U : Closed} {x t : Seq} {s : State} {R : Rel}

theorem larger (h : n ≤ m) {a b : Closed} (e : impose n x s t a b) : impose m x s t a b := by
  rcases e with ⟨i,j,p,q,w,u,v⟩|⟨i,p,u,v⟩
  · exact .inl ⟨i,j,by omega,by omega,w,u,v⟩
  · exact .inr ⟨i,by omega,u,v⟩

theorem cut {a b : Closed} (e : With R s x t a b) (k : Nat) :
    ∃ n, k ≤ n ∧ Gen (fun u v => R u v ∨ impose n x s t u v) a b := by
  let P (i : Nat) (q : Rel) := ∀ u v, R u v ∨ impose i x s t u v → q u v
  obtain ⟨j,h⟩ := EquationStreams.finiteUse e P (by
    rintro u v (g|⟨i,g⟩)
    · exact ⟨0,fun _ _ p => p _ _ (.inl g)⟩
    · exact ⟨i,fun _ _ p => p _ _ (.inr g)⟩)
  refine ⟨k+j,by omega,h _ (generated _) ?_⟩
  rintro i w u v (g|g)
  · exact .add (.inl g)
  · exact .add (.inr (larger (by omega : i ≤ k+j) g))

def bound : A → Nat
  | .inl i => i
  | .inr _ => 0

theorem inside {a : A} (h : bound a ≤ n) : small n a := by
  cases a with
  | inl i => unfold bound at h; exact Nat.le_trans h (by omega : n ≤ 2*n)
  | inr => trivial

theorem includeEqns (R : Rel) (t : Seq) {a b : Closed} (e : Add s x a b) :
    With R s x t a b := by
  refine least (generated _) ?_ e
  rintro _ _ ⟨i,j,f,rfl,rfl⟩
  exact .add (.inr ⟨i+j,.inl ⟨i,j,by omega,by omega,f,rfl,rfl⟩⟩)

theorem rawForward {a b : A} (h : name s a = name s b) : Add s x (raw x a) (raw x b) := by
  cases a <;> cases b <;> simp only [name,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
  · exact .add ⟨_,_,h,rfl,rfl⟩
  · rw [h]; exact .base .refl

theorem atoms (h : Avoid C x) (s : State) (t : Seq) (a b : A) :
    With AnySlot s x t (raw x a) (raw x b) ↔ name s a = name s b := by
  constructor
  · intro e
    obtain ⟨n,w,f⟩ := cut e (bound a + bound b)
    exact h.atoms n s t a b (inside (by omega)) (inside (by omega)) f
  · intro e; exact includeEqns _ _ (rawForward e)

theorem plain (h : Avoid C x) (s : State) (a b : A) :
    Add s x (raw x a) (raw x b) ↔ name s a = name s b :=
  ⟨fun e => (atoms h s x a b).mp (includeEqns _ _ e),rawForward⟩

theorem labelForward (k : Realizes 1 C) {a b c d : A} (e : E s a b c d) :
    Add s x (label C (raw x a) (raw x b)) (label C (raw x c) (raw x d)) := by
  rcases e with p|p|⟨p,q⟩
  · exact labels (generated _) (rawForward p.1) (rawForward p.2)
  · exact .chain (labels (generated _) (rawForward p.1) (.base .refl))
      (.chain (.base ((k _ _ _ _).mpr (.inr (.inl ⟨.refl,.refl⟩))))
        (labels (generated _) (.base .refl) (rawForward p.2)))
  · have sel {i j : A} (u : selected s i j) : SwapPair (0 : Fin 1) (raw x i) (raw x j) := by
      cases i <;> cases j <;> simp only [selected,name,reduceCtorEq,Sum.inr.injEq,
        and_false,false_and,or_self] at u
      · rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl ⟨.refl,.refl⟩
        · exact .inr ⟨.refl,.refl⟩
    exact .base ((k _ _ _ _).mpr (.inr (.inr ⟨0,sel p,sel q⟩)))

theorem preserve (k : Realizes 1 C) (h : Avoid C x) (a : Split s) (b : Stable s) (t : Seq) :
    LabelEq C x s (With Beta s x t) := by
  intro i j u v
  constructor
  · intro e
    obtain ⟨n,w,f⟩ := cut e (bound i + bound j + bound u + bound v)
    apply h.pairs n s t a b i j u v (inside (by omega)) (inside (by omega))
      (inside (by omega)) (inside (by omega))
    exact least (generated _) (fun g => g.elim Gen.base Gen.add) f
  · exact fun e => includeEqns _ _ (labelForward k e)

theorem forced (step : ∀ i, Step C x (fun _ => U) i)
    (theory : Theory R) {i j : Nat} (e : R (x i) (x j)) :
    R (label C (x (l i)) (x (r i))) (label C (x (l j)) (x (r j))) := by
  have z : R (probe (x i)) (probe (x j)) :=
    slots theory (theory.apply e (hold theory _)) (theory.apply e (hold theory _))
  exact along theory (context theory U z) (step i) (step j)

theorem necessary (step : ∀ i, Step C x (fun _ => U) i)
    (a : Split s) (k : Theory R) (inc : ∀ i j, s i = s j → R (x i) (x j))
    (e : LabelEq C x s R) : Stable s := by
  intro i j p
  have q := (e (.inl (l i)) (.inl (r i)) (.inl (l j)) (.inl (r j))).mp
    (forced step k (inc i j p))
  rcases q with h|h|⟨h,_⟩
  · exact ⟨Sum.inl.inj h.1,Sum.inl.inj h.2⟩
  · exact (a i (Sum.inl.inj h.1)).elim
  · rcases h with z|z <;> cases z.1

theorem criterion (k : Realizes 1 C) (h : Avoid C x)
    (step : ∀ i, Step C x (fun _ => U) i) (a : Split s) :
    LabelEq C x s (Add s x) ↔ Stable s := by
  constructor
  · exact necessary step a (generated _) (fun i j e => .add ⟨i,j,e,rfl,rfl⟩)
  · intro b i j u v
    exact ⟨fun e => (preserve k h a b x i j u v).mp (includeEqns _ _ e), labelForward k⟩

end FrontierResearch.TreeReturn.Criterion
