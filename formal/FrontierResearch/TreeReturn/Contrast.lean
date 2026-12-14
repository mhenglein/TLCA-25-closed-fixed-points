import FrontierResearch.TreeReturn.Criterion

/-! A stronger test is available for a specially constructed algorithm
    on codes. It rules out agreement with any one closed map twice. -/
namespace FrontierResearch.TreeReturn.Contrast
open T Factor Slots Projection SwapLabels RawChange.Ground Codes Diagram Tests Criterion
local infixl:70 " ·ₗ " => T.app

variable {C U : Closed} {x t : Seq} {s : State} {i j n : Nat}

def preset (C : Closed) (t : Seq) (k : Nat) := parent C k (mark id t k) I I

/-- A finite activation for the control. No conditions on s. -/
theorem assign (k : Realizes 1 C)
    (h : ∀ i, i ≤ 2*n → Beta (x i) (preset C t (s i))) :
    OnLabels n C x s (BaseTest n x s t) := by
  have idx (i : Nat) (f : i ≤ 2*n) : Beta (see (x i)) (mark id t (s i)) :=
    (visible betaTheory (h i f)).trans (value _ _ _ _ _)
  have sep (i j : Nat) (f : i ≤ 2*n) (e : Beta (x i) (witness j)) : False :=
    notWitness _ _ _ _ _ j ((h i f).symm.trans e)
  have onA : OnAtoms n x s Passive := by
    rintro (i|i) (j|j) f g e
    · have u := (Beta.app (idx i f) .refl).trans (Injective.fstBox _ _)
      have v := (Beta.app (idx j g) .refl).trans (Injective.fstBox _ _)
      exact congrArg Sum.inl (apart ((generated _).apply
        (visible (generated _) e) (hold (generated _) K)) u v)
    · exact (sep i j f (exactWitness e)).elim
    · exact (sep j i g (exactWitness e.flip)).elim
    · exact congrArg Sum.inr (separate e)
  intro a b c d p q u v e
  apply reflect k onA a b c d p q u v
  refine least betaTheory ?_ e
  rintro _ _ (⟨i,j,hi,hj,r,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩)
  · have w := h i hi
    rw [r] at w
    exact w.trans (h j hj).symm
  · exact idx i hi

def Free (C : Closed) (x : Seq) :=
  ∀ n s t, OnLabels n C x s (BaseTest n x s t)

theorem allEq (k : Realizes 1 C) (h : Free C x) (s : State) :
    LabelEq C x s (Add s x) := by
  intro a b c d
  constructor
  · intro e
    obtain ⟨n,w,f⟩ := cut (includeEqns Beta x e) (bound a + bound b + bound c + bound d)
    apply h n s x a b c d (inside (by omega)) (inside (by omega)) (inside (by omega))
      (inside (by omega))
    exact least (generated _) (fun g => g.elim Gen.base Gen.add) f
  · exact labelForward k

def join (i j k : Nat) := if k = j then i else k
def near (i : Nat) (b : Bool) := if b then r i else l i
def reply (C : Closed) (x : Seq) (i : Nat) (b : Bool) :=
  label C (x (near i b)) (x (near i (!b)))

theorem farther {u v : Bool} (ij : i < j) :
    ¬ E (join i j) (.inl (near i u)) (.inl (near i (!u)))
       (.inl (near j v)) (.inl (near j (!v))) := by
  intro h
  rcases h with p|p|⟨p,_⟩
  · have q := Sum.inl.inj p.1
    cases u <;> cases v <;> simp only [near, join, l, r, Bool.false_eq_true, ↓reduceIte] at q <;>
      (split at q <;> split at q <;> omega)
  · have q := Sum.inl.inj p.2
    cases v <;> simp only [near, join, l, r, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] at q <;> split at q <;> split at q <;> omega
  · rcases p with q|q <;> cases q.1

theorem different (k : Realizes 1 C) (h : Free C x) (ij : i < j) (u v : Bool) :
    ¬ Add (join i j) x (reply C x i u) (reply C x j v) := by
  intro e
  exact farther (u := u) (v := v) ij
    ((allEq k h (join i j) (.inl (near i u)) (.inl (near i (!u)))
      (.inl (near j v)) (.inl (near j (!v)))).mp e)

theorem once (k : Realizes 1 C) (h : Free C x) {u v : Bool}
    (g : Beta (U ·ₗ x i) (reply C x i u)) (f : Beta (U ·ₗ x j) (reply C x j v)) : i = j := by
  rcases Nat.lt_trichotomy i j with b|b|b
  · have e : Add (join i j) x (x i) (x j) :=
      .add ⟨i,j,by simp [join,Nat.ne_of_lt b],rfl,rfl⟩
    exact (different k h b u v (along (generated _) (context (generated _) U e) g f)).elim
  · exact b
  · have e : Add (join j i) x (x j) (x i) :=
      .add ⟨j,i,by simp [join,Nat.ne_of_lt b],rfl,rfl⟩
    exact (different k h b v u (along (generated _) (context (generated _) U e) f g)).elim

def side (i : Nat) := if i = 0 then 1 else i%2

theorem sides (i : Nat) : side (l i) = 1 ∧ side (r i) = 0 := by
  unfold side l r
  constructor <;> split <;> omega

theorem positive (k : Realizes 1 C) (h : Avoid C x) (step : ∀ i, Step C x (fun _ => U) i) :
    Add side x (x 0) (x 1) ∧ LabelEq C x side (Add side x) := by
  exact ⟨.add ⟨0,1,by decide,rfl,rfl⟩,
    (criterion k h step (s := side) (by intro i; rw [(sides i).1,(sides i).2]; decide)).mpr
      (by intro i j _; rw [(sides i).1,(sides j).1,(sides i).2,(sides j).2]; exact ⟨rfl,rfl⟩)⟩

theorem negative (k : Realizes 1 C) (h : Avoid C x) (step : ∀ i, Step C x (fun _ => U) i) :
    Add (join 0 1) x (x 0) (x 1) ∧ ¬ LabelEq C x (join 0 1) (Add (join 0 1) x) := by
  have s : Split (join 0 1) := by intro i; unfold join l r; split <;> split <;> omega
  refine ⟨.add ⟨0,1,rfl,rfl,rfl⟩,fun f => ?_⟩
  have b := ((criterion k h step s).mp f 0 1 rfl).2
  exact absurd b (by decide)

end FrontierResearch.TreeReturn.Contrast
