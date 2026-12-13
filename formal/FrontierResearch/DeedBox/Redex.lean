import FrontierResearch.DeedBox.Basic
import FrontierResearch.DeedBox.Collision

namespace FrontierResearch.DeedBox.Redex
open T Factor BohmSeed Recurrence FiniteIterates Collision
local infixl:70 " •ₗ " => T.app
variable {A : Type} {F H X W : Closed}

/-- Count the root contraction, if available. -/
def root (m : T A) : Nat := if absHead m then 1 else 0

def count {A : Type} : T A → Nat
  | var _ => 0
  | lam b => count b
  | app m n => root m + (count m + count n)

/-- Maximum number of pairwise disjoint redex positions. -/
def width {A : Type} : T A → Nat
  | var _ => 0
  | lam b => width b
  | app m n => max (root m) (width m + width n)

theorem widthLe (m : T A) : width m ≤ count m := by
  induction m with
  | var => exact Nat.le_refl _
  | lam _ ih => exact ih
  | app l r a b => rw [width,count]; omega

theorem clean {m : T A} (h : normal m = true) (e : Program) (i : Nat) :
    Lacks e i m := by
  induction m with
  | var => trivial
  | lam _ ih => exact ih h
  | app l r a b =>
    have miss : app l r ≠ seed e i := by
      intro q
      rw [q] at h
      simp [seed,half,normal,absHead] at h
    simp only [normal,Bool.and_eq_true] at h
    exact ⟨miss,a h.1.2,b h.2⟩

/-- Cover the indices of every literal seed, not just residual marks.
    A seed is a redex with normal children, so stop at its root. -/
theorem cover (e : Program) (m : T A) :
    ∃ l : List Nat, l.length ≤ width m ∧ ∀ i, ¬ Lacks e i m → i ∈ l := by
  induction m with
  | var => exact ⟨[],Nat.le_refl _,fun _ n => (n trivial).elim⟩
  | lam _ ih => exact ih
  | app x y a b =>
    by_cases h : ∃ j, app x y = seed e j
    · obtain ⟨j,q⟩ := h
      rw [q]
      refine ⟨[j],Nat.le_max_left 1 _,?_⟩
      intro i n
      by_cases u : j = i
      · simp [u]
      exact (n ⟨fun z => u (seedInj z),clean (halfNormal e j) e i,
        clean (halfNormal e j) e i⟩).elim
    obtain ⟨l,p,g⟩ := a
    obtain ⟨r,q,k⟩ := b
    refine ⟨l ++ r,by rw [List.length_append,width]; omega,?_⟩
    intro i n
    apply Classical.byContradiction
    intro miss
    exact n ⟨fun z => h ⟨i,z⟩,
      Classical.byContradiction (fun z => miss (List.mem_append.mpr (.inl (g i z)))),
      Classical.byContradiction (fun z => miss (List.mem_append.mpr (.inr (k i z))))⟩

def Repeated (F : Closed) (i : Nat) :=
  ∃ j, i ≠ j ∧ Beta (candidate F i) (candidate F j)

def Cofinal (size : Closed → Nat) (W : Closed) (k : Nat) :=
  ∀ D, Red W D → ∃ V, Red D V ∧ size V ≤ k

theorem batch (d : varies F H) (f : Fixed F X) (b : Beta (H •ₗ X) W)
    (l : List Nat) (nd : l.Nodup) (p : ∀ i ∈ l, Repeated F i) :
    ∃ D, Red W D ∧ ∀ V, Red D V → l.length ≤ width V := by
  obtain ⟨D,r,a⟩ := finiteBatch d f b l p
  refine ⟨D,r,?_⟩
  intro V v
  obtain ⟨s,m,g⟩ := cover (Collision.code F) V
  exact Nat.le_trans (nd.length_le_of_subset (fun i u => g i (a V v i u))) m

theorem budget (d : varies F H) (f : Fixed F X) (b : Beta (H •ₗ X) W)
    {k : Nat} (c : Cofinal width W k) (l : List Nat)
    (nd : l.Nodup) (p : ∀ i ∈ l, Repeated F i) : l.length ≤ k := by
  obtain ⟨D,r,a⟩ := batch d f b l nd p
  obtain ⟨V,v,h⟩ := c D r
  exact Nat.le_trans (a V v) h

theorem many (u : ∀ n, ∃ i, n ≤ i ∧ Repeated F i) (k : Nat) :
    ∃ l : List Nat, l.length = k ∧ l.Nodup ∧ ∀ i ∈ l, Repeated F i := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨l,h,nd,p⟩ := ih
    have bound : ∃ n, ∀ i ∈ l, i < n := by
      clear h nd p
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons i l a =>
        obtain ⟨n,g⟩ := a
        refine ⟨max (i+1) n,?_⟩
        intro j q
        rcases List.mem_cons.mp q with rfl|r
        · exact Nat.le_max_left _ _
        · exact Nat.lt_of_lt_of_le (g j r) (Nat.le_max_right ..)
    obtain ⟨n,g⟩ := bound
    obtain ⟨i,t,z⟩ := u n
    refine ⟨i::l,by simp [h],List.nodup_cons.mpr ⟨fun q => Nat.not_lt_of_le t (g i q),nd⟩,?_⟩
    intro j q
    rcases List.mem_cons.mp q with rfl|r
    · exact z
    · exact p j r

def IsolatedTail (F : Closed) :=
  ∃ n, ∀ i, n ≤ i → ∀ j, Beta (candidate F i) (candidate F j) → i = j

theorem tailInfinite (h : IsolatedTail F) : Infinite F := by
  obtain ⟨n,u⟩ := h
  exact ⟨fun i => candidate F (n+i),fun i => fixedCandidate _ _,
    fun i j e => Nat.add_left_cancel (u _ (Nat.le_add_right n i) _ e)⟩

/-- Even a single bound forces every sufficiently late candidate
    to be distinct from every other index, including all earlier ones. -/
theorem alternative (d : varies F H) (f : Fixed F X) (b : Beta (H •ₗ X) W) :
    IsolatedTail F ∨ ∀ k : Nat, ∃ D, Red W D ∧ ∀ V, Red D V → k < width V := by
  by_cases h : IsolatedTail F
  · exact .inl h
  right
  have u : ∀ n, ∃ i, n ≤ i ∧ Repeated F i := by
    intro n
    apply Classical.byContradiction
    intro z
    apply h
    refine ⟨n,fun i a j e => ?_⟩
    exact Classical.byContradiction (fun ne => z ⟨i,a,j,ne,e⟩)
  intro k
  obtain ⟨l,q,nd,p⟩ := many u (k+1)
  obtain ⟨D,r,g⟩ := batch d f b l nd p
  exact ⟨D,r,fun V v => by have z := g V v; omega⟩

theorem growth (fin : ¬ Infinite F) (d : varies F H) (f : Fixed F X)
    (b : Beta (H •ₗ X) W) (k : Nat) :
    ∃ D, Red W D ∧ ∀ V, Red D V → k < width V :=
  ((alternative d f b).resolve_left (fun h => fin (tailInfinite h))) k

theorem isolate (d : varies F H) (f : Fixed F X) (b : Beta (H •ₗ X) W)
    {k : Nat} (c : Cofinal count W k) : IsolatedTail F := by
  apply (alternative d f b).resolve_right
  intro h
  obtain ⟨D,r,g⟩ := h k
  obtain ⟨V,v,q⟩ := c D r
  exact Nat.not_lt_of_le (Nat.le_trans (widthLe V) q) (g V v)

def Test (F : Closed) :=
  ∃ H X W k, varies F H ∧ Fixed F X ∧ Beta (H •ₗ X) W ∧ Cofinal count W k

theorem positive (t : Test F) : Infinite F := by
  obtain ⟨H,X,W,k,d,x,r,c⟩ := t
  exact tailInfinite (isolate d x r c)

/-- The proposed implication has exactly the strength of Q001. -/
theorem equivalent :
    (∀ G : Closed, ¬ Infinite G → ¬ Unique G → Test G) ↔ Dichotomy := by
  constructor
  · intro h G
    by_cases i : Infinite G
    · exact .inr i
    exact .inl (Classical.byContradiction fun u => i (positive (h G i u)))
  · intro h G i u
    exact (u ((h G).resolve_right i)).elim

/-- The distinction between a cheap representative and cofinal
    cheap reducts cannot be suppressed, even for a single class. -/
theorem normalZero {m : T A} (h : normal m = true) : count m = 0 := by
  induction m with
  | var => rfl
  | lam _ ih => exact ih h
  | app l r a b =>
    simp only [normal,Bool.and_eq_true] at h
    have t : absHead l = false := by simpa using h.1.1
    simp [count,root,t,a h.1.2,b h.2]

theorem one (m : Closed) :
    Beta (delay m •ₗ ident) m ∧ count (delay m •ₗ ident) = 1 := by
  have h : normal (delay m) = true := (frozen none (ren some m)).1
  exact ⟨force m,by rw [count,normalZero h]; rfl⟩

def dupBody : T (Option Empty) :=
  (var none •ₗ var none) •ₗ (var none •ₗ var none)
def dup : Closed := lam dupBody
def bush : Closed := dup •ₗ dup

/-- Each contraction replaces a leaf by a pair of leaves. -/
inductive Tree : Closed → Prop where
  | leaf : Tree bush
  | fork {m n} : Tree m → Tree n → Tree (m •ₗ n)

theorem noBinder {m : Closed} (a : Tree m) : absHead m = false := by
  cases a <;> rfl

theorem stepTree {m n : Closed} (a : Tree m) (p : Par m n) :
    Tree n ∧ count m ≤ count n := by
  induction a generalizing n with
  | leaf =>
    cases p with
    | app l r =>
      rw [normalRigid (m := dup) rfl l, normalRigid (m := dup) rfl r]
      exact ⟨.leaf,Nat.le_refl _⟩
    | root l r =>
      rw [normalRigid (m := dupBody) rfl l, normalRigid (m := dup) rfl r]
      exact ⟨.fork .leaf .leaf,by decide⟩
  | fork a b l r =>
    cases p with
    | app u v =>
      obtain ⟨s,h⟩ := l u
      obtain ⟨t,g⟩ := r v
      exact ⟨.fork s t,by simp only [count,root,noBinder a,noBinder s]; omega⟩
    | root => cases a

theorem countMono {m n : Closed} (a : Tree m) (p : Red m n) :
    count m ≤ count n := by
  induction p with
  | refl => exact Nat.le_refl _
  | step p _ ih =>
    obtain ⟨t,q⟩ := stepTree a p
    exact Nat.le_trans q (ih t)

theorem grow (k : Nat) : ∃ D, Red bush D ∧ Tree D ∧ k < count D := by
  induction k with
  | zero => exact ⟨_,.refl,.leaf,by decide⟩
  | succ k ih =>
    obtain ⟨D,r,t,p⟩ := ih
    have s : Red bush (bush •ₗ bush) :=
      .step (.root (.refl dupBody) (.refl dup)) .refl
    refine ⟨_,s.trans (r.app .refl),.fork t .leaf,?_⟩
    rw [count]
    have q : count bush = 1 := rfl
    omega

theorem control :
    Fixed ident bush ∧ count bush = 1 ∧ ∀ k, ¬ Cofinal count bush k := by
  refine ⟨identFixed _,rfl,?_⟩
  intro k c
  obtain ⟨D,r,t,h⟩ := grow k
  obtain ⟨V,v,q⟩ := c D r
  exact Nat.not_lt_of_le (Nat.le_trans (countMono t v) q) h

end FrontierResearch.DeedBox.Redex
