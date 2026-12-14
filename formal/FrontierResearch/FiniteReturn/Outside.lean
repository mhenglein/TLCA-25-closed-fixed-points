import FrontierResearch.FiniteReturn.Delay

/-! Arbitrary finite exceptions, and every member of the earlier tagged
family at once, still leave infinitely many classes outside the data. -/
namespace FrontierResearch.FiniteReturn.Outside
open T Slots Stages LiteralReturn Directed.Budget
open Budget (Reads)
open Delay (Cover Target)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {i b : Nat} {B D : Closed → Prop} {X Y : Closed}

theorem extendReads (h : Reads c 2 B) (sub : ∀ Y, B Y → D Y) : Reads c 2 D := by
  intro M e u v r t
  obtain ⟨_,z,q⟩ := h e r t
  exact ⟨_,sub _ z,q⟩

theorem extendTarget (sub : ∀ Y, B Y → D Y) (h : Target c B X) : Target c D X := by
  cases h with
  | data => exact .data _ _
  | call u => exact .call (sub _ u)

theorem enlarge (s : Cover c B b) (X : Closed) :
    ∃ k, Cover c (fun Y => B Y ∨ Y = X) k := by
  have h : ∃ r, Fixed (candidate c) X → Compare r X (LiteralReturn.next c X) := by
    by_cases f : Fixed (candidate c) X
    · obtain ⟨r,a⟩ := compareIff.mp (f.symm.trans (candidateApply _ _))
      exact ⟨r,fun _ => a⟩
    · exact ⟨0,fun g => (f g).elim⟩
  obtain ⟨r,a⟩ := h
  refine ⟨b+r,extendReads s.reads (fun _ z => .inl z),fun _ _ => .inl (s.data _ _),?_⟩
  intro Y y g
  rcases y with y | rfl
  · obtain ⟨_,p,t⟩ := s.step Y y g
    exact ⟨_,extendTarget (fun _ u => .inl u) p,Directed.Criteria.extend t (by omega)⟩
  · exact ⟨_,.call (.inr rfl),Directed.Criteria.extend (a g) (by omega)⟩

structure Family (c : Data) where
  mem : Closed → Prop
  bound : Nat
  ok : Cover c mem bound

def take (s : Family c) := Delay.fresh c s.bound

noncomputable def more (s : Family c) : Family c :=
  let h := enlarge s.ok (take s)
  ⟨_,Classical.choose h,Classical.choose_spec h⟩

noncomputable def grow (s : Family c) : Nat → Family c
  | 0 => s
  | n+1 => more (grow s n)

theorem keeps (s : Family c) {j : Nat} (l : i ≤ j)
    (x : (grow s i).mem X) : (grow s j).mem X := by
  induction l with
  | refl => exact x
  | step _ ih => exact Or.inl ih

theorem earlier (s : Family c) {j : Nat} (h : i < j) :
    ¬ Beta (take (grow s j)) (take (grow s i)) :=
  Delay.outside (grow s j).ok (keeps s (i := i+1) h (Or.inr rfl))

/-- The second label already fails, whether or not the data kernel is exact. -/
theorem escape (s : Cover c B b) :
    ∃ f : Nat → Closed, (∀ i, Fixed (candidate c) (f i)) ∧
      (∀ i j, Beta (f i) (f j) → i = j) ∧
      (∀ i, ¬ Projection.InRange (op c 0) (f i)) ∧
      (∀ i Y, B Y → ¬ Beta (f i) Y) ∧
      ∀ i u v, ¬ Beta (op c 2 ·ₗ f i) (SwapLabels.label (op c 0) u v) := by
  let a : Family c := ⟨B,b,s⟩
  refine ⟨fun i => take (grow a i),fun _ => Delay.fixed _ _,?_,
    fun i => Delay.offData (grow a i).ok,?_,fun i _ _ => Delay.noSecondLabel (grow a i).ok⟩
  · intro i j e
    by_cases l : i < j
    · exact (earlier a l e.symm).elim
    by_cases g : j < i
    · exact (earlier a g e).elim
    omega
  · intro i Y y
    exact Delay.outside (grow a i).ok (keeps a (Nat.zero_le i) y)

def loop (c : Data) (t : Closed) := Head.tagged (payload c) t

theorem short (c : Data) (t : Closed) :
    Compare 2 (loop c t) (LiteralReturn.next c (loop c t)) := by
  refine ⟨LiteralReturn.next c (loop c t),?_,.refl⟩
  rw [← plugPayload,loop,Head.tagged,← Head.compose]
  exact .more (.app (.root (.refl _) (.refl _)) (.refl _))
    (.more (.root (.refl _) (.refl _)) .done)

def Pool (c : Data) (d : List Closed) (Y : Closed) :=
  (∃ u v, Y = dataAt c u v) ∨ (∃ t, Y = loop c t) ∨ Y ∈ d

theorem finiteCost (c : Data) (d : List Closed) :
    ∃ r, ∀ Z ∈ d, Fixed (candidate c) Z → Compare r Z (LiteralReturn.next c Z) := by
  induction d with
  | nil => exact ⟨0,by simp⟩
  | cons t ts ih =>
    obtain ⟨m,w⟩ := ih
    by_cases g : Fixed (candidate c) t
    · obtain ⟨n,p⟩ := compareIff.mp (g.symm.trans (candidateApply _ _))
      refine ⟨n+m,?_⟩
      intro Z z f
      rcases List.mem_cons.mp z with rfl | z
      · exact Directed.Criteria.extend p (by omega)
      · exact Directed.Criteria.extend (w Z z f) (by omega)
    · refine ⟨m,?_⟩
      intro Z z f
      rcases List.mem_cons.mp z with rfl | z
      · exact (g f).elim
      · exact w Z z f

theorem start {d : List Closed} (h : Reads c 2 (Pool c d)) :
    ∃ b, Cover c (Pool c d) b := by
  obtain ⟨r,g⟩ := finiteCost c d
  refine ⟨r+2,h,fun u v => .inl ⟨_,_,rfl⟩,?_⟩
  intro Y y f
  rcases y with ⟨u,v,rfl⟩ | ⟨t,rfl⟩ | y
  · exact ⟨_,.data u v,_,pad .done (by omega),.refl⟩
  · exact ⟨_,.call (.inr (.inl ⟨_,rfl⟩)),Directed.Criteria.extend (short c t) (by omega)⟩
  · exact ⟨_,.call (.inr (.inr y)),Directed.Criteria.extend (g Y y f) (by omega)⟩

theorem infinite {d : List Closed} (h : Reads c 2 (Pool c d)) :
    Infinite (candidate c) := by
  obtain ⟨_,z⟩ := start h
  obtain ⟨f,u,v,_⟩ := escape z
  exact ⟨f,u,v⟩

theorem noRepair {d : List Closed} (h : Reads c 2 (Pool c d)) (U : Closed) :
    ¬ Projection.Laws (op c 0) U (op c 2) := by
  obtain ⟨b,z⟩ := start h
  intro g
  obtain ⟨_,_,_,q⟩ := g.1 (Delay.fresh c b)
  exact Delay.noSecondLabel z q

end FrontierResearch.FiniteReturn.Outside
