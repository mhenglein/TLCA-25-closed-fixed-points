import FrontierResearch.Directed.Project
import FrontierResearch.Directed.Delay

/-! A single budget for comparisons starting at fixed competitors suffices.
    The set can be infinite. It need not be closed under conversion. -/
namespace FrontierResearch.Directed.Separate
open T Stages Budget Project
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {i b : Nat} {B : Closed → Prop} {X Y : Closed}

/-- Include the literal ends. Only fixed members need a bounded comparison. -/
structure Covers (c : Data) (B : Closed → Prop) (b : Nat) : Prop where
  ends : ∀ Z, End c Z → B Z
  step : ∀ Z, B Z → Fixed (classifier c) Z →
    ∃ U, B U ∧ Compare b Z (Shorten.out (body c) U)

def fresh (c : Data) (b : Nat) := Delay.point (b+1) (classifier c)

theorem cheaper (h : Covers c B b) (y : B Y) (p : Compare i (fresh c b) Y) :
    ∃ j Z, j < i ∧ B Z ∧ Compare j (fresh c b) Z := by
  have f := Payload.fixedOfBeta (Delay.fixed (b+1) (classifier c)) p.sound
  obtain ⟨U,u,d⟩ := h.step Y y f
  obtain ⟨t,r,s⟩ := p.right d
  rw [outBody] at s
  obtain ⟨v,rfl,_⟩ := Shorten.binder s
  obtain ⟨j,e,l⟩ := Delay.spent r
  have q : Compare j _ (Shorten.out (body c) U) :=
    ⟨_,l,by rw [outBody]; exact s⟩
  have a : Red _ (Shorten.out (body c) (fresh c b)) :=
    (Delay.restart (b+1) (classifier c)).trans Generator.fire
  obtain ⟨Z,src,g⟩ := project (q.left a)
  refine ⟨j,Z,by omega,?_,g⟩
  rcases src with rfl | z
  · exact u
  · exact h.ends Z z

theorem avoid (h : Covers c B b) {i : Nat} {Y : Closed} (y : B Y) (p : Compare i (fresh c b) Y) : False := by
  obtain ⟨j,Z,lt,z,d⟩ := cheaper h y p
  exact avoid h z d
termination_by i

theorem outside (h : Covers c B b) (y : B Y) : ¬ Beta (fresh c b) Y := by
  intro e
  obtain ⟨_,d⟩ := compareIff.mp e
  exact avoid h y d

theorem enlarge (h : Covers c B b) (x : Fixed (classifier c) X) :
    ∃ k, Covers c (fun Y => B Y ∨ Y = X) k := by
  have e : Beta X (Shorten.out (body c) X) := x.symm.trans Beta.root
  obtain ⟨k,d⟩ := compareIff.mp e
  refine ⟨b+k,fun Z z => .inl (h.ends Z z),?_⟩
  intro Z z g
  rcases z with z | rfl
  · obtain ⟨U,u,t,l,r⟩ := h.step Z z g
    exact ⟨U,.inl u,t,pad l (by omega),r⟩
  · obtain ⟨t,l,r⟩ := d
    exact ⟨_,.inr rfl,t,pad l (by omega),r⟩

structure Family (c : Data) where
  mem : Closed → Prop
  bound : Nat
  ok : Covers c mem bound

def take (s : Family c) := fresh c s.bound

theorem takeFixed (s : Family c) : Fixed (classifier c) (take s) :=
  Delay.fixed _ _

noncomputable def next (s : Family c) : Family c :=
  let h := enlarge s.ok (takeFixed s)
  ⟨_,Classical.choose h,Classical.choose_spec h⟩

noncomputable def grow (s : Family c) : Nat → Family c
  | 0 => s
  | j+1 => next (grow s j)

theorem keeps (s : Family c) {j : Nat} (l : i ≤ j)
    (x : (grow s i).mem X) : (grow s j).mem X := by
  induction l with
  | refl => exact x
  | step _ ih => exact Or.inl ih

theorem earlier (s : Family c) {j : Nat} (l : i < j) :
    ¬ Beta (take (grow s j)) (take (grow s i)) :=
  outside (grow s j).ok (keeps s (i := i+1) l (Or.inr rfl))

/-- A whole sequence outside all the original competitor classes. -/
theorem escape (h : Covers c B b) :
    ∃ f : Nat → Closed, (∀ i, Fixed (classifier c) (f i)) ∧
      (∀ i j, Beta (f i) (f j) → i = j) ∧
      ∀ i Y, B Y → ¬ Beta (f i) Y := by
  let s : Family c := ⟨B,b,h⟩
  refine ⟨fun i => take (grow s i),fun i => takeFixed _,?_,?_⟩
  · intro i j e
    by_cases l : i < j
    · exact (earlier s l e.symm).elim
    by_cases g : j < i
    · exact (earlier s g e).elim
    omega
  · intro i Y y
    exact outside (grow s i).ok (keeps s (Nat.zero_le i) y)

theorem infinite (h : Covers c B b) : Infinite (classifier c) := by
  obtain ⟨f,p,q,_⟩ := escape h
  exact ⟨f,p,q⟩

end FrontierResearch.Directed.Separate
