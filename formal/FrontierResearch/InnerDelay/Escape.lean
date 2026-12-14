import FrontierResearch.InnerDelay.Drop
import FrontierResearch.InnerDelay.After

/-! Avoid a collection with a common bound, then add one point at a time.
The resulting classes all lie outside the original collection. -/
namespace FrontierResearch.InnerDelay.Escape
open Inside Paths After Drop
open T Stages Directed Directed.Budget Directed.Project
set_option autoImplicit false
variable {c : Data} {B : Closed → Prop} {X : Closed} {b i h : Nat}

theorem avoid (d : Covers c B b) (l : b < h) {i : Nat} {Y : Closed} (y : B Y)
    (p : Compare i (Inside.point c h) Y) : False := by
  have f := Payload.fixedOfBeta (fixed c h) p.sound
  obtain ⟨u,U,t,w,q⟩ := d.step Y y f
  obtain ⟨k,e,z|⟨M,m,z⟩⟩ := follow p (Y := U) (j := b) ⟨u,t,q⟩
  · exact avoid d l w z
  · exact avoid d l (d.ends M m) z
termination_by i

theorem outside (d : Covers c B b) (l : b < h) (x : B X) :
    ¬ Beta (Inside.point c h) X := by
  intro e
  obtain ⟨_,p⟩ := compareIff.mp e
  exact avoid d l x p

structure Family (c : Data) where
  mem : Closed → Prop
  bound : Nat
  ok : Covers c mem bound

def take (s : Family c) := Inside.point c (s.bound+1)

noncomputable def next (s : Family c) : Family c :=
  let t := enlarge s.ok (fixed c (s.bound+1))
  ⟨_,Classical.choose t,Classical.choose_spec t⟩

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
  outside (grow s j).ok (Nat.lt_succ_self _) (keeps s (i := i+1) l (Or.inr rfl))

theorem escape (d : Covers c B b) :
    ∃ f : Nat → Closed, (∀ i, Fixed (classifier c) (f i)) ∧
      (∀ i j, Beta (f i) (f j) → i = j) ∧
      ∀ i Y, B Y → ¬ Beta (f i) Y := by
  let s : Family c := ⟨B,b,d⟩
  refine ⟨fun i => take (grow s i),fun i => fixed _ _,?_,?_⟩
  · intro i j e
    by_cases l : i < j
    · exact (earlier s l e.symm).elim
    by_cases g : j < i
    · exact (earlier s g e).elim
    omega
  · intro i Y y
    exact outside (grow s i).ok (Nat.lt_succ_self _) (keeps s (Nat.zero_le i) y)

theorem infinite (d : Covers c B b) : Infinite (classifier c) := by
  obtain ⟨f,p,q,_⟩ := escape d
  exact ⟨f,p,q⟩

end FrontierResearch.InnerDelay.Escape
