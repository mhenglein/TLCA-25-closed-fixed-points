import FrontierResearch.InnerDelay.Inside

/-! Costs for comparisons after a head prefix. Each step may take the
prefix for free, with an independent choice of the following path. -/
namespace FrontierResearch.InnerDelay.Paths
open Inside
open T Stages Directed Directed.Budget Directed.Project
set_option autoImplicit false
variable {c : Data} {h i j r : Nat} {X Y Z : Closed} {u v : Body}

abbrev output (c : Data) (X : Closed) := Shorten.out (body c) X

/-- Every reduction to a binder passes through the first binder,
up to changing the order of steps, with exactly the same endpoint. -/
theorem first (d : WeakHead.Path X (lam u)) (p : Red X (lam v)) :
    Red (lam u) (lam v) := by
  generalize e : lam u = t at d
  induction d with
  | refl => exact e.symm ▸ p
  | step f _ ih =>
    rcases Shorten.expose f p with b | b
    · cases b
      cases f
    · exact ih b e

theorem headExists (f : Fixed (classifier c) X) :
    ∃ t, WeakHead.Path X (lam t) := by
  have e : Beta X (output c X) := f.symm.trans .root
  obtain ⟨_,p,q⟩ := churchRosser.mp e
  rw [output,outBody] at q
  obtain ⟨_,rfl,_⟩ := Shorten.binder q
  obtain ⟨_,s,d⟩ := WeakHead.factor p
  cases d with
  | lam _ => exact ⟨_,s⟩

theorem skip (p : Compare i (Inside.point c h) X) (d : WeakHead.Path X (lam u)) :
    Compare i (Inside.point c h) (lam u) := by
  obtain ⟨_,r,s⟩ := p
  obtain ⟨_,rfl,_⟩ := binder r
  exact ⟨_,r,first d s⟩

def Price (c : Data) (j : Nat) (X Y : Closed) :=
  ∃ t, WeakHead.Path X (lam t) ∧ Compare j (lam t) (output c Y)

theorem pay (p : Compare i (Inside.point c h) X) (q : Price c j X Y) :
    Compare (i+j) (Inside.point c h) (output c Y) := by
  obtain ⟨_,a,b⟩ := q
  exact (skip p a).right b

theorem somePrice (f : Fixed (classifier c) X) : ∃ j, Price c j X X := by
  obtain ⟨t,d⟩ := headExists f
  have e : Beta X (output c X) := f.symm.trans .root
  obtain ⟨i,p⟩ := compareIff.mp e
  exact ⟨i,t,d,p.left d.red⟩

def Meets (c : Data) (h i : Nat) := ∃ Z, End c Z ∧ Compare i (Inside.point c h) Z

def Near (c : Data) (h r : Nat) (Z : Closed) :=
  End c Z ∧ Compare r (Inside.point c h) Z ∧ ∀ j, Meets c h j → r ≤ j

theorem minimum {i : Nat} (m : Meets c h i) : ∃ r Z, Near c h r Z := by
  by_cases a : ∃ j, j < i ∧ Meets c h j
  · obtain ⟨_,_,t⟩ := a
    exact minimum t
  · obtain ⟨Z,z,p⟩ := m
    exact ⟨i,Z,z,p,fun j d => Nat.le_of_not_lt (fun l => a ⟨j,l,d⟩)⟩
termination_by i

/-- A path with at most b rounds per step in every initial segment.
Unused rounds w can be carried over from earlier comparisons. -/
def Walk (c : Data) (b : Nat) : Nat → Nat → Closed → Prop
  | 0, _, _ => True
  | n+1, w, X => ∃ Y i v, Price c i X Y ∧ i+v = w+b ∧ Walk c b n v Y

end FrontierResearch.InnerDelay.Paths
