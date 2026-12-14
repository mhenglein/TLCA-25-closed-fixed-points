import FrontierResearch.JoinCost.Ends
import FrontierResearch.FixedDescent.Live

/-! Along a path, every initial segment must stay within its budget.
For each requested finite length the path can be chosen afresh. -/
namespace FrontierResearch.JoinCost.Average
open T Stages Directed.Budget Directed.Project FrontierResearch.JoinCost.Ends
set_option autoImplicit false
variable {c : Data} {X Y Z : Closed} {h i b n w r : Nat}

/-- b more rounds are available per step. w rounds remain from earlier steps. -/
def Walk (c : Data) (b : Nat) : Nat → Nat → Closed → Prop
  | 0, _, _ => True
  | n+1, w, X => ∃ Y i v, Compare i X (output c Y) ∧ i+v = w+b ∧ Walk c b n v Y

theorem limit (l : b < h) (z : Near c h r Z) (p : Compare i (probe c h) X)
    (a : i+w ≤ r) (u : Walk c b n w X) : n ≤ i+w := by
  induction n generalizing i w X with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨Y,j,v,q,e,t⟩ := u
    obtain ⟨k,s,d⟩ := follow p q
    rcases d with y|g
    · have g := ih y (by omega) t
      omega
    · have m := z.2.2 k g
      omega

theorem stop (z : Near c h r Z) (l : b < h) :
    ¬ Walk c b (r+1) 0 Z := by
  intro u
  have p := limit l z z.2.1 (by omega) u
  omega

/-- Only actual list endpoints in this class need paths. -/
def Applies (c : Data) (h : Nat) :=
  ∃ b, b < h ∧ ∀ Z, End c Z → Beta (probe c h) Z → ∀ n, Walk c b n 0 Z

theorem outside (p : Applies c h) (y : End c Y) : ¬ Beta (probe c h) Y := by
  intro q
  obtain ⟨_,d⟩ := compareIff.mp q
  obtain ⟨r,Z,z⟩ := minimum (c := c) (h := h) ⟨_,y,d⟩
  obtain ⟨b,l,a⟩ := p
  exact stop z l (a _ z.1 z.2.1.sound _)

theorem separate (c : Data) :
    ∃ b, ∀ h, b < h → Applies c h → ∀ k, h ≠ k → ¬ Beta (probe c h) (probe c k) := by
  obtain ⟨b,q⟩ := nearest c
  refine ⟨b,fun h l a k d p => ?_⟩
  obtain ⟨_,_,z,_⟩ := q h l ⟨k,d,p⟩
  exact outside a z.1 z.2.1.sound

theorem infinite (p : ∀ t, ∃ h, t < h ∧ Applies c h) : Infinite (classifier c) := by
  obtain ⟨b,s⟩ := separate c
  let next (t : Nat) := Classical.choose (p t)
  have move (t : Nat) : t < next t ∧ Applies c (next t) := Classical.choose_spec (p t)
  let seq : Nat → Nat := Nat.rec (next b) (fun _ k => next k)
  have inc (i : Nat) : seq i < seq (i+1) := (move (seq i)).1
  have lt {i j : Nat} (l : i < j) : seq i < seq j := by
    induction l with
    | refl => exact inc i
    | step _ ih => exact Nat.lt_trans ih (inc _)
  have use (i : Nat) : b < seq i ∧ Applies c (seq i) := by
    induction i with
    | zero => exact move b
    | succ i ih => exact ⟨Nat.lt_trans ih.1 (inc _),(move (seq i)).2⟩
  refine ⟨fun i => probe c (seq i),fun i => Directed.Delay.fixed _ _,?_⟩
  intro i j e
  have u := use i
  have d : seq i = seq j := Classical.byContradiction (fun a => s _ u.1 u.2 _ a e)
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact ((Nat.ne_of_lt (lt a)) d).elim
  · exact a
  · exact ((Nat.ne_of_lt (lt a)) d.symm).elim

theorem common (p : ∀ Z, End c Z → Fixed (classifier c) Z → ∀ n, Walk c b n 0 Z) :
    Infinite (classifier c) := by
  apply infinite
  intro t
  refine ⟨t+b+1,by omega,b,by omega,fun Z d e => ?_⟩
  exact p Z d (Payload.fixedOfBeta (Directed.Delay.fixed _ _) e)

/-- In the finite case a single fixed class defeats every bound.
The endpoint and the finite length may both depend on the bound. -/
theorem obstruction (w : ¬ Infinite (classifier c)) :
    ∃ X, Fixed (classifier c) X ∧
      ∀ b, ∃ Z n, End c Z ∧ Beta X Z ∧ ¬ Walk c b n 0 Z := by
  obtain ⟨j,d⟩ := FixedDescent.Live.repeated (s := probe c)
    (fun i => Directed.Delay.fixed _ _) w
  obtain ⟨t,a⟩ := nearest c
  refine ⟨probe c j,Directed.Delay.fixed _ _,fun b => ?_⟩
  obtain ⟨h,l,e⟩ := d (t+j+b+1)
  obtain ⟨r,Z,z,_⟩ := a h (by omega) ⟨j,by omega,e.symm⟩
  exact ⟨Z,r+1,z.1,e.trans z.2.1.sound,stop z (by omega)⟩

theorem localBound (p : ∀ X, Fixed (classifier c) X →
    ∃ b, ∀ Z, End c Z → Beta X Z → ∀ n, Walk c b n 0 Z) :
    Infinite (classifier c) := by
  apply Classical.byContradiction
  intro w
  obtain ⟨X,f,d⟩ := obstruction w
  obtain ⟨b,q⟩ := p X f
  obtain ⟨Z,n,z,e,u⟩ := d b
  exact u (q Z z e n)

end FrontierResearch.JoinCost.Average
