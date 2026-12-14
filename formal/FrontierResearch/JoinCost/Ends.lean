import FrontierResearch.JoinCost.Loss

/-! A repeated delayed class has an actual list endpoint nearby.
The bound is uniform in both delays and does not assume nonconstancy. -/
namespace FrontierResearch.JoinCost.Ends
open T Stages Directed.Budget Directed.Project FrontierResearch.JoinCost.Loss
open FrontierResearch.JoinCost.Restart (start)
set_option autoImplicit false
variable {c : Data} {Y Z : Closed} {h k i j b : Nat}

abbrev probe (c : Data) (h : Nat) := slow (classifier c) h
abbrev output (c : Data) (Y : Closed) := Shorten.out (body c) Y

def Hit (c : Data) (h i : Nat) := ∃ Z, End c Z ∧ Compare i (probe c h) Z

def Near (c : Data) (h i : Nat) (Z : Closed) :=
  End c Z ∧ Compare i (probe c h) Z ∧ ∀ j, Hit c h j → i ≤ j

theorem minimum {i : Nat} (d : Hit c h i) : ∃ r Z, Near c h r Z := by
  by_cases a : ∃ j, j < i ∧ Hit c h j
  · obtain ⟨_,_,p⟩ := a
    exact minimum p
  · obtain ⟨Z,z,p⟩ := d
    exact ⟨i,Z,z,p,fun j g => Nat.le_of_not_lt (fun l => a ⟨j,l,g⟩)⟩
termination_by i

theorem ready (c : Data) :
    ∃ b, Pair.Safe (classifier c) b ∧
      ∀ h, Rounds b (start h (classifier c)) (output c (probe c h)) := by
  obtain ⟨b,d⟩ := Restart.decoder (classifier c)
  have a : ∀ h, Rounds (b+1) (start h (classifier c)) (output c (probe c h)) :=
    fun h => Directed.Budget.append (d h) (.more (.root (.refl _) (.refl _)) .done)
  refine ⟨b+1,fun h => ⟨_,a h,Generator.fire,?_⟩,a⟩
  rw [output,outBody]
  exact Delay.lambdaBlock

theorem charge (c : Data) :
    ∃ b, ∀ h k, b < h → h ≠ k → ∀ i, Compare i (probe c h) (probe c k) →
      ∃ r, Hit c h r ∧ r+h ≤ i+b := by
  obtain ⟨b,s,a⟩ := ready c
  refine ⟨b+b,fun h k l d i p => ?_⟩
  obtain ⟨m,⟨_,q,r⟩,w⟩ := FiniteReturn.General.least p
  have e : m ≤ i := Nat.le_of_not_lt (fun z => w _ z p)
  obtain ⟨j,t⟩ := count r
  obtain ⟨u,v,f,_,g⟩ := Grid.both (i := m) (j := j) s d ⟨_,q,t⟩
  obtain ⟨_,x,y⟩ := Grid.move g (a h) (a k)
  obtain ⟨Z,z,k1⟩ := project (c := c) (X := probe c h) (Y := probe c k)
    (i := u+b) ⟨_,x,erase y⟩
  rcases z with rfl|z
  · exact (w _ (by omega) k1).elim
  · exact ⟨_,⟨Z,z,k1⟩,by omega⟩

theorem nearest (c : Data) :
    ∃ b, ∀ h, b < h → (∃ k, h ≠ k ∧ Beta (probe c h) (probe c k)) →
      ∃ r Z, Near c h r Z ∧ ∀ k, h ≠ k → ∀ i, Compare i Z (probe c k) → h ≤ i+b := by
  obtain ⟨b,p⟩ := charge c
  refine ⟨b,fun h d e => ?_⟩
  obtain ⟨k,a,w⟩ := e
  obtain ⟨_,q⟩ := compareIff.mp w
  obtain ⟨_,g,_⟩ := p h k d a _ q
  obtain ⟨r,Z,z⟩ := minimum g
  refine ⟨r,Z,z,fun t u i l => ?_⟩
  obtain ⟨v,j,f⟩ := p h t d u _ (z.2.1.right l)
  have y := z.2.2 v j
  omega

theorem follow (p : Compare i (probe c h) Z) (q : Compare j Z (output c Y)) :
    ∃ k, i+j = k+h ∧ (Compare k (probe c h) Y ∨ Hit c h k) := by
  have w : Delay.Blocks (classifier c) (output c Y) := by
    rw [output,outBody]
    exact Delay.lambdaBlock
  obtain ⟨k,e,t⟩ := Delay.shorter w (p.right q)
  obtain ⟨U,u,d⟩ := project (c := c) (X := probe c h) (Y := Y) (t.left Generator.fire)
  refine ⟨k,e,?_⟩
  rcases u with rfl|u
  · exact .inl d
  · exact .inr ⟨_,u,d⟩

end FrontierResearch.JoinCost.Ends
