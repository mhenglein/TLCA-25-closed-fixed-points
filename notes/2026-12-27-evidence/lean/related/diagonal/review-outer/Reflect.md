# Reflect.lean

Historical Lean input for related/diagonal/review-outer. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend the imports and JoinCost.Delay source as in check.sh. -/
namespace OuterCheck
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget
open FrontierResearch.JoinCost
set_option autoImplicit false
local infixl:70 " @@ " => T.app
variable {F X Y : Closed}

def SavingBound (F : Closed) (Y : Closed) (b : Nat) :=
  ∀ (h i : Nat), Beta (Directed.Delay.point h F) Y →
    Compare i (F @@ Directed.Delay.point h F) (F @@ Y) →
      Compare (i+b) (Directed.Delay.point h F) Y

theorem separate (nc : ∃ x y : Closed, ¬ Beta (F @@ x) (F @@ y))
    (lim : ∀ Y, Fixed F Y → ∃ b, SavingBound F Y b) : Infinite F := by
  apply Classical.byContradiction
  intro fin
  have move : ∃ z, ¬ Fixed F z := by
    apply Classical.byContradiction
    intro w
    exact fin ⟨witness, fun i => Classical.byContradiction
      (fun p => w ⟨witness i,p⟩), witnessDistinct⟩
  have gen : Zero.Genuine F := ⟨nc,move⟩
  obtain ⟨k,repeatAt⟩ := FixedDescent.Live.repeated
    (s := fun i => Directed.Delay.point i F) (fun i => Directed.Delay.fixed i F) fin
  let Z := Directed.Delay.point k F
  have f : Fixed F Z := Directed.Delay.fixed k F
  obtain ⟨b,cap⟩ := lim Z f
  have block : ∃ (W : Closed) (a c : Nat), Delay.Blocks F W ∧
                   Compare a Z W ∧ Compare c W (F @@ Z) := by
    by_cases zero : OpenLabels.Wait.Zero Z
    · obtain ⟨i,p⟩ := compareIff.mp f.symm
      exact ⟨_,i,0,Delay.zeroBlock gen zero,p,_,.done,.refl⟩
    · have r : ∃ w, Red Z (lam w) :=
        Classical.byContradiction (fun u => zero (fun w h => u ⟨w,h⟩))
      obtain ⟨w,r⟩ := r
      obtain ⟨a,p⟩ := count r
      obtain ⟨c,q⟩ := compareIff.mp (r.sound.symm.trans f.symm)
      exact ⟨lam w,a,c,Delay.lambdaBlock,⟨_,p,.refl⟩,q⟩
  obtain ⟨W,a,c,safe,l,r⟩ := block
  obtain ⟨h,hh,eq⟩ := repeatAt (a+b+c+1)
  have e : Beta (Directed.Delay.point h F) Z := eq.symm
  obtain ⟨p,hp⟩ := compareIff.mp e
  have nope : ∀ i, ¬ Compare i (Directed.Delay.point h F) Z := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro d
      obtain ⟨j,g,w⟩ := Delay.shorter safe (d.right l)
      exact ih (j+c+b) (by omega) (cap h (j+c) e (w.right r))
  exact nope p hp

theorem reflect {b : Nat}
    (lift : ∀ (X Y : Closed) (i : Nat), Compare i (F @@ X) (F @@ Y) →
                                           Compare (i+b) X Y) : Infinite F := by
  have nc : ∃ x y : Closed, ¬ Beta (F @@ x) (F @@ y) := by
    refine ⟨witness 0,witness 1,?_⟩
    intro e
    obtain ⟨i,h⟩ := compareIff.mp e
    cases witnessDistinct 0 1 (lift _ _ i h).sound
  exact separate nc (fun Y _ => ⟨b, fun _ _ _ h => lift _ _ _ h⟩)

#print axioms separate
#print axioms reflect
end OuterCheck

```
