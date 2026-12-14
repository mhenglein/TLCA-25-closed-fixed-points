import FrontierResearch.AxisWeight.Test

/-! The same guard gives infinitely many distinct non-diagonal raw
    inputs carrying the diagonal label whenever two selected data
    are different. No assumption of the exact kernel. -/
namespace FrontierResearch.AxisWeight.Leak
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open OpenLabels.Wait (Zero slotZero)
open ZeroReturn.Sequence (cancelBoth)
open Term Escape
variable {c : Stages.Data} {k i j : Nat} {s : SetOfPairs} {p q : Pair}
  {A B u z t X Y : Closed}

def Band (z : Closed) (n : Nat) (t : Closed) :=
  ∃ i, 2*n ≤ i ∧ i ≤ 2*n + 1 ∧ t = z ·ₗ witness i

theorem index (w : Zero z)
    (e : Beta (z ·ₗ witness i ·ₗ X) (z ·ₗ witness j ·ₗ Y)) : i = j :=
  witnessDistinct _ _ (Guard.app w (cancelBoth (slotZero w _) (slotZero w _) e).1)

theorem pickBand (w : Zero z) (b : Equations.Shields z A B) (u : Closed) (n : Nat) :
    ∃ t, Band z n t ∧ Guard.Test A B t ∧ ¬ Beta (t ·ₗ A) u ∧ ¬ Beta (t ·ₗ B) u := by
  by_cases h : ∃ X, Beta (z ·ₗ witness (2*n) ·ₗ X) u
  · obtain ⟨X,p⟩ := h
    have k (Y : Closed) (q : Beta (z ·ₗ witness (2*n+1) ·ₗ Y) u) : False := by
      have := index w (p.trans q.symm)
      omega
    exact ⟨_,⟨2*n+1,by omega,by omega,rfl⟩,Guard.tagged w b _,k _,k _⟩
  · exact ⟨_,⟨2*n,by omega,by omega,rfl⟩,Guard.tagged w b _,
      fun e => h ⟨_,e⟩,fun e => h ⟨_,e⟩⟩

def Wrong (c : Stages.Data) (p : Pair) :=
  Zero p.1 ∧ Zero p.2 ∧ ¬ Beta p.1 p.2 ∧ Beta (lab c p) (lab c diag)

theorem hit (d : Search c s) (a : Diagonal.First c k u)
    (m : s.mem p) (w : Zero t) (h : ¬ Beta (t ·ₗ Z c p) u)
    (e : Solves (family c k t) (op c 3) (op c 4) (t ·ₗ Z c p) X)
    (ne : ¬ Beta X (Z c p)) :
    ∃ Y, On c s Y ∧ Wrong c (t ·ₗ Y,t ·ₗ Z c p) := by
  obtain ⟨q,v,l,b⟩ := (pinnedCall d
    ⟨_,m,Test.fixes d.covers a h⟩).mp e
  refine ⟨Z c q,⟨q,v,.refl⟩,slotZero w _,slotZero w _,?_,Test.observes d.covers a l⟩
  exact fun eq => ne (b.trans (Guard.app w eq))

def Row (c : Stages.Data) (z : Closed) (n : Nat) (p : Pair) :=
  Wrong c p ∧ ∃ t X Y, Band z n t ∧ p = (t ·ₗ X,t ·ₗ Y)

theorem each (d : Search c s) (l : s.mem p) (r : s.mem q)
    (w : Zero z) (b : Equations.Shields z (Z c p) (Z c q)) (n : Nat) :
    ∃ v, Row c z n v := by
  obtain ⟨k,u,a⟩ := Diagonal.choose d.covers
  obtain ⟨t,i,g,f,j⟩ := pickBand w b u n
  rcases different g (family c k t) (op c 3) (op c 4) with ⟨e,y⟩|⟨e,y⟩
  · obtain ⟨_,_,h⟩ := hit d a l g.1 f e y
    exact ⟨_,h,_,_,_,i,rfl⟩
  · obtain ⟨_,_,h⟩ := hit d a r g.1 j e y
    exact ⟨_,h,_,_,_,i,rfl⟩

theorem notNormal (w : Zero X) (n : Nat) : ¬ Beta X (witness n) := by
  intro h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  cases Rigid.eq (rigidLam (rigidSpine _ n)) r
  exact w _ l

theorem plain (a : Wrong c p) (e : E p q) : Beta p.1 q.1 ∧ Beta p.2 q.2 := by
  rcases e with k|k|⟨_,k,_⟩
  · exact k
  · exact (a.2.2.1 k.1).elim
  · rcases k with k|k <;> exact (notNormal a.1 _ k.1).elim

theorem separate (w : Zero z) (a : Row c z i p) (b : Row c z j q)
    (e : E p q ∨ E p q.swap) : i = j := by
  obtain ⟨l,_,_,_,⟨_,_,_,rfl⟩,rfl⟩ := a
  obtain ⟨_,_,_,_,⟨_,_,_,rfl⟩,rfl⟩ := b
  rcases e with e|e <;> have := index w (plain l e).1 <;> omega

def Many (c : Stages.Data) := ∃ v : Nat → Pair, (∀ i, Wrong c (v i)) ∧
  ∀ i j, E (v i) (v j) ∨ E (v i) (v j).swap → i = j

theorem infinite (d : Search c s) (l : s.mem p) (r : s.mem q)
    (ne : ¬ Beta (Z c p) (Z c q)) : Many c := by
  obtain ⟨z,w,b⟩ := Guard.protectedZero ne
  have h := each d l r w b
  let v := fun i => Classical.choose (h i)
  have m (i : Nat) : Row c z i (v i) := Classical.choose_spec (h i)
  exact ⟨v,fun i => (m i).1,fun i j => separate w (m i) (m j)⟩

end FrontierResearch.AxisWeight.Leak
