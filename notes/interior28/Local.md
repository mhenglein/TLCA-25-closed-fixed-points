# A return to one observed image · Lean input

28 December 2026 · [Reproduction](replay.md)

[Finite returns](returns.md). Observed lists need only satisfy the displayed laws on closed inputs. The arithmetic result uses the first m + 1 iterates.

SHA-256 `90f57a1d475303f251c9d5e890daa895a41d8c6f936eadf7c6d0826847719694`

```lean
import FrontierResearch.Injective

/- One observation can be used at most once along a nonrepeating orbit.
   An abstract list of observations is allowed to use different endpoint
   pairs for its different entries. No path construction is postulated as
   a theorem of this file. -/
namespace FrontierResearch.PhaseReturn
open T Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F a b p g r x y : Closed}

def post (F g : Closed) (n : Nat) : Closed :=
  lam (it (ren some F) n (ren some g ·ₗ var none))

theorem postAt (F g x : Closed) (n : Nat) :
    Beta (post F g n ·ₗ x) (it F n (g ·ₗ x)) := by
  apply Beta.trans .root
  rw [itSub,sub,cancel,cancel]
  exact .refl

theorem postFixed (f : Fixed F x) (h : Fixed g x) (n : Nat) :
    Fixed (post F g n) x := by
  apply (postAt _ _ _ _).trans
  induction n with
  | zero => exact h
  | succ n ih => exact (Beta.app .refl ih).trans f

def Observed (F r : Closed) : Prop :=
  ∃ a b p g : Closed,
    Fixed F a ∧ Fixed F b ∧ Fixed g a ∧ Fixed g b ∧
    (∀ H, Fixed H a → Fixed H b → ∀ u, Beta (p ·ₗ (H ·ₗ (p ·ₗ u))) (p ·ₗ u)) ∧
    (∀ u, Beta (r ·ₗ u) (g ·ₗ (p ·ₗ u)))

theorem absorbs (hr : Observed F r) (n : Nat) (u : Closed) :
    Beta (r ·ₗ it F n (r ·ₗ u)) (r ·ₗ u) := by
  obtain ⟨a,b,p,g,fa,fb,ga,gb,read,out⟩ := hr
  have t := read _ (postFixed fa ga n) (postFixed fb gb n) u
  have e : Beta (it F n (r ·ₗ u)) (post F g n ·ₗ (p ·ₗ u)) :=
    (itCongr .refl n (out u)).trans (postAt _ _ _ _).symm
  exact (out _).trans ((Beta.app .refl ((Beta.app .refl e).trans t)).trans (out u).symm)

theorem fixesImage (hr : Observed F r) (hx : ∃ u, Beta x (r ·ₗ u)) : Fixed r x := by
  obtain ⟨u,e⟩ := hx
  exact (Beta.app .refl e).trans ((absorbs hr 0 u).trans e.symm)

theorem returnEq (hr : Observed F r) (n : Nat) (hx : Fixed r x)
    (hy : Fixed r (it F n x)) : Beta (it F n x) x :=
  hy.symm.trans ((Beta.app .refl (itCongr .refl n hx.symm)).trans ((absorbs hr n x).trans hx))

theorem internal (hr : Observed F r) (hx : ∃ u, Beta x (r ·ₗ u))
    (hy : ∃ u, Beta (F ·ₗ x) (r ·ₗ u)) : Fixed F x :=
  returnEq hr 1 (fixesImage hr hx) (fixesImage hr hy)

theorem repeatBy (L : List Closed) (hr : ∀ r ∈ L, Observed F r)
    (covered : ∀ n : Nat, n ≤ L.length → ∃ r ∈ L, ∃ u, Beta (it F n x) (r ·ₗ u)) :
    ∃ i j : Nat, i < j ∧ j ≤ L.length ∧ Beta (it F j x) (it F i x) := by
  let c := fun n => if h : n ≤ L.length then Classical.choose (covered n h) else x
  have hc (n : Nat) (k : n ≤ L.length) : c n ∈ L ∧ ∃ u, Beta (it F n x) (c n ·ₗ u) := by
    simp only [c, dif_pos k]
    exact Classical.choose_spec (covered n k)
  let A := List.ofFn (fun k : Fin (L.length+1) => c k.val)
  have hs : A ⊆ L := by
    intro z h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact (hc _ (Nat.le_of_lt_succ i.isLt)).1
  apply Classical.byContradiction
  intro no
  have distinct : A.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [A,List.getElem_ofFn] at eq
    simp only [A,List.length_ofFn] at hi hj
    have hi' : i ≤ L.length := by omega
    have hj' : j ≤ L.length := by omega
    have r := hr (c i) (hc i hi').1
    have hx := fixesImage r (hc i hi').2
    have hy : Fixed (c i) (it F j x) := by
      rw [eq]
      exact fixesImage (hr (c j) (hc j hj').1) (hc j hj').2
    have rel : it F j x = it F (j-i) (it F i x) := by
      rw [← itAdd, Nat.add_sub_of_le (Nat.le_of_lt lt)]
    apply no
    refine ⟨i,j,lt,?_,?_⟩
    · exact hj'
    · rw [rel] at hy ⊢
      exact returnEq r _ hx hy
  have contra := distinct.length_le_of_subset hs
  simp [A] at contra
  omega

theorem smallPeriod (L : List Closed) (hr : ∀ r ∈ L, Observed F r)
    (inj : OneToOne F)
    (covered : ∀ n : Nat, n ≤ L.length → ∃ r ∈ L, ∃ u, Beta (it F n x) (r ·ₗ u)) :
    ∃ d : Nat, 0 < d ∧ d ≤ L.length ∧ Beta (it F d x) x := by
  obtain ⟨i,j,lt,bound,e⟩ := repeatBy L hr covered
  have cancelIt (k : Nat) {z w : Closed} (u : Beta (it F k z) (it F k w)) :
      Beta z w := by
    induction k with
    | zero => exact u
    | succ k ih => exact ih (inj _ _ u)
  refine ⟨j-i,by omega,by omega,cancelIt i ?_⟩
  rw [← itAdd, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  exact e

#print axioms absorbs
#print axioms internal
#print axioms repeatBy
#print axioms smallPeriod
end FrontierResearch.PhaseReturn
```
