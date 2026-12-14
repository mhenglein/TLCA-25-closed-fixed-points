import FrontierResearch.OneContext.Spine
import FrontierResearch.OneContext.Directed

namespace FrontierResearch.OneContext.Distance
open T Projection SwapLabels RawChange.Ground
open Injective (box fst snd boxCongr subBox fstBox sndBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

open Paths Spine Factor Probes Slots
variable {n m i : Nat} {x y a b f C R : Closed}

theorem first (h : Step (row 0) (row 1) x y) (p : Beta x (row i)) :
    Beta y (row i) ∨ Beta y (row (i+1)) := by
  obtain ⟨g,l,r⟩ := h
  rcases atRow (l.trans p) (row 1) with e|e
  · rw [Spine.next] at e
    exact .inr (r.symm.trans e)
  exact .inl (r.symm.trans e)

theorem second (h : Step (row 0) (row 1) x y) (p : Beta x ident) : Beta y ident := by
  obtain ⟨g,l,r⟩ := h
  let u : T (Option Empty) := ren some g ·ₗ var none
  have arg (X : Closed) : sub (plug X) u = g ·ₗ X := by unfold u; rw [sub,cancel]; rfl
  have j : inert (plug omegaTerm) := by
    rintro (_|e)
    · exact .inr rfl
    · cases e
  obtain ⟨_,d,w⟩ := churchRosser.mp (l.trans p)
  have ri : Rigid ident := rigidLam (rigidSpine none 0)
  rw [Rigid.eq ri w,show row 0 = omegaTerm from rfl,←arg] at d
  obtain ⟨v,t,e⟩ := pullRed j d
  have q := subRed (plug (row 1)) t
  rw [arg,normalPart e rfl] at q
  exact r.symm.trans q.sound

theorem plain (u : Beta x (row i)) (v : Beta y ident)
    (p : PairRel 1 x y a b) : Beta a (row i) ∧ Beta b ident := by
  rcases p with h|h|⟨j,h,_⟩
  · exact ⟨h.1.symm.trans u,h.2.symm.trans v⟩
  · exact (notWitness i 0 (u.symm.trans (h.1.trans v))).elim
  · rcases h with h|h <;> exact (notWitness i _ (u.symm.trans h.1)).elim

/-- One unit of cost moves both coordinates, with separate maps.
    There is no cost to changing representatives inside E. -/
inductive Raw : Nat → Closed → Closed → Prop where
  | start : Raw 0 (row 0) ident
  | swapRep {i : Nat} {x y a b : Closed} : Raw i x y → PairRel 1 x y a b → Raw i a b
  | change {i : Nat} {x y a b : Closed} : Raw i x y → Step (row 0) (row 1) x a →
      Step (row 0) (row 1) y b → Raw (i+1) a b

theorem bound (h : Raw n x y) : ∃ i ≤ n, Beta x (row i) ∧ Beta y ident := by
  induction h with
  | start => exact ⟨0,Nat.le_refl _,.refl,.refl⟩
  | swapRep _ p ih =>
    obtain ⟨j,t,u,v⟩ := ih
    exact ⟨_,t,plain u v p⟩
  | change _ l r ih =>
    obtain ⟨j,t,u,v⟩ := ih
    rcases first l u with q|q
    · exact ⟨j,by omega,q,second r v⟩
    · exact ⟨j+1,by omega,q,second r v⟩

theorem adjacent (i : Nat) : Step (row 0) (row 1) (row i) (row (i+1)) := by
  induction i with
  | zero => exact direct _ _
  | succ i ih =>
    exact move (carry ih (plugFn ident ident))
      ((fnEq _ _ _).trans (identFixed _)) ((fnEq _ _ _).trans (identFixed _))

theorem exactCost : Raw n (row m) ident ↔ m ≤ n := by
  constructor
  · intro h
    obtain ⟨j,t,u,_⟩ := bound h
    exact (index u).symm ▸ t
  · intro h
    have p : Raw m (row m) ident := by
      clear h
      induction m with
      | zero => exact .start
      | succ i ih => exact .change ih (adjacent i) (constant .refl)
    induction h with
    | refl => exact p
    | step _ ih => exact .change ih (constant .refl) (constant .refl)

def datum (C : Closed) (i : Nat) := out C (row i) ident

theorem different (e : Realizes 1 C) (h : Beta (datum C i) (datum C n)) : i = n :=
  (index (plain (i := i) .refl .refl ((e _ _ _ _).mp (recover h).1)).1).symm

theorem neverReversed (e : Realizes 1 C) : ¬ Beta (datum C i) (L ·ₗ datum C n) := by
  intro h
  have k := (e _ _ _ _).mp (recover (h.trans (swap _ _))).1
  exact notWitness i 0 (plain (i := i) .refl .refl k).1.symm

theorem oneOnData (d : Retracts C R) (k : Units C) (n : Nat) :
    WithRange C (row 0) (row 1) (datum C 0) (datum C n) := by
  let z : Closed := lam (enc (ren some C ·ₗ box (var none) (ren some ident))
    (ren some C ·ₗ box (ren some ident) (var none)))
  have run (x : Closed) : Beta (z ·ₗ x) (out C x ident) := by
    apply Beta.trans Beta.root
    simp only [encSub,sub,subBox,cancel,plug]
    exact .refl
  exact (Directed.criterion d k (onRange _ _ _) (onRange _ _ _)).mp
    (.chain (.base (run _).symm) (.chain (.apply (.base .refl) (walk n)) (.base (run _))))

end FrontierResearch.OneContext.Distance
