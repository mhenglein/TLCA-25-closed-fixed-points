import FrontierResearch.MixedGrid.Cells

/-! Every collision between two different cells of a representative grid forces a projection on all labels. -/
namespace FrontierResearch.MixedGrid.Support
open T Slots Projection SwapLabels
open Sample Cells Graph
local infixl:70 " ·ₗ " => T.app

variable {C H : Closed} {i j k l : Nat} {p : Nat → Raw}

def Identity (C H : Closed) (i j k l : Nat) :=
  ∀ w : Nat → Raw, Beta (result C H (w i) (w j)) (result C H (w k) (w l))

theorem flip (e : Identity C H i j k l) : Identity C H k l i j :=
  fun w => (e w).symm

theorem awayFirst (h : OnGraph C H) (e : Identity C H i j k l)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) : RightOnly C H := by
  intro a b
  have d (x : Raw) : Beta (result C H x b) (result C H b b) := by
    simpa only [if_true,eq_self,if_neg ij,if_neg ik,if_neg il] using e (fun n => if i = n then x else b)
  exact (d a).trans ((d b.swap).symm.trans (rightAction h b))

theorem awaySecond (h : OnGraph C H) (e : Identity C H i j k l)
    (ji : j ≠ i) (jk : j ≠ k) (jl : j ≠ l) : LeftOnly C H := by
  intro a b
  have d (x : Raw) : Beta (result C H a x) (result C H a a) := by
    simpa only [if_true,eq_self,if_neg ji,if_neg jk,if_neg jl] using e (fun n => if j = n then x else a)
  exact (d b).trans ((d a.swap).symm.trans (h a))

theorem diagEq (r : Realizes 1 C) (h : OnGraph C H) (e : Identity C H i i k k) : i = k := by
  apply Classical.byContradiction
  intro ne
  let a : Raw := (witness 0,witness 0)
  let b : Raw := (witness 0,witness 1)
  have t : Beta (result C H a a) (result C H b b) := by
    simpa only [if_true,eq_self,if_neg ne] using e (fun n => if i = n then a else b)
  exact (by decide : (0 : Fin 2) ≠ 1)
    (pointAtDistinct r _ _ ((atAnchor r h 0).symm.trans (t.trans (atAnchor r h 1))))

theorem noTranspose (r : Realizes 1 C) (h : OnGraph C H)
    (e : Identity C H i j j i) (ne : i ≠ j) : False := by
  apply transpose r h
  intro a b
  simpa only [if_true,eq_self,if_neg ne] using e (fun n => if i = n then a else b)

theorem endpoints (h : OnGraph C H) (a : ¬ LeftOnly C H) (b : ¬ RightOnly C H)
    (e : Identity C H i j k l) (d : i ≠ j) : (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have u : i = k ∨ i = l := by
    by_cases p : i = k
    · exact .inl p
    · exact .inr (Classical.byContradiction (fun q => b (awayFirst h e d p q)))
  have v : j = k ∨ j = l := by
    by_cases p : j = k
    · exact .inl p
    · exact .inr (Classical.byContradiction (fun q => a (awaySecond h e d.symm p q)))
  omega

theorem positions (r : Realizes 1 C) (h : OnGraph C H) (a : ¬ LeftOnly C H)
    (b : ¬ RightOnly C H) (e : Identity C H i j k l) : i = k ∧ j = l := by
  by_cases d : i = j
  · subst j
    by_cases f : k = l
    · subst l; exact ⟨diagEq r h e,diagEq r h e⟩
    · have u := endpoints h a b (flip e) f
      omega
  rcases endpoints h a b e d with t | ⟨rfl,rfl⟩
  · exact t
  · exact (noTranspose r h e d).elim

def Grid (C H : Closed) (p : Nat → Raw) (i j : Nat) := result C H (p i) (p j)

def Square (C H : Closed) (p : Nat → Raw) :=
  ∀ i j k l, Beta (Grid C H p i j) (Grid C H p k l) → i = k ∧ j = l

def Oriented (C H : Closed) (p : Nat → Raw) :=
  ∀ i j k l, ¬ Beta (Grid C H p i j) (L ·ₗ Grid C H p k l)

theorem square (r : Realizes 1 C) (h : OnGraph C H) (a : ¬ LeftOnly C H)
    (b : ¬ RightOnly C H) (u : Reflects p (result C H) (result C H)) : Square C H p :=
  fun i j k l d => positions r h a b (u i j k l d)

theorem oriented (r : Realizes 1 C) (h : Corrects C H)
    (v : Reflects p (result C H) (invert (result C H))) : Oriented C H p := by
  intro i j k l e
  obtain ⟨x,d⟩ := diagonal r h
  exact d (v i j k l e (fun _ => x))

/-- Range on arbitrary inputs, including an off-diagonal input, is
    unnecessary for this implication. -/
theorem collision (r : Realizes 1 C) (h : OnGraph C H)
    (u : Reflects p (result C H) (result C H)) (c : ¬ Square C H p) :
    LeftOnly C H ∨ RightOnly C H :=
  Classical.or_iff_not_imp_left.mpr (fun a => Classical.byContradiction (fun b => c (square r h a b u)))

end FrontierResearch.MixedGrid.Support
