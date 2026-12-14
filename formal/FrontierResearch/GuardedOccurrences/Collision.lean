import FrontierResearch.GuardedOccurrences.Axes
import FrontierResearch.GuardedOccurrences.Overlay
import FrontierResearch.GuardedOccurrences.Cut

/-! A collision and a single avoidable index force a uniform restriction
    on every occurrence of the free input of a finite power. -/
namespace FrontierResearch.GuardedOccurrences.Collision
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic Cut FiniteSections.Live FiniteSections
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

variable {c : T Unit}

theorem overlay {v : T Bool} (guard : Guard C) (p : deep F X)
    (l : At C F (keepLeft v X) i) (r : At C F (keepRight v X) j) :
    ∃ k, Hidden C (sub (fill (it (closedIn F) k (var false))
      (it (closedIn F) k (var true))) v) := by
  let k := max i j
  obtain ⟨t,g⟩ := p k
  let m := sub (fill (it (closedIn F) k (var false)) (it (closedIn F) k (var true))) v
  have left : Mask false m (sub (fill (closedIn t) (var true)) m) :=
    Mask.inst _ _ _ (by intro z h; cases z <;> first | contradiction | rfl)
  have right : Mask true m (sub (fill (var false) (closedIn t)) m) :=
    Mask.inst _ _ _ (by intro z h; cases z <;> first | contradiction | rfl)
  have e : Beta (it (closedIn F : T Bool) k (closedIn t)) (closedIn X) := by
    rw [weakenIt]; exact weaken g Empty.elim
  have a : Hidden C (sub (fill (closedIn t) (var true)) m) := by
    have u := higher l (Nat.le_max_left i j) (var true)
    rw [lsub] at u
    unfold m
    simp only [subFill,itSub,closedSub,sub]
    exact u.move guard (betaFill e .refl _)
  have b : Hidden C (sub (fill (var false) (closedIn t)) m) := by
    have u := higher r (Nat.le_max_right i j) (var false)
    rw [rsub] at u
    unfold m
    simp only [subFill,itSub,closedSub,sub]
    exact u.move guard (betaFill .refl e _)
  exact ⟨k,Overlay.perpendicular guard left right (by decide) a b⟩

theorem collision (g : Guard C) (e : Beta (sol F i) (sol F j)) (ne : i ≠ j)
    (p : twiceDeep F X) (h : Avoid C (compile F) i (useAt c X)) : ∃ k, At C F c k := by
  obtain ⟨n,v,a⟩ := Axes.openAxes e ne
  let u := useAt c v
  obtain ⟨Y,d,q⟩ := p (n+1)
  obtain ⟨l,r⟩ := a Y
  simp only [closedSelf] at l r
  have m : Avoid C (compile F) i (useAt (keepLeft u Y) (sol F i)) := by
    unfold u
    rw [lsub,closedSelf,Tag.changed]
    exact h.move (Tag.cong c (l.trans d))
  have t : Avoid C (compile F) i (useAt (keepRight u Y) (sol F i)) := by
    unfold u
    rw [rsub,closedSelf,Tag.changed]
    exact h.move (Tag.cong c (r.trans d))
  obtain ⟨_,s⟩ := cut g m
  obtain ⟨_,b⟩ := cut g t
  obtain ⟨k,w⟩ := overlay g q s b
  have y := w.subst (fill (var ()) (closedIn (sol F i)))
  simp only [subFill,itSub,closedSub,sub] at y
  change Hidden C (sub (fill (it (closedIn F) k (var ()))
    (it (closedIn F) k (closedIn (sol F i)))) u) at y
  rw [weakenIt] at y
  refine ⟨k+(n+1),?_⟩
  rw [At,splitIt]
  have z := betaFill (Beta.refl (m := it (closedIn F) k (var ())))
    (weaken (fixedIter (solFixed F i) k) (Empty.elim : Empty → Unit)) u
  apply y.move g
  apply Beta.symm
  apply z.trans
  unfold u
  rw [Tag.changed]
  exact Tag.cong c (a _).1

theorem uniform (a : ¬ Infinite F) (g : Guard C) (p : twiceDeep F X)
    (h : Avoid C (compile F) i (useAt c X)) : ∃ k, At C F c k := by
  have e : Beta (sol F i) (sol F (i+1)) := by
    rw [← Tag.literal,← Tag.literal]
    exact Tag.same a _ _
  exact collision g e (Nat.ne_of_lt (Nat.lt_succ_self i)) p h

theorem diverge (g : Guard C) (p : twiceDeep F X)
    (h : Avoid C (compile F) i (useAt c X)) (d : ∀ k, ¬ At C F c k) : Infinite F := by
  apply Classical.byContradiction
  intro a
  obtain ⟨k,b⟩ := uniform a g p h
  exact d k b

theorem forced (a : ¬ Infinite F) (g : Guard C) (p : twiceDeep F X)
    (d : ∀ k, ¬ At C F c k) (i : Nat) :
    ∃ Y, Red (useAt c X) Y ∧ ∀ Z, Red Y Z → ¬ Clear C (compile F) i Z := by
  have u : ¬ Avoid C (compile F) i (useAt c X) := fun h => a (diverge g p h d)
  unfold Avoid at u
  obtain ⟨Y,v⟩ := Classical.not_forall.mp u
  exact ⟨Y,Classical.byContradiction (fun b => v (fun p => (b p).elim)),
    fun Z r t => v (fun _ => ⟨Z,r,t⟩)⟩

end FrontierResearch.GuardedOccurrences.Collision
