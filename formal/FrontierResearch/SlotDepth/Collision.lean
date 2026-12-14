import FrontierResearch.SlotDepth.Depth

/-! A collision makes reachability of a slot prefix at one doubly
deep observation hold uniformly at an open power. Failure separates all tags. -/
namespace FrontierResearch.SlotDepth.Collision
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes Slots FiniteIterates FiniteSections.Live FiniteSections Frame Depth
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it itSub itAdd itCongr)
variable {c : T Unit}

theorem collision (e : Beta (sol F i) (sol F j)) (ne : i ≠ j)
    (p : twiceDeep F X) (h : Reaches (useAt c X)) : ∃ k, At F c k := by
  obtain ⟨n,s⟩ := axes e ne
  obtain ⟨v,a⟩ := s n (Nat.le_refl _)
  let u := useAt c v
  have l (x : Closed) : Beta (sub (fill x (sol F i)) u) (useAt c (it F (n+1) x)) := by
    unfold u
    rw [Tag.changed]
    exact Tag.cong c ((betaFill .refl e v).trans (a x).1)
  have r (x : Closed) : Beta (sub (fill (sol F i) x) u) (useAt c (it F (n+1) x)) := by
    unfold u
    rw [Tag.changed]
    exact Tag.cong c (a x).2
  obtain ⟨Y,d,q⟩ := p (n+1)
  have m : Reaches (useAt (keepLeft u Y) (sol F i)) := by
    rw [lsub,closedSelf]
    exact h.move ((l Y).trans (Tag.cong c d))
  have t : Reaches (useAt (keepRight u Y) (sol F i)) := by
    rw [rsub,closedSelf]
    exact h.move ((r Y).trans (Tag.cong c d))
  obtain ⟨_,f⟩ := cut m
  obtain ⟨_,g⟩ := cut t
  obtain ⟨k,b⟩ := overlay q f g
  refine ⟨k+(n+1),liftPower ?_⟩
  rw [itAdd]
  exact (b _ (sol F i)).move ((betaFill .refl (fixedIter (solFixed F i) k) u).trans (l _)).symm

theorem sequence (p : twiceDeep F X) (h : Reaches (useAt c X))
    (d : ¬ ∃ k, At F c k) :
    ∀ i j : Nat, Beta (sol F i) (sol F j) → i = j :=
  fun _ _ e => Classical.byContradiction fun ne => d (collision e ne p h)

theorem diverge (p : twiceDeep F X) (h : Reaches (useAt c X))
    (d : ¬ ∃ k, At F c k) : Infinite F :=
  ⟨sol F,solFixed F,sequence p h d⟩

theorem uniform (a : ¬ Infinite F) (p : twiceDeep F X) (h : Reaches (useAt c X)) :
    ∃ k, At F c k := Classical.byContradiction fun d => a (diverge p h d)

theorem transfer (a : ¬ Infinite F) (p : twiceDeep F X) (h : Reaches (useAt c X))
    (d : deep F Y) : Reaches (useAt c Y) := by
  obtain ⟨_,r⟩ := uniform a p h
  exact atDeep r d

theorem separate (p : twiceDeep F X) (h : Reaches (useAt c X))
    (d : deep F Y) (b : ¬ Reaches (useAt c Y)) : Infinite F :=
  diverge p h (fun ⟨_,r⟩ => b (atDeep r d))

theorem fixed (x : Fixed F X) (y : Fixed F Y) (h : Reaches (useAt c X))
    (b : ¬ Reaches (useAt c Y)) : Infinite F :=
  separate (periodDeep ⟨0,x⟩) h (fun k => ⟨_,fixedIter y k⟩) b

end FrontierResearch.SlotDepth.Collision
