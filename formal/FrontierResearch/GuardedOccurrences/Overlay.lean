import FrontierResearch.GuardedOccurrences.Basic

/-! Combining masks. First check the function child. A mask can make
    that child look like a guard only if it already was the guard. -/
namespace FrontierResearch.GuardedOccurrences.Overlay
open T Factor BohmView BohmSeed Bohm Tail Recurrence Probes FiniteIterates Basic
open Injective (it itSub itAdd itCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {i j k : Nat} {C F X Y : Closed} {e : Program}
variable {m n p : T A} {x y : A} {P : A → Prop}

theorem excludes (h : Safe C P m) (d : ¬ P x) : ¬ Head x m := by
  intro e
  induction e with
  | var => exact d h
  | app _ ih => exact ih h.1

theorem small (u : Mask x m n) (h : Safe C P m) (d : ¬ P x)
    (size : nodes n ≤ nodes C) : m = n := by
  induction u with
  | hide q => exact (excludes h d q).elim
  | var => rfl
  | lam _ ih =>
    rw [nodes] at size
    exact congrArg lam (ih (P := allow P) h d (by omega))
  | app _ _ l r =>
    rw [nodes] at size
    have e := l h.1 d (by omega)
    rcases h.2 with a | b
    · rw [← e,a,closedIn,nodesRen] at size
      omega
    · rw [e,r b d (by omega)]

theorem mix (u : Mask x m n) (v : Mask y m p) (ne : x ≠ y)
    (hx : ¬ P x) (hy : ¬ P y) (a : Safe C P n) (b : Safe C P p) : Safe C P m := by
  induction m with
  | var =>
    cases u with
    | hide h => exact (excludes b hx (visibleHead h v ne)).elim
    | var => exact a
  | lam _ ih =>
    cases u with
    | hide h => cases h
    | lam u =>
      cases v with
      | hide h => cases h
      | lam v =>
        exact ih (P := allow P) u v (fun h => ne (Option.some.inj h)) hx hy a b
  | app _ _ l r =>
    cases u with
    | hide h => exact (excludes b hx (visibleHead h v ne)).elim
    | app s t =>
      cases v with
      | hide h => exact (excludes a hy (visibleHead h (.app s t) ne.symm)).elim
      | app j k =>
        have q := l s j ne hx hy a.1 b.1
        refine ⟨q,?_⟩
        rcases a.2 with e | a'
        · exact .inl ((small s q hx (by rw [e,closedIn,nodesRen]; exact Nat.le_refl _)).trans e)
        rcases b.2 with e | b'
        · exact .inl ((small j q hy (by rw [e,closedIn,nodesRen]; exact Nat.le_refl _)).trans e)
        exact .inr (r t k ne hx hy a' b')

theorem perpendicular (g : Guard C) (l : Mask x m n) (r : Mask y m p)
    (ne : x ≠ y) (a : Hidden C n) (b : Hidden C p) : Hidden C m := by
  obtain ⟨_,u,h⟩ := a
  obtain ⟨_,d,k⟩ := b
  obtain ⟨_,i,s⟩ := l.pullRed u
  obtain ⟨_,j,t⟩ := r.pullRed d
  obtain ⟨_,v,z⟩ := i.confluent j
  obtain ⟨_,w,f⟩ := push s v
  obtain ⟨_,e,q⟩ := push t z
  exact ⟨_,i.trans v,mix f q ne id id (h.red g w) (k.red g e)⟩

end FrontierResearch.GuardedOccurrences.Overlay
